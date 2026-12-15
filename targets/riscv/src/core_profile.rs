//! Implementation-defined behavior of the RISC-V core: CSRs and traps.
//!
//! The base RV32IM specification leaves ECALL, EBREAK, trap entry, MRET and
//! the CSR set to the implementation. The optional `core` section of the
//! target configuration selects a profile:
//!
//! - `testbench` (default, also when `core` is absent): the board convention
//!   used for every existing result. ECALL, EBREAK and loads or stores
//!   outside RAM redirect to `TEXT`; Zicsr and MRET are not implemented.
//! - `machine`: M-mode only, with Zicsr (CSRRW/S/C and the immediate
//!   forms), MRET and synchronous traps. Default CSRs are `mstatus` (MIE,
//!   MPIE writable; MPP reads as M), `mtvec` (direct mode only), `mscratch`,
//!   `mepc`, `mcause`, `mtval` and the read-only `mhartid`. `csrs` adds
//!   custom CSRs or overrides a default with the same name and address.
//!
//! Trap entry writes `mepc` = PC of the trapping instruction, `mcause`,
//! `mtval`, sets MPIE to MIE and clears MIE, then jumps to `mtvec`. Causes:
//! illegal instruction 2 (`mtval` = the word), breakpoint 3 and ECALL 11
//! (`mtval` = 0), load access fault 5 and store access fault 7 (`mtval` =
//! address; interpreter only, the specification has no memory map). MRET
//! jumps to `mepc`, sets MIE to MPIE and MPIE to 1. Interrupts, privilege
//! modes below M and vectored `mtvec` are not modelled.
//!
//! The same [`Core`] drives the specification (`definitions::core_isa`)
//! and the interpreter (`machine.rs`), which the definition tests compare.
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use tailor_core::core_definition::ControlRegister;
use tailor_core::isa_specification::ArchitecturalRegister;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Profile {
    #[default]
    Testbench,
    Machine,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoreConfig {
    #[serde(default)]
    pub profile: Profile,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub csrs: Vec<CsrConfig>,
}

/// One CSR declaration. Masks default to all bits readable and, unless the
/// address is in the read-only range (bits 11:10 = 11), all bits writable.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CsrConfig {
    pub name: String,
    pub address: u16,
    #[serde(default)]
    pub reset: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub read_mask: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub write_mask: Option<u32>,
}

pub const CAUSE_ILLEGAL_INSTRUCTION: u32 = 2;
pub const CAUSE_BREAKPOINT: u32 = 3;
pub const CAUSE_LOAD_ACCESS: u32 = 5;
pub const CAUSE_STORE_ACCESS: u32 = 7;
pub const CAUSE_ECALL_M: u32 = 11;

pub const MSTATUS_MIE: u32 = 1 << 3;
pub const MSTATUS_MPIE: u32 = 1 << 7;

/// CSRs occupy register identifiers from here, outside the GPRs and PC.
const CSR_IDENTIFIER_BASE: u8 = 64;
const CSR_IDENTIFIER_WIDTH: u8 = 8;
const MAX_CSRS: usize = 256 - CSR_IDENTIFIER_BASE as usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Csr {
    pub name: String,
    pub address: u16,
    pub reset: u32,
    pub read_mask: u32,
    pub write_mask: u32,
    pub read_only: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Core {
    pub profile: Profile,
    pub csrs: Vec<Csr>,
}

/// Name, address, reset value and write mask of the default CSRs.
const MACHINE_CSRS: [(&str, u16, u32, u32); 7] = [
    ("mstatus", 0x300, 0x1800, MSTATUS_MIE | MSTATUS_MPIE),
    ("mtvec", 0x305, 0, !3),
    ("mscratch", 0x340, 0, !0),
    ("mepc", 0x341, 0, !3),
    ("mcause", 0x342, 0, !0),
    ("mtval", 0x343, 0, !0),
    ("mhartid", 0xf14, 0, 0),
];

fn read_only_address(address: u16) -> bool {
    address >> 10 == 0b11
}

impl Csr {
    fn from_config(c: &CsrConfig) -> Result<Self> {
        ensure!(
            c.address < 1 << 12,
            "CSR {} address exceeds 12 bits",
            c.name
        );
        ensure!(
            !c.name.is_empty() && !c.name.contains(['*', ' ']),
            "invalid CSR name {:?}",
            c.name
        );
        let read_only = read_only_address(c.address);
        let write_mask = match c.write_mask {
            Some(mask) if read_only && mask != 0 => {
                bail!(
                    "CSR {} is read-only by address but has a write mask",
                    c.name
                )
            }
            Some(mask) => mask,
            None if read_only => 0,
            None => !0,
        };
        Ok(Self {
            name: c.name.clone(),
            address: c.address,
            reset: c.reset,
            read_mask: c.read_mask.unwrap_or(!0),
            write_mask,
            read_only,
        })
    }
}

impl Core {
    pub fn testbench() -> Self {
        Self {
            profile: Profile::Testbench,
            csrs: vec![],
        }
    }

    /// The machine-mode profile with only the default CSRs.
    pub fn machine() -> Self {
        Self::new(Some(&CoreConfig {
            profile: Profile::Machine,
            csrs: vec![],
        }))
        .expect("default CSRs are well formed")
    }

    pub fn new(config: Option<&CoreConfig>) -> Result<Self> {
        let Some(config) = config else {
            return Ok(Self::testbench());
        };
        if config.profile == Profile::Testbench {
            ensure!(config.csrs.is_empty(), "CSRs need the machine core profile");
            return Ok(Self::testbench());
        }
        let mut csrs: Vec<Csr> = MACHINE_CSRS
            .iter()
            .map(|&(name, address, reset, write_mask)| Csr {
                name: name.into(),
                address,
                reset,
                read_mask: !0,
                write_mask,
                read_only: read_only_address(address),
            })
            .collect();
        let defaults = csrs.len();
        for declared in &config.csrs {
            let csr = Csr::from_config(declared)?;
            match csrs
                .iter()
                .position(|c| c.name == csr.name || c.address == csr.address)
            {
                // Overriding a default keeps its name and address, so trap
                // entry and MRET still find it.
                Some(i) if i < defaults => {
                    ensure!(
                        csrs[i].name == csr.name && csrs[i].address == csr.address,
                        "CSR {} conflicts with default CSR {} at {:#05x}",
                        csr.name,
                        csrs[i].name,
                        csrs[i].address
                    );
                    csrs[i] = csr;
                }
                Some(_) => bail!("CSR {} at {:#05x} is declared twice", csr.name, csr.address),
                None => csrs.push(csr),
            }
        }
        ensure!(csrs.len() <= MAX_CSRS, "at most {MAX_CSRS} CSRs");
        Ok(Self {
            profile: Profile::Machine,
            csrs,
        })
    }

    pub fn machine_mode(&self) -> bool {
        self.profile == Profile::Machine
    }

    /// Index of the CSR at `address`.
    pub fn csr(&self, address: u32) -> Option<usize> {
        self.csrs
            .iter()
            .position(|c| u32::from(c.address) == address)
    }

    /// Index of a default CSR. Panics outside the machine profile.
    pub fn named(&self, name: &str) -> usize {
        self.csrs
            .iter()
            .position(|c| c.name == name)
            .unwrap_or_else(|| panic!("core profile has no {name}"))
    }

    pub fn register(&self, index: usize) -> ArchitecturalRegister {
        ArchitecturalRegister {
            identifier: CSR_IDENTIFIER_BASE + index as u8,
            identifier_width: CSR_IDENTIFIER_WIDTH,
            width: 32,
        }
    }

    pub fn control_register(&self, index: usize) -> ControlRegister {
        let c = &self.csrs[index];
        ControlRegister {
            name: c.name.clone(),
            address: c.address.into(),
            register: self.register(index),
            reset: c.reset.into(),
            read_mask: c.read_mask.into(),
            write_mask: c.write_mask.into(),
            read_only: c.read_only,
        }
    }
}

/// CSR values of one hart, for the interpreter.
#[derive(Clone, Debug)]
pub struct Hart<'a> {
    pub core: &'a Core,
    pub csrs: Vec<u32>,
}

impl<'a> Hart<'a> {
    pub fn new(core: &'a Core) -> Self {
        Self {
            core,
            csrs: core.csrs.iter().map(|c| c.reset).collect(),
        }
    }

    pub fn read(&self, index: usize) -> u32 {
        self.csrs[index] & self.core.csrs[index].read_mask
    }

    /// Software write: bits outside the write mask keep their value.
    pub fn write(&mut self, index: usize, value: u32) {
        let mask = self.core.csrs[index].write_mask;
        self.csrs[index] = (self.csrs[index] & !mask) | (value & mask);
    }

    fn stored(&mut self, name: &str) -> &mut u32 {
        let i = self.core.named(name);
        &mut self.csrs[i]
    }

    /// Takes a synchronous trap at `pc` and returns the handler address.
    pub fn trap(&mut self, pc: u32, cause: u32, tval: u32) -> u32 {
        *self.stored("mepc") = pc;
        *self.stored("mcause") = cause;
        *self.stored("mtval") = tval;
        let status = self.stored("mstatus");
        let mie = *status & MSTATUS_MIE;
        *status = (*status & !(MSTATUS_MIE | MSTATUS_MPIE)) | (mie << 4);
        self.read(self.core.named("mtvec")) & !3
    }

    /// Returns from a trap and gives the resume address.
    pub fn mret(&mut self) -> u32 {
        let status = self.stored("mstatus");
        let mpie = *status & MSTATUS_MPIE;
        *status = (*status & !MSTATUS_MIE) | (mpie >> 4) | MSTATUS_MPIE;
        self.read(self.core.named("mepc"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn config(json: &str) -> Result<Core> {
        Core::new(Some(&serde_json::from_str::<CoreConfig>(json)?))
    }

    #[test]
    fn profiles_and_custom_csrs() {
        assert_eq!(Core::new(None).unwrap(), Core::testbench());
        assert!(config(r#"{"csrs":[{"name":"x","address":2048}]}"#).is_err());
        let core = config(
            r#"{"profile":"machine","csrs":[
                {"name":"mtvec","address":773,"reset":256},
                {"name":"acc","address":2048,"reset":5,"write_mask":255},
                {"name":"id","address":4032,"reset":7}]}"#,
        )
        .unwrap();
        assert_eq!(core.csrs.len(), MACHINE_CSRS.len() + 2);
        assert_eq!(core.csrs[core.named("mtvec")].reset, 256);
        assert!(core.csrs[core.named("id")].read_only);
        assert_eq!(core.csrs[core.named("id")].write_mask, 0);
        // A custom CSR may not take a default's address under another name,
        // nor declare writable bits in the read-only range.
        assert!(config(r#"{"profile":"machine","csrs":[{"name":"x","address":768}]}"#).is_err());
        assert!(
            config(r#"{"profile":"machine","csrs":[{"name":"x","address":4032,"write_mask":1}]}"#)
                .is_err()
        );
    }

    #[test]
    fn hart_masks_traps_and_returns() {
        let core = Core::machine();
        let mut hart = Hart::new(&core);
        let (status, tvec) = (core.named("mstatus"), core.named("mtvec"));
        hart.write(status, !0);
        assert_eq!(hart.read(status), 0x1800 | MSTATUS_MIE | MSTATUS_MPIE);
        hart.write(status, MSTATUS_MIE);
        hart.write(tvec, 0x1003);
        assert_eq!(hart.read(tvec), 0x1000);
        assert_eq!(hart.trap(0x200, CAUSE_ECALL_M, 0), 0x1000);
        assert_eq!(hart.read(status), 0x1800 | MSTATUS_MPIE);
        assert_eq!(hart.read(core.named("mepc")), 0x200);
        assert_eq!(hart.read(core.named("mcause")), CAUSE_ECALL_M);
        assert_eq!(hart.mret(), 0x200);
        assert_eq!(hart.read(status), 0x1800 | MSTATUS_MIE | MSTATUS_MPIE);
    }
}
