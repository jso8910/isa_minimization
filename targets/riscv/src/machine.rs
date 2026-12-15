//! Reference execution for the fixed-width, bare-metal RV32 target.
//!
//! The core profile (`core_profile.rs`) decides implementation-defined
//! behavior. The testbench profile redirects ECALL, EBREAK and accesses
//! outside RAM to `TEXT` and rejects Zicsr and MRET. The machine profile
//! takes M-mode traps instead and implements the core's CSRs.
use crate::{
    core_profile::{
        CAUSE_BREAKPOINT, CAUSE_ECALL_M, CAUSE_ILLEGAL_INSTRUCTION, CAUSE_LOAD_ACCESS,
        CAUSE_STORE_ACCESS, Core, Hart,
    },
    isa::{self, Op, imm_b, imm_i, imm_j, imm_s, rd, rs1, rs2, sign},
    program::{DATA, EXIT, HEAP_END, Program, TEXT, UART},
};
use anyhow::{Context, Result, bail, ensure};
use std::{collections::BTreeMap, time::Instant};

pub struct Run {
    pub instructions: u64,
    pub static_words: usize,
    pub visits: BTreeMap<u32, u64>,
    pub stdout: Vec<u8>,
    pub status: u32,
    pub data: Vec<u8>,
    #[cfg(test)]
    pub regs: [u32; 32],
}

impl Run {
    pub fn same(&self, other: &Self) -> bool {
        self.status == other.status && self.stdout == other.stdout && self.data == other.data
    }
}

/// Architectural M corner cases use defined modular results, independent
/// of the host's signed divide overflow and divide-by-zero behavior.
pub fn multiply_divide(op: Op, a: u32, b: u32) -> u32 {
    use Op::*;
    match op {
        Mul => a.wrapping_mul(b),
        Mulh => (((a as i32 as i64) * (b as i32 as i64)) >> 32) as u32,
        Mulhsu => (((a as i32 as i64) * (b as i64)) >> 32) as u32,
        Mulhu => (((a as u64) * (b as u64)) >> 32) as u32,
        Div => {
            if b == 0 {
                u32::MAX
            } else {
                (a as i32).wrapping_div(b as i32) as u32
            }
        }
        Divu => a.checked_div(b).unwrap_or(u32::MAX),
        Rem => {
            if b == 0 {
                a
            } else {
                (a as i32).wrapping_rem(b as i32) as u32
            }
        }
        Remu => a.checked_rem(b).unwrap_or(a),
        _ => unreachable!("not an RV32M operation"),
    }
}

/// Side-effect-free instructions shared by the interpreter and STOKE probes.
pub fn arithmetic(op: Op, word: u32, a: u32, b: u32) -> Option<u32> {
    use Op::*;
    let imm = imm_i(word);
    Some(match op {
        Lui => word & 0xfffff000,
        Addi => a.wrapping_add(imm),
        Slti => u32::from((a as i32) < (imm as i32)),
        Sltiu => u32::from(a < imm),
        Xori => a ^ imm,
        Ori => a | imm,
        Andi => a & imm,
        Slli => a << (imm & 31),
        Srli => a >> (imm & 31),
        Srai => ((a as i32) >> (imm & 31)) as u32,
        Add => a.wrapping_add(b),
        Sub => a.wrapping_sub(b),
        Sll => a << (b & 31),
        Srl => a >> (b & 31),
        Sra => ((a as i32) >> (b & 31)) as u32,
        Slt => u32::from((a as i32) < (b as i32)),
        Sltu => u32::from(a < b),
        Xor => a ^ b,
        Or => a | b,
        And => a & b,
        Mul | Mulh | Mulhsu | Mulhu | Div | Divu | Rem | Remu => multiply_divide(op, a, b),
        _ => return None,
    })
}

pub fn run(program: &Program, core: &Core, limit: u64, end: Instant) -> Result<Run> {
    run_core(
        core,
        &program.code,
        program.initial.clone(),
        [0; 32],
        limit,
        end,
    )
}

/// Runs a probe image on the testbench profile.
#[cfg(test)]
pub(crate) fn run_image(
    code: &BTreeMap<u32, u32>,
    ram: Vec<u8>,
    regs: [u32; 32],
    limit: u64,
    end: Instant,
) -> Result<Run> {
    run_core(&Core::testbench(), code, ram, regs, limit, end)
}

fn run_core(
    core: &Core,
    code: &BTreeMap<u32, u32>,
    mut ram: Vec<u8>,
    mut regs: [u32; 32],
    limit: u64,
    end: Instant,
) -> Result<Run> {
    let mut hart = Hart::new(core);
    let mut visits = BTreeMap::new();
    let mut stdout = vec![];
    let mut pc = crate::program::ENTRY;
    for instructions in 1..=limit {
        if instructions & 0xfff == 0 {
            ensure!(Instant::now() < end, "RV execution timed out");
        }
        let w = *code
            .get(&pc)
            .with_context(|| format!("fetch outside RV code at {pc:08x}"))?;
        *visits.entry(pc).or_insert(0) += 1;
        match step_hart(w, pc, &mut regs, &mut ram, &mut stdout, &mut hart)? {
            Step::Next(next) => pc = next,
            Step::Exit(status) => {
                return Ok(Run {
                    instructions,
                    static_words: code.len(),
                    #[cfg(test)]
                    regs,
                    visits,
                    stdout,
                    status,
                    data: ram[DATA as usize..HEAP_END as usize].to_vec(),
                });
            }
        }
    }
    bail!("RV instruction limit {limit} reached at {pc:08x}")
}

/// Control flow after one instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// Address of the next instruction.
    Next(u32),
    /// A store to `EXIT` ended the program with this status.
    Exit(u32),
}

/// [`step_hart`] on the testbench profile.
#[cfg(test)]
pub(crate) fn step(
    w: u32,
    pc: u32,
    regs: &mut [u32; 32],
    ram: &mut [u8],
    stdout: &mut Vec<u8>,
) -> Result<Step> {
    step_hart(w, pc, regs, ram, stdout, &mut Hart::new(&Core::testbench()))
}

/// Executes the word `w` fetched from `pc` on the board's memory map.
///
/// `ram` is indexed by physical address. Stores to `UART` append to
/// `stdout` and a store to `EXIT` ends the run in both profiles. On the
/// testbench profile a load or store outside `ram`, ECALL and EBREAK
/// redirect to `TEXT`, and Zicsr, MRET and undecodable words are errors.
/// On the machine profile they trap through `hart`.
pub(crate) fn step_hart(
    w: u32,
    pc: u32,
    regs: &mut [u32; 32],
    ram: &mut [u8],
    stdout: &mut Vec<u8>,
    hart: &mut Hart,
) -> Result<Step> {
    use Op::*;
    let machine = hart.core.machine_mode();
    let decoded = isa::decode(w).filter(|&op| machine || !isa::zicsr_op(op));
    let Some(op) = decoded else {
        ensure!(machine, "unsupported RV instruction {w:08x} at {pc:08x}");
        return Ok(Step::Next(hart.trap(pc, CAUSE_ILLEGAL_INSTRUCTION, w)));
    };
    // Traps redirect to the handler on the machine profile and to the
    // testbench entry otherwise.
    let trap = |hart: &mut Hart, cause: u32, tval: u32| {
        if machine {
            hart.trap(pc, cause, tval)
        } else {
            TEXT
        }
    };
    let (a, b) = (regs[rs1(w)], regs[rs2(w)]);
    let imm = imm_i(w);
    let mut next = pc.wrapping_add(4);
    let mut write = true;
    let value = match op {
        Auipc => pc.wrapping_add(w & 0xfffff000),
        Jal => {
            next = pc.wrapping_add(imm_j(w));
            pc.wrapping_add(4)
        }
        Jalr => {
            next = a.wrapping_add(imm) & !1;
            pc.wrapping_add(4)
        }
        Beq | Bne | Blt | Bge | Bltu | Bgeu => {
            let take = match op {
                Beq => a == b,
                Bne => a != b,
                Blt => (a as i32) < (b as i32),
                Bge => (a as i32) >= (b as i32),
                Bltu => a < b,
                Bgeu => a >= b,
                _ => unreachable!(),
            };
            if take {
                next = pc.wrapping_add(imm_b(w));
            }
            write = false;
            0
        }
        Lb | Lh | Lw | Lbu | Lhu => {
            let addr = a.wrapping_add(imm) as usize;
            let width = match op {
                Lb | Lbu => 1,
                Lh | Lhu => 2,
                _ => 4,
            };
            if let Some(bytes) = ram.get(addr..addr + width) {
                let mut v = [0; 4];
                v[..width].copy_from_slice(bytes);
                let v = u32::from_le_bytes(v);
                if matches!(op, Lb | Lh) {
                    sign(v, (width * 8) as u32)
                } else {
                    v
                }
            } else {
                next = trap(hart, CAUSE_LOAD_ACCESS, addr as u32);
                write = false;
                0
            }
        }
        Sb | Sh | Sw => {
            write = false;
            let addr = a.wrapping_add(imm_s(w));
            if addr == EXIT {
                return Ok(Step::Exit(b));
            }
            if addr == UART {
                stdout.push(b as u8);
            } else {
                let width = match op {
                    Sb => 1,
                    Sh => 2,
                    _ => 4,
                };
                let at = addr as usize;
                if let Some(bytes) = ram.get_mut(at..at + width) {
                    ensure!(
                        addr >= DATA && !(crate::program::EXTRA..0x180000).contains(&addr),
                        "write to read-only or reserved memory at {addr:08x}"
                    );
                    bytes.copy_from_slice(&b.to_le_bytes()[..width]);
                } else {
                    next = trap(hart, CAUSE_STORE_ACCESS, addr);
                }
            }
            0
        }
        Fence | FenceTso => {
            write = false;
            0
        }
        Ecall | Ebreak => {
            next = trap(
                hart,
                if op == Ecall {
                    CAUSE_ECALL_M
                } else {
                    CAUSE_BREAKPOINT
                },
                0,
            );
            write = false;
            0
        }
        Mret => {
            next = hart.mret();
            write = false;
            0
        }
        Csrrw | Csrrs | Csrrc | Csrrwi | Csrrsi | Csrrci => {
            let csr = hart.core.csr(w >> 20);
            let source = if matches!(op, Csrrw | Csrrs | Csrrc) {
                a
            } else {
                rs1(w) as u32
            };
            // CSRRS/CSRRC write only for a nonzero source field.
            let writes = matches!(op, Csrrw | Csrrwi) || rs1(w) != 0;
            match csr {
                Some(i) if !(writes && hart.core.csrs[i].read_only) => {
                    let old = hart.read(i);
                    if writes {
                        hart.write(
                            i,
                            match op {
                                Csrrw | Csrrwi => source,
                                Csrrs | Csrrsi => old | source,
                                _ => old & !source,
                            },
                        );
                    }
                    old
                }
                // Undeclared CSR or write to a read-only CSR.
                _ => {
                    next = hart.trap(pc, CAUSE_ILLEGAL_INSTRUCTION, w);
                    write = false;
                    0
                }
            }
        }
        _ => arithmetic(op, w, a, b).context("unknown arithmetic operation")?,
    };
    // An uncompressed program cannot resume at a halfword boundary.
    // The hardware proof uses the same instruction address contract.
    ensure!(
        next % 4 == 0,
        "misaligned RV instruction address {next:08x}"
    );
    if write && rd(w) != 0 {
        regs[rd(w)] = value;
    }
    Ok(Step::Next(next))
}
