//! RV32 lifting for `tailor_core::liveness`, used to skip spills of dead
//! scratch registers in fallback stubs.
//!
//! Register effects come from the RV32IM definitions through
//! `effect_analysis`. Control flow is read from the encoding. The rules are
//! conservative and assume no calling convention:
//!
//! - x0 is hardwired and absent from every mask. Bit n is register xn.
//! - JAL with a link is a call into its known callee. JALR with a link is an
//!   indirect call. Returns and other JALRs are unknown jumps, which make
//!   every register live.
//! - ECALL, EBREAK, MRET, Zicsr, words outside RV32IM and anything the
//!   effect analysis cannot describe read every register and have unknown
//!   successors. Traps and trap returns transfer control to code chosen by
//!   CSRs (mtvec, mepc), and a CSR access may itself trap (undeclared or
//!   read-only CSR), so no core profile narrows this yet.
//! - Edges that leave the supplied code make every register live.
use crate::{
    definitions,
    isa::{self, Op, imm_b, imm_j, rd},
};
use anyhow::Result;
use std::collections::BTreeMap;
use tailor_core::{
    effect_analysis::analyze,
    isa_specification::{ArchitecturalRegister, ISA},
    liveness::{Analysis, Control, Instruction},
};

/// x1 to x31.
pub const UNIVERSE: u64 = 0xffff_fffe;

fn mask<'a>(registers: impl IntoIterator<Item = &'a ArchitecturalRegister>) -> u64 {
    registers
        .into_iter()
        .filter(|&r| *r == definitions::gpr(r.identifier) && r.identifier < 32)
        .fold(0, |m, r| m | 1 << r.identifier)
        & UNIVERSE
}

/// Lift one word at `pc`. Anything not understood reads and may write every
/// register and has unknown successors.
pub fn lift(spec: &ISA, pc: u32, word: u32) -> Instruction {
    let unknown = Instruction {
        address: pc.into(),
        size: 4,
        reads: UNIVERSE,
        writes: 0,
        possible_writes: UNIVERSE,
        control: Control::Unknown,
    };
    let Some(op) = isa::decode(word) else {
        return unknown;
    };
    if matches!(op, Op::Ecall | Op::Ebreak) || isa::zicsr_op(op) {
        return unknown;
    }
    let Some(known) = definitions::decode_word(spec, word)
        .map(|decoded| analyze(spec, &decoded))
        .and_then(|accesses| accesses.known().cloned())
    else {
        return unknown;
    };
    let control = match op {
        Op::Jal if rd(word) == 0 => Control::Branch {
            targets: vec![pc.wrapping_add(imm_j(word)).into()],
            falls_through: false,
        },
        Op::Jal => Control::Call {
            target: Some(pc.wrapping_add(imm_j(word)).into()),
        },
        Op::Jalr if rd(word) == 0 => Control::Unknown,
        Op::Jalr => Control::Call { target: None },
        _ if word & 0x7f == 0x63 => Control::Branch {
            targets: vec![pc.wrapping_add(imm_b(word)).into()],
            falls_through: true,
        },
        _ => Control::Next,
    };
    let writes = mask(&known.registers_definitely_written);
    Instruction {
        address: pc.into(),
        size: 4,
        reads: mask(&known.registers_read),
        writes,
        possible_writes: mask(&known.registers_possibly_written) & !writes,
        control,
    }
}

/// For each address, the registers (bit n = xn) that no execution reads
/// after the instruction there before overwriting them.
pub fn dead_after(code: &BTreeMap<u32, u32>) -> Result<BTreeMap<u32, u32>> {
    let spec = definitions::isa();
    let lifted = code.iter().map(|(&pc, &w)| lift(&spec, pc, w)).collect();
    let analysis = Analysis::new(lifted, UNIVERSE)?;
    Ok(code
        .keys()
        .enumerate()
        .map(|(i, &pc)| (pc, !analysis.live_out(i) as u32 & UNIVERSE as u32))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The adapter agrees with a hand-written effect table for each family.
    #[test]
    fn lifted_effects_match_the_encoding() {
        let spec = definitions::isa();
        let x = |n: u32| 1u64 << n;
        let cases: [(u32, u64, u64, Control); 10] = [
            (0x0020_81b3, x(1) | x(2), x(3), Control::Next), // add x3,x1,x2
            (0x0020_8033, 0, 0, Control::Next),              // add x0,x1,x2
            (0x0041_2283, x(2), x(5), Control::Next),        // lw x5,4(x2)
            (0x0051_2423, x(2) | x(5), 0, Control::Next),    // sw x5,8(x2)
            (0x02c5_c533, x(11) | x(12), x(10), Control::Next), // div x10,x11,x12
            (
                0x0020_8463, // beq x1,x2,8
                x(1) | x(2),
                0,
                Control::Branch {
                    targets: vec![0x108],
                    falls_through: true,
                },
            ),
            (
                0x0080_00ef, // jal x1,8
                0,
                x(1),
                Control::Call {
                    target: Some(0x108),
                },
            ),
            (
                0x0080_006f, // j 8
                0,
                0,
                Control::Branch {
                    targets: vec![0x108],
                    falls_through: false,
                },
            ),
            (0x0000_8067, x(1), 0, Control::Unknown), // ret
            (0x0003_00e7, x(6), x(1), Control::Call { target: None }), // jalr x1,x6
        ];
        for (word, reads, writes, control) in cases {
            let insn = lift(&spec, 0x100, word);
            assert_eq!(
                (insn.reads, insn.writes, insn.possible_writes, insn.control),
                (reads, writes, 0, control),
                "{word:08x}"
            );
        }
        // ECALL, EBREAK, MRET, CSRRW x5,mscratch,x6, CSRRS x1,mstatus,x0 and
        // an illegal word stay conservative even when the machine-mode core
        // defines their effects.
        let machine = definitions::core_isa(&crate::core_profile::Core::machine());
        for spec in [&spec, &machine] {
            for word in [
                0x0000_0073,
                0x0010_0073,
                0x3020_0073,
                0x3403_12f3,
                0x3000_20f3,
                0xffff_ffff,
            ] {
                let insn = lift(spec, 0x100, word);
                assert_eq!(
                    (insn.reads, insn.control),
                    (UNIVERSE, Control::Unknown),
                    "{word:08x}"
                );
            }
        }
    }

    #[test]
    fn overwritten_registers_are_dead_and_the_end_keeps_everything() -> Result<()> {
        let code = BTreeMap::from([
            (0, 0x02c5_c533),  // div x10,x11,x12
            (4, 0x0000_0293),  // li x5,0
            (8, 0x0000_0313),  // li x6,0
            (12, 0x0050_0463), // beq x0,x5,8
            (16, 0x0000_0393), // li x7,0
            (20, 0x0000_8067), // ret
        ]);
        let dead = dead_after(&code)?;
        assert_eq!(dead[&0] & (1 << 5 | 1 << 6), 1 << 5 | 1 << 6);
        // x7 is overwritten on one path only.
        assert_eq!(dead[&0] & 1 << 7, 0);
        assert_eq!(dead[&4] & 1 << 5, 0, "the branch reads x5");
        assert_eq!(dead[&20], 0);
        assert!(dead.values().all(|d| d & 1 == 0));
        Ok(())
    }
}
