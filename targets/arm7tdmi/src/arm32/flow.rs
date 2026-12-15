//! Conservative ARM register and NZCV liveness. This module lifts ARM words
//! into the target-neutral graph in `tailor_core::liveness`, which does the
//! control-flow and fixed-point analysis.
use tailor_core::liveness::{self, Control, Instruction};

pub const FLAGS: u32 = 1 << 16;
pub const ALL: u32 = (FLAGS << 1) - 1;
const PC: u32 = 1 << 15;

#[derive(Clone, Copy, Debug)]
enum Flow {
    Next,
    Branch(u32),
    Call(u32),
    Unknown,
}

#[derive(Clone, Copy, Debug)]
struct Effects {
    reads: u32,
    /// Definite, complete overwrites. Empty for predicated instructions.
    kills: u32,
    /// Predicated writes and partial NZCV updates.
    possible: u32,
    flow: Flow,
}

impl Effects {
    fn lift(pc: u32, w: u32) -> Self {
        let bit = |n: u32| (w >> n) & 1 != 0;
        let reg = |n: u32| 1 << (w >> n & 15);
        let (a, d, s, m) = (reg(16), reg(12), reg(8), reg(0));
        let op = w >> 21 & 15;
        let mut flow = Flow::Next;
        let (mut reads, writes) = match w >> 25 & 7 {
            5 => {
                let target = super::branch_target(pc, w);
                if bit(24) {
                    flow = Flow::Call(target);
                    (0, 1 << 14)
                } else {
                    flow = Flow::Branch(target);
                    (0, 0)
                }
            }
            4 => {
                let list = w & 0xffff;
                let wb = if bit(21) { a } else { 0 };
                if bit(20) {
                    (a, list | wb)
                } else {
                    (a | list, wb)
                }
            }
            0 if w & 0x0fff_fff0 == 0x012f_ff10 => (m, PC),
            0 if w & 0x0fb0_0ff0 == 0x0100_0090 => (a | m, d),
            0 if w & 0x0fc0_00f0 == 0x90 => (m | s | if bit(21) { d } else { 0 }, a),
            0 if w & 0x0f80_00f0 == 0x0080_0090 => (m | s | if bit(21) { a | d } else { 0 }, a | d),
            0 | 2 | 3 if bit(26) || w & 0x90 == 0x90 => {
                let indexed = if bit(26) { bit(25) } else { !bit(22) };
                let mut uses = a;
                if indexed {
                    uses |= m
                }
                if bit(26) && indexed && w & 0xff0 == 0x60 {
                    uses |= FLAGS
                } // RRX
                let wb = if bit(21) || !bit(24) { a } else { 0 };
                if bit(20) {
                    (uses, wb | d)
                } else {
                    (uses | d, wb)
                }
            }
            0 | 1 => {
                let mut uses = if matches!(op, 13 | 15) { 0 } else { a };
                if !bit(25) {
                    uses |= m;
                    if bit(4) {
                        uses |= s
                    }
                    if w & 0xff0 == 0x60 {
                        uses |= FLAGS
                    }
                }
                if matches!(op, 5..=7) {
                    uses |= FLAGS
                }
                let mut defs = if matches!(op, 8..=11) { 0 } else { d };
                // Logical S operations and multiplies preserve some flags. Only
                // a definite complete NZCV overwrite kills the whole group.
                if bit(20) && matches!(op, 2..=7 | 10 | 11) {
                    defs |= FLAGS
                }
                (uses, defs)
            }
            _ => (ALL, PC),
        };
        if writes & PC != 0 {
            flow = Flow::Unknown
        }
        // Writes too weak to end liveness. Bit 20 is S for data processing and
        // multiplies, where some forms leave C or V unchanged. Without S, opcodes
        // 8 to 11 encode status-register transfers.
        let partial = match w >> 25 & 7 {
            // Bits 7 and 4 mark multiplies, SWP and halfword transfers.
            0 if w & 0x90 == 0x90 => {
                let multiply = w & 0x60 == 0 && !bit(24);
                if multiply && bit(20) { FLAGS } else { 0 }
            }
            0 | 1 if bit(20) => FLAGS,
            0 | 1 if matches!(op, 8..=11) => d | FLAGS,
            6 | 7 => ALL, // coprocessor and SWI
            _ => 0,
        };
        let predicated = w >> 28 != 14;
        if predicated {
            reads |= FLAGS
        }
        Self {
            reads,
            kills: if predicated { 0 } else { writes },
            possible: partial | if predicated { writes } else { 0 },
            flow,
        }
    }

    fn instruction(pc: u32, w: u32) -> Instruction {
        let e = Self::lift(pc, w);
        Instruction {
            address: pc.into(),
            size: 4,
            reads: e.reads.into(),
            writes: e.kills.into(),
            possible_writes: e.possible.into(),
            control: match e.flow {
                Flow::Next => Control::Next,
                Flow::Branch(target) => Control::Branch {
                    targets: vec![target.into()],
                    falls_through: w >> 28 != 14,
                },
                Flow::Call(target) => Control::Call {
                    target: Some(target.into()),
                },
                // A failed condition would fall through, but the taken path
                // already requires all state.
                Flow::Unknown => Control::Unknown,
            },
        }
    }
}

/// Register effects for unconditional instructions. Callers must separately
/// check eligibility for any restricted execution model.
/// True when `w` behaves identically at any address: it neither reads nor
/// writes PC and always continues with the next word. Block merging copies
/// only such words out of the text (see docs/block-rewriting.md).
pub fn relocatable(w: u32) -> bool {
    let e = Effects::lift(0, w);
    matches!(e.flow, Flow::Next) && (e.reads | e.kills | e.possible) & PC == 0
}

pub(super) fn unconditional_effects(w: u32) -> (u32, u32) {
    debug_assert_eq!(w >> 28, 14);
    let effects = Effects::lift(0, w);
    (effects.reads, effects.kills)
}

/// The instruction graph feeds both profiling and translation. Decode each
/// instruction's effects once, then reuse the result for both analyses.
pub struct Analysis {
    /// PC of the static block leader for each instruction.
    pub blocks: Vec<u32>,
    pub live_out: Vec<u32>,
    /// Edges, block ranges and live-in sets, indexed like the program's code.
    pub graph: liveness::Analysis,
}

impl Analysis {
    /// `code` must be in increasing address order, as the ELF scan produces it.
    /// No profile observations are used as evidence that a path is impossible.
    pub(super) fn new(code: &[(u32, u32)]) -> Self {
        let lifted = code
            .iter()
            .map(|&(pc, w)| Effects::instruction(pc, w))
            .collect();
        let graph = liveness::Analysis::new(lifted, ALL.into())
            .expect("ARM code is sorted and its effects fit the register mask");
        // PCs and masks came from u32 values, so narrowing them is lossless.
        Self {
            blocks: (0..code.len())
                .map(|i| code[graph.blocks()[graph.block_of(i)].start].0)
                .collect(),
            live_out: (0..code.len()).map(|i| graph.live_out(i) as u32).collect(),
            graph,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn loops_predication_and_unknown_targets() {
        // MOV r1,#0; CMP r2,#1; MOVNE r3,r1; BNE back; BX lr
        let code = [
            (0, 0xe1a0_0000),
            (4, 0xe3a0_1000),
            (8, 0xe352_0001),
            (12, 0x11a0_3001),
            (16, 0x1aff_fffb),
            (20, 0xe12f_ff1e),
        ];
        let live = Analysis::new(&code).live_out;
        assert_eq!(live[0] & ((1 << 1) | FLAGS), 0);
        assert_ne!(live[0] & (1 << 3), 0); // skipped conditional write
        assert_ne!(live[2] & FLAGS, 0);
        assert_eq!(live[5], ALL);
        assert_eq!(
            Analysis::new(&[(0, 0xe1a00000), (8, 0xe3a01000)]).live_out[0],
            ALL
        );
    }

    /// Exact old results on generated programs. The generator mixes local and
    /// escaping branches, calls, predication, returns, address gaps and raw words.
    #[test]
    fn matches_the_original_arm_analysis() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut random = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 16) as u32
        };
        // Branches, calls, loops, predicated words, indirect jumps, gaps.
        let mut seen = [0usize; 6];
        let mut precise = 0; // sites where the fixed point found dead state
        for case in 0..4000 {
            let n = random() % 60;
            let mut pc = 0x10000;
            let mut code = vec![];
            for _ in 0..n {
                if random() % 24 == 0 {
                    pc += 4 * (1 + random() % 3);
                    seen[5] += 1;
                }
                let cond = if random() % 3 == 0 { random() % 15 } else { 14 } << 28;
                let w = match random() % 8 {
                    0 | 1 => {
                        // Mostly local targets, with some outside the code.
                        let target = 0x10000 + 4 * (random() % (n + 4));
                        let link = random() % 3 == 0;
                        seen[link as usize] += 1;
                        seen[2] += (target <= pc) as usize;
                        let offset = (target.wrapping_sub(pc + 8) >> 2) & 0xff_ffff;
                        cond | 0x0a00_0000 | (link as u32) << 24 | offset
                    }
                    2 if random() % 3 == 0 => {
                        seen[4] += 1;
                        // BX lr, MOV pc,r0, LDM with PC, LDR pc
                        let word = [0x12f_ff1e, 0x1a0_f000, 0x8bd_8010, 0x59f_f000];
                        cond | word[random() as usize % 4]
                    }
                    3 => random(),
                    // Data processing without a PC destination.
                    _ => cond | (random() & 0x03ff_6fff),
                };
                seen[3] += (w >> 28 != 14) as usize;
                code.push((pc, w));
                pc += 4;
            }
            let expected = original::Effects::all(&code);
            let actual = Analysis::new(&code);
            assert_eq!(
                actual.blocks,
                original::blocks(&code, &expected),
                "blocks {case}: {code:x?}"
            );
            assert_eq!(
                actual.live_out,
                original::liveness(&code, &expected),
                "live {case}: {code:x?}"
            );
            for (i, &(pc, w)) in code.iter().enumerate() {
                let (new, old) = (Effects::lift(pc, w), expected[i]);
                assert_eq!((new.reads, new.kills), (old.reads, old.kills), "{w:08x}");
                precise += (actual.live_out[i] != ALL) as usize;
                let live_in = old.reads | (actual.live_out[i] & !old.kills);
                assert_eq!(actual.graph.live_in(i), u64::from(live_in));
            }
        }
        assert!(seen.iter().all(|&count| count > 100), "{seen:?}");
        assert!(precise > 10_000, "{precise}");
    }

    #[test]
    fn weak_writes_are_possible() {
        let possible = |w| Effects::lift(0, w).possible;
        assert_eq!(possible(0x03a0_1000), 1 << 1); // MOVEQ r1,#0
        assert_eq!(possible(0xe3a0_1000), 0); // MOV r1,#0
        assert_eq!(possible(0xe3b0_1000), FLAGS); // MOVS keeps V
        assert_eq!(possible(0xe311_0001), FLAGS); // TST r1,#1
        assert_eq!(possible(0xe010_0291), FLAGS); // MULS r0,r1,r2
        assert_eq!(possible(0xe1d1_00b0), 0); // LDRH r0,[r1]
        assert_eq!(possible(0xe101_0092), 0); // SWP r0,r2,[r1]
        assert_eq!(possible(0xe10f_1000), FLAGS | 1 << 1); // MRS r1,CPSR
        assert_eq!(possible(0xef00_0000), ALL); // SWI
        assert_eq!(possible(0x0b00_0000), 1 << 14); // BLEQ
    }

    /// Frozen copy of the ARM-only analysis that preceded `tailor_core::liveness`.
    /// It exists only as the oracle for the differential test. Do not update it.
    mod original {
        use super::super::{ALL, FLAGS, PC};
        use std::collections::{HashMap, VecDeque};

        impl Effects {
            pub fn all(code: &[(u32, u32)]) -> Vec<Self> {
                code.iter().map(|&(pc, w)| Self::lift(pc, w)).collect()
            }
        }

        #[derive(Clone, Copy, Debug)]
        enum Flow {
            Next,
            Branch(u32),
            Unknown,
        }

        #[derive(Clone, Copy, Debug)]
        pub struct Effects {
            pub reads: u32,
            pub kills: u32,
            flow: Flow,
        }

        impl Effects {
            fn lift(pc: u32, w: u32) -> Self {
                let bit = |n: u32| (w >> n) & 1 != 0;
                let reg = |n: u32| 1 << (w >> n & 15);
                let (a, d, s, m) = (reg(16), reg(12), reg(8), reg(0));
                let op = w >> 21 & 15;
                let mut flow = Flow::Next;
                let (mut reads, writes) = match w >> 25 & 7 {
                    5 => {
                        flow = Flow::Branch(crate::arm32::branch_target(pc, w));
                        (0, if bit(24) { 1 << 14 } else { 0 })
                    }
                    4 => {
                        let list = w & 0xffff;
                        let wb = if bit(21) { a } else { 0 };
                        if bit(20) {
                            (a, list | wb)
                        } else {
                            (a | list, wb)
                        }
                    }
                    0 if w & 0x0fff_fff0 == 0x012f_ff10 => (m, PC),
                    0 if w & 0x0fb0_0ff0 == 0x0100_0090 => (a | m, d),
                    0 if w & 0x0fc0_00f0 == 0x90 => (m | s | if bit(21) { d } else { 0 }, a),
                    0 if w & 0x0f80_00f0 == 0x0080_0090 => {
                        (m | s | if bit(21) { a | d } else { 0 }, a | d)
                    }
                    0 | 2 | 3 if bit(26) || w & 0x90 == 0x90 => {
                        let indexed = if bit(26) { bit(25) } else { !bit(22) };
                        let mut uses = a;
                        if indexed {
                            uses |= m
                        }
                        if bit(26) && indexed && w & 0xff0 == 0x60 {
                            uses |= FLAGS
                        } // RRX
                        let wb = if bit(21) || !bit(24) { a } else { 0 };
                        if bit(20) {
                            (uses, wb | d)
                        } else {
                            (uses | d, wb)
                        }
                    }
                    0 | 1 => {
                        let mut uses = if matches!(op, 13 | 15) { 0 } else { a };
                        if !bit(25) {
                            uses |= m;
                            if bit(4) {
                                uses |= s
                            }
                            if w & 0xff0 == 0x60 {
                                uses |= FLAGS
                            }
                        }
                        if matches!(op, 5..=7) {
                            uses |= FLAGS
                        }
                        let mut defs = if matches!(op, 8..=11) { 0 } else { d };
                        // Logical S operations and multiplies preserve some flags. Only
                        // a definite complete NZCV overwrite kills the whole group.
                        if bit(20) && matches!(op, 2..=7 | 10 | 11) {
                            defs |= FLAGS
                        }
                        (uses, defs)
                    }
                    _ => (ALL, PC),
                };
                if writes & PC != 0 {
                    flow = Flow::Unknown
                }
                let predicated = w >> 28 != 14;
                if predicated {
                    reads |= FLAGS
                }
                Self {
                    reads,
                    kills: if predicated { 0 } else { writes },
                    flow,
                }
            }
        }

        /// Block IDs are the PCs of static leaders. An unresolved indirect target is
        /// conservative in liveness, regardless of its observed profile.
        pub fn blocks(code: &[(u32, u32)], effects: &[Effects]) -> Vec<u32> {
            let mut leaders = std::collections::HashSet::new();
            let mut expected = None;
            for (&(pc, _), effect) in code.iter().zip(effects) {
                if expected != Some(pc) {
                    leaders.insert(pc);
                }
                if let Flow::Branch(dst) = effect.flow {
                    leaders.insert(dst);
                }
                expected = matches!(effect.flow, Flow::Next).then_some(pc + 4);
            }
            let mut start = 0;
            code.iter()
                .map(|&(pc, _)| {
                    if leaders.contains(&pc) {
                        start = pc
                    }
                    start
                })
                .collect()
        }

        /// Compute a least fixed point over fallthrough, branches, calls and loops.
        /// Unknown control transfers and gaps in ARM mapping symbols demand all state.
        /// No profile observations are used as evidence that a path is impossible.
        pub fn liveness(code: &[(u32, u32)], effects: &[Effects]) -> Vec<u32> {
            let n = code.len();
            let index: HashMap<_, _> = code
                .iter()
                .enumerate()
                .map(|(i, &(pc, _))| (pc, i))
                .collect();
            let mut pred = vec![vec![]; n];
            let mut live = vec![0; n];
            for (i, &(pc, w)) in code.iter().enumerate() {
                let e = effects[i];
                let mut edge = |addr| {
                    if let Some(&j) = index.get(&addr) {
                        pred[j].push(i)
                    } else {
                        live[i] = ALL
                    }
                };
                match e.flow {
                    Flow::Next => edge(pc + 4),
                    Flow::Branch(dst) => {
                        edge(dst);
                        if w >> 28 != 14 || w & (1 << 24) != 0 {
                            edge(pc + 4)
                        }
                    }
                    Flow::Unknown => live[i] = ALL,
                }
            }
            let mut queue: VecDeque<_> = (0..n).rev().collect();
            while let Some(j) = queue.pop_front() {
                let e = effects[j];
                let required = e.reads | (live[j] & !e.kills);
                for &i in &pred[j] {
                    if required & !live[i] != 0 {
                        live[i] |= required;
                        queue.push_back(i)
                    }
                }
            }
            live
        }
    }
}
