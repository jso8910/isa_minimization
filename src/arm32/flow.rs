//! Conservative ARM register and NZCV liveness. Each node is an instruction
//! boundary, so a branch into the middle of a sequence remains well defined.
use std::collections::{HashMap, VecDeque};

pub const FLAGS: u32 = 1 << 16;
pub const ALL: u32 = (FLAGS << 1) - 1;
const PC: u32 = 1 << 15;

#[derive(Clone, Copy, Debug)]
enum Flow {
    Next,
    Branch(u32),
    Unknown,
}

#[derive(Clone, Copy, Debug)]
struct Effects {
    reads: u32,
    kills: u32,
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
                flow = Flow::Branch(super::branch_target(pc, w));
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

/// Register effects for unconditional instructions. Callers must separately
/// check eligibility for any restricted execution model.
pub(super) fn unconditional_effects(w: u32) -> (u32, u32) {
    debug_assert_eq!(w >> 28, 14);
    let effects = Effects::lift(0, w);
    (effects.reads, effects.kills)
}

/// The instruction graph feeds both profiling and translation. Decode each
/// instruction's effects once, then reuse the result for both analyses.
pub struct Analysis {
    pub blocks: Vec<u32>,
    pub live_out: Vec<u32>,
}

impl Analysis {
    pub(super) fn new(code: &[(u32, u32)]) -> Self {
        let effects: Vec<_> = code.iter().map(|&(pc, w)| Effects::lift(pc, w)).collect();
        Self {
            blocks: blocks(code, &effects),
            live_out: liveness(code, &effects),
        }
    }
}

/// Block IDs are the PCs of static leaders. An unresolved indirect target is
/// conservative in liveness, regardless of its observed profile.
fn blocks(code: &[(u32, u32)], effects: &[Effects]) -> Vec<u32> {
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
fn liveness(code: &[(u32, u32)], effects: &[Effects]) -> Vec<u32> {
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
}
