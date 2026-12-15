//! Target-neutral control-flow and register liveness analysis.
//!
//! A target lifts each instruction to an [`Instruction`] and supplies the mask
//! of all tracked state (`universe`). [`Analysis`] builds the instruction graph
//! and computes the least fixed point of
//!
//! ```text
//! live_in  = reads | (live_out & !writes)
//! live_out = union of successor live_in, or the universe if any successor is unknown
//! ```
//!
//! The result is sound only if the target follows these conventions:
//!
//! - **Masks.** Give each register and each flag (or flag group) one bit. Omit
//!   hardwired registers such as RISC-V x0 from every mask and the universe.
//!   Treating a write to x0 as a definition would be wrong.
//! - **Definite writes.** `writes` lists state that is completely overwritten on
//!   every execution. Predicated writes and partial writes to a flag group go in
//!   `possible_writes`, which never ends liveness.
//! - **Reads.** Include condition flags for predicated instructions, stored
//!   values, address bases, and any old value merged into a partial write.
//! - **Calls.** Report the link register in `writes` and the target register of
//!   an indirect call in `reads`. No ABI is assumed. A known callee is analyzed
//!   through its own code, and an unknown callee makes everything live. A return
//!   is an indirect jump, hence `Control::Unknown`.
//! - **Traps.** A trap whose handler returns to the next instruction may use
//!   `Control::Next` if `reads` covers every register the handler can observe.
//!   Put its results in `writes` only if the handler always sets them. Use
//!   `Control::Unknown` if it may resume elsewhere or its contract is unknown.
//!   Faults on ordinary instructions are not modelled. A target must exclude
//!   them or mark such instructions `Unknown`.
//! - **Memory** is not tracked.
use anyhow::{Result, ensure};
use std::{
    collections::{HashMap, VecDeque},
    ops::Range,
};

/// Where execution may continue after an instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Control {
    /// Only the next sequential address.
    Next,
    /// Every possible target, plus the next address if `falls_through`.
    Branch {
        targets: Vec<u64>,
        falls_through: bool,
    },
    /// Transfer that is expected to return to the next address. This also covers
    /// conditional calls. `None` is an indirect callee.
    Call { target: Option<u64> },
    /// Indirect jump, return or any transfer the target cannot bound.
    Unknown,
}

/// Architectural effects of one instruction. See the module conventions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instruction {
    pub address: u64,
    /// Size in bytes. The sequential successor is `address + size`.
    pub size: u64,
    pub reads: u64,
    /// State overwritten in full on every execution.
    pub writes: u64,
    /// State that may change but is not certain to be overwritten.
    pub possible_writes: u64,
    pub control: Control,
}

impl Instruction {
    /// Everything this instruction alone may change, excluding callees.
    pub fn clobbers(&self) -> u64 {
        self.writes | self.possible_writes
    }
}

/// Instruction graph and liveness. Instructions are identified by their index
/// in the slice passed to [`Analysis::new`].
#[derive(Clone, Debug)]
pub struct Analysis {
    instructions: Vec<Instruction>,
    index: HashMap<u64, usize>,
    blocks: Vec<Range<usize>>,
    block_of: Vec<usize>,
    successors: Vec<Vec<usize>>,
    predecessors: Vec<Vec<usize>>,
    successors_known: Vec<bool>,
    branch_target: Vec<bool>,
    live_in: Vec<u64>,
    live_out: Vec<u64>,
}

impl Analysis {
    /// Addresses must be strictly increasing. Gaps are allowed and count as
    /// unknown code. An instruction boundary is any listed address, so a branch
    /// into the middle of an instruction is an unknown successor.
    pub fn new(instructions: Vec<Instruction>, universe: u64) -> Result<Self> {
        for insn in &instructions {
            ensure!(
                insn.size > 0 && insn.address.checked_add(insn.size).is_some(),
                "invalid instruction size {} at {:#x}",
                insn.size,
                insn.address
            );
            ensure!(
                (insn.reads | insn.clobbers()) & !universe == 0,
                "instruction at {:#x} uses untracked state",
                insn.address
            );
        }
        ensure!(
            instructions
                .windows(2)
                .all(|pair| pair[0].address < pair[1].address),
            "instruction addresses must be strictly increasing"
        );

        let n = instructions.len();
        let index: HashMap<_, _> = instructions
            .iter()
            .enumerate()
            .map(|(i, insn)| (insn.address, i))
            .collect();
        let mut graph = Self {
            index,
            blocks: vec![],
            block_of: vec![],
            successors: vec![vec![]; n],
            predecessors: vec![vec![]; n],
            successors_known: vec![true; n],
            branch_target: vec![false; n],
            live_in: vec![0; n],
            live_out: vec![0; n],
            instructions,
        };
        graph.connect();
        graph.split_blocks();
        graph.solve(universe);
        Ok(graph)
    }

    fn connect(&mut self) {
        for (i, insn) in self.instructions.iter().enumerate() {
            let (targets, sequential, mut known) = match &insn.control {
                Control::Next => (&[][..], true, true),
                // A transfer with no listed successor is a missing fact, not
                // evidence that execution stops.
                Control::Branch {
                    targets,
                    falls_through,
                } => (
                    targets.as_slice(),
                    *falls_through,
                    *falls_through || !targets.is_empty(),
                ),
                Control::Call { target } => (target.as_slice(), true, target.is_some()),
                Control::Unknown => (&[][..], false, false),
            };
            let next = sequential.then_some(insn.address + insn.size);
            for (address, jump) in targets
                .iter()
                .map(|&t| (t, true))
                .chain(next.map(|a| (a, false)))
            {
                let Some(&j) = self.index.get(&address) else {
                    known = false;
                    continue;
                };
                self.branch_target[j] |= jump;
                // A branch to the next instruction is still one edge.
                if !self.successors[i].contains(&j) {
                    self.successors[i].push(j);
                    self.predecessors[j].push(i);
                }
            }
            self.successors_known[i] = known;
        }
    }

    fn split_blocks(&mut self) {
        let mut expected = None;
        for (i, insn) in self.instructions.iter().enumerate() {
            if expected != Some(insn.address) || self.branch_target[i] {
                self.blocks.push(i..i);
            }
            let block = self.blocks.len() - 1;
            self.blocks[block].end = i + 1;
            self.block_of.push(block);
            expected = (insn.control == Control::Next).then_some(insn.address + insn.size);
        }
    }

    /// Sets only grow, so the worklist terminates at the unique least fixed
    /// point. Seeding in reverse order makes straight-line code converge fast.
    fn solve(&mut self, universe: u64) {
        let n = self.instructions.len();
        for i in 0..n {
            if !self.successors_known[i] {
                self.live_out[i] = universe;
            }
        }
        let mut queue: VecDeque<_> = (0..n).rev().collect();
        let mut queued = vec![true; n];
        while let Some(j) = queue.pop_front() {
            queued[j] = false;
            let insn = &self.instructions[j];
            let required = insn.reads | (self.live_out[j] & !insn.writes);
            self.live_in[j] = required;
            for &i in &self.predecessors[j] {
                if required & !self.live_out[i] != 0 {
                    self.live_out[i] |= required;
                    if !queued[i] {
                        queued[i] = true;
                        queue.push_back(i);
                    }
                }
            }
        }
    }

    pub fn instructions(&self) -> &[Instruction] {
        &self.instructions
    }

    /// Index of the instruction that starts at `address`.
    pub fn index_of(&self, address: u64) -> Option<usize> {
        self.index.get(&address).copied()
    }

    /// Maximal runs entered only at the top by *static* control flow. Every
    /// transfer, including a call, ends a block. Unknown transfers elsewhere can
    /// still enter at any address taken by the program (switch tables, function
    /// pointers). Code that moves or merges instructions must keep all original
    /// addresses valid or rule out such entries separately.
    pub fn blocks(&self) -> &[Range<usize>] {
        &self.blocks
    }

    /// Position in [`Self::blocks`] of the block holding instruction `i`.
    pub fn block_of(&self, i: usize) -> usize {
        self.block_of[i]
    }

    /// State needed just before instruction `i`.
    pub fn live_in(&self, i: usize) -> u64 {
        self.live_in[i]
    }

    /// State needed on some path after instruction `i`.
    pub fn live_out(&self, i: usize) -> u64 {
        self.live_out[i]
    }

    /// Known static successors. Incomplete unless [`Self::successors_known`].
    pub fn successors(&self, i: usize) -> &[usize] {
        &self.successors[i]
    }

    /// False if control may leave the supplied code or reach an unknown address.
    pub fn successors_known(&self, i: usize) -> bool {
        self.successors_known[i]
    }

    /// Static predecessors in ascending order, including fallthrough. A call
    /// precedes both its callee and its return address. Unknown transfers are
    /// not listed, so an empty result does not prove the code unreachable.
    pub fn predecessors(&self, i: usize) -> &[usize] {
        &self.predecessors[i]
    }

    /// Whether a known branch or call names instruction `i` as its target.
    pub fn is_branch_target(&self, i: usize) -> bool {
        self.branch_target[i]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: u64 = u64::MAX;

    fn insn(address: u64, reads: u64, writes: u64, control: Control) -> Instruction {
        Instruction {
            address,
            size: 4,
            reads,
            writes,
            possible_writes: 0,
            control,
        }
    }

    fn jump(target: u64, falls_through: bool) -> Control {
        Control::Branch {
            targets: vec![target],
            falls_through,
        }
    }

    #[test]
    fn unknown_successors_need_everything() {
        for control in [
            Control::Unknown,
            Control::Next, // runs off the end
            jump(400, false),
            jump(2, false), // middle of an instruction
            jump(400, true),
            Control::Call { target: None },
            Control::Call { target: Some(400) },
            Control::Branch {
                targets: vec![],
                falls_through: false,
            },
        ] {
            // Instruction 4 loops, so nothing is live unless 0 is unknown.
            let mut code = vec![insn(0, 0, 1, control.clone())];
            if control != Control::Next {
                code.push(insn(4, 0, 0, jump(4, false)));
            }
            let a = Analysis::new(code, ALL).unwrap();
            assert!(!a.successors_known(0), "{control:?}");
            assert_eq!(a.live_out(0), ALL, "{control:?}");
            assert_eq!(a.live_in(0), ALL & !1, "{control:?}");
        }
        // A gap between instructions is unknown code too.
        let a = Analysis::new(
            vec![insn(0, 0, 0, Control::Next), insn(8, 0, 0, jump(8, false))],
            ALL,
        )
        .unwrap();
        assert_eq!((a.live_out(0), a.live_out(1)), (ALL, 0));
        assert_eq!(a.blocks(), [0..1, 1..2]);
    }

    #[test]
    fn graph_queries_and_possible_writes() {
        // 0: define 1; 4: maybe define 1; 8: use 1, loop to 4; 12: self loop.
        let mut code = vec![
            insn(0, 0, 2, Control::Next),
            insn(4, 0, 0, Control::Next),
            insn(8, 2, 0, jump(4, true)),
            insn(12, 0, 0, jump(12, false)),
        ];
        code[1].possible_writes = 2;
        let a = Analysis::new(code, ALL).unwrap();
        assert_eq!(a.live_out(0), 2);
        assert_eq!(a.live_in(0), 0);
        assert_eq!(a.live_in(1), 2, "a possible write must not end liveness");
        assert_eq!(a.live_out(2), 2);
        assert_eq!(a.live_in(3), 0);
        assert_eq!(a.instructions()[1].clobbers(), 2);
        assert_eq!(a.blocks(), [0..1, 1..3, 3..4]);
        assert_eq!(a.block_of(2), 1);
        assert_eq!(a.successors(2), [1, 3]);
        assert_eq!(a.predecessors(1), [0, 2]);
        assert!(a.is_branch_target(1) && !a.is_branch_target(2));
        assert_eq!((a.index_of(8), a.index_of(9)), (Some(2), None));
        assert!((0..4).all(|i| a.successors_known(i)));
    }

    #[test]
    fn mixed_sizes_and_high_bits() {
        // Compressed instructions and a flag in bit 63.
        let flag = 1 << 63;
        let mut code = vec![
            insn(0, 0, flag, Control::Next),
            insn(2, flag, 0, Control::Next),
            insn(6, 0, 0, jump(6, false)),
        ];
        code[0].size = 2;
        let a = Analysis::new(code, ALL).unwrap();
        assert_eq!((a.live_in(0), a.live_out(0), a.live_out(1)), (0, flag, 0));
        assert_eq!(a.blocks(), [0..2, 2..3]);
    }

    #[test]
    fn rejects_bad_input() {
        let one = |address, reads| insn(address, reads, 0, Control::Next);
        assert!(Analysis::new(vec![one(0, 2)], 1).is_err());
        assert!(Analysis::new(vec![one(4, 0), one(0, 0)], 1).is_err());
        assert!(Analysis::new(vec![one(0, 0), one(0, 0)], 1).is_err());
        assert!(Analysis::new(vec![one(u64::MAX, 0)], 1).is_err());
        let mut empty = one(0, 0);
        empty.size = 0;
        assert!(Analysis::new(vec![empty], 1).is_err());
        assert!(Analysis::new(vec![], 1).unwrap().blocks().is_empty());
    }

    /// How an RV32 target with a returning environment call would use the API.
    #[test]
    fn riscv_like_calls_and_traps() {
        // x0 has no storage, so it is absent from all masks.
        let x = |n: u32| if n == 0 { 0 } else { 1u64 << n };
        let universe = u64::from(u32::MAX) & !1;
        let (zero, ra, sp, t0, t1) = (x(0), x(1), x(2), x(5), x(6));
        let (a0, a1, a7) = (x(10), x(11), x(17));
        let syscall_reads = (10..18).map(x).sum::<u64>();
        let code = vec![
            /* 0*/ insn(0x00, zero, a0, Control::Next), // li a0, 1
            /* 1*/ insn(0x04, zero, t0, Control::Next), // li t0, 2
            /* 2*/ insn(0x08, 0, ra, Control::Call { target: Some(0x24) }), // jal ra, f
            /* 3*/ insn(0x0c, a0 | zero, zero, Control::Next), // addi x0, a0, 0
            /* 4*/ insn(0x10, zero, a7, Control::Next), // li a7, 93
            /* 5*/ insn(0x14, syscall_reads, a0, Control::Next), // ecall
            /* 6*/ insn(0x18, a0 | zero, 0, jump(0x10, true)), // bne a0, x0, 4
            /* 7*/ insn(0x1c, t1, ra, Control::Call { target: None }), // jalr ra, t1
            /* 8*/ insn(0x20, 0, zero, jump(0x20, false)), // j .
            /* 9*/ insn(0x24, a0, a1, Control::Next), // f: mv a1, a0
            /*10*/ insn(0x28, ra, zero, Control::Unknown), // ret
        ];
        let a = Analysis::new(code, universe).unwrap();
        assert_eq!(a.live_out(10), universe, "the caller is unknown");
        assert_eq!(a.live_in(9), universe & !a1);
        // The callee overwrites a1, but the return edge still contributes it.
        assert_eq!(a.live_out(2), universe);
        assert_eq!(a.live_in(2), universe & !ra);
        assert_eq!(a.live_out(0) & a0, a0, "argument read by the callee");
        assert_eq!(a.live_in(1) & t0, 0);
        assert_eq!(a.live_out(4) & syscall_reads, syscall_reads);
        assert_eq!(a.live_in(4) & a7, 0);
        assert_eq!(a.live_out(6) & a7, a7, "the indirect callee may read it");
        // An indirect call reads its target, defines ra and returns here.
        assert_eq!((a.live_out(7), a.live_in(7)), (universe, universe & !ra));
        assert_eq!(a.successors(7), [8]);
        assert_eq!(a.live_in(8), 0);
        assert!(a.live_out(5) & sp != 0);
        assert!((0..11).all(|i| a.live_in(i) & 1 == 0), "x0 is never live");
        assert_eq!(a.blocks(), [0..3, 3..4, 4..7, 7..8, 8..9, 9..11]);
        assert_eq!(a.predecessors(9), [2]);
        assert_eq!(a.predecessors(4), [3, 6]);
        // A target that leaks x0 into a mask is rejected.
        assert!(Analysis::new(vec![insn(0, 0, 1, Control::Unknown)], universe).is_err());
    }
}
