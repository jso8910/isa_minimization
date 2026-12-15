//! Lower one ARM word to a small certified ARM basis. When a fast instruction
//! is legal we use it directly. The fallback uses a private register bank,
//! allowing even guest SP and PC to be constrained like any other operand.
use super::arm::imm;
use super::flow::{ALL, FLAGS};
use crate::bdd::{Bdd, Id};
use anyhow::{Result, bail, ensure};
use tailor_core::capability::{Capability, Rule, RuleSet, Width};
use tailor_core::lowering::{self, Additive, Decision, Logic};
pub const AL: u32 = 0xe0000000;
pub fn branch(cc: u32, from: u32, to: u32) -> u32 {
    (cc << 28) | 0xa000000 | ((to.wrapping_sub(from + 8) >> 2) & 0xffffff)
}
pub fn dp(op: u32, d: u32, a: u32, b: u32) -> u32 {
    AL | (op << 21) | (d << 12) | (a << 16) | b
}
fn mem(load: bool, byte: bool, d: u32, a: u32, n: u32) -> u32 {
    AL | 0x05800000 | (load as u32) << 20 | (byte as u32) << 22 | (a << 16) | (d << 12) | n
}
// A constructive, sufficient certificate. Every word emitted by the slow
// path belongs to one of these families (the final image is checked again).
pub fn basis(b: &mut Bdd) -> Id {
    let mut root = 0;
    let mut add = |m, v| {
        let cube = b.cube(m, v);
        root = b.or(cube, root)
    };
    for cc in [0, 2, 4, 6, 14] {
        add(0xff000000, cc << 28 | 0xa000000)
    }
    // Only unshifted operands are required on general operations.
    for op in [0, 2, 4, 5, 6, 13, 15] {
        let unary = op == 13 || op == 15;
        let mask = 0xffe00ff0 | if unary { 0xf0000 } else { 0 };
        // Flag-setting subtraction has distinct carry and overflow effects.
        // Data-only subtraction can use the modular addition identity.
        add(
            mask | if op == 2 { 1 << 20 } else { 0 },
            dp(op, 0, 0, if op == 2 { 1 << 20 } else { 0 }),
        )
    }
    for sh in [0x80, 0xa0, 0xc0, 0xe0, 0x60] {
        let s = if sh == 0x80 { 1 << 20 } else { 0 };
        add(0xffef0ff0 | s, dp(13, 0, 0, sh | s))
    }
    for byte in [true, false] {
        add(0xffe00fff, mem(false, byte, 0, 0, 0))
    }
    add(0xffef0fc3, mem(false, false, 0, 12, 0));
    // Scratch registers r0..r12 suffice. A computed branch is MOV pc,rN.
    for shift in [0, 12, 16] {
        for r in 13..=15 {
            if shift == 12 && r == 15 {
                continue;
            }
            let reg = b.cube(15 << shift, r << shift);
            // Only apply Rm restrictions to register operands, never to a displacement.
            let scope = if shift == 0 {
                b.cube(0x0e000000, 0)
            } else {
                b.cube(0x08000000, 0)
            };
            let remove = b.and(reg, scope);
            let keep = b.not(remove);
            root = b.and(root, keep);
        }
    }
    let pc = b.cube(0x0800f000, 0xf000);
    let jump = b.cube(0xfffffff0, 0xe1a0f000);
    let keep = b.not(pc);
    root = b.and(root, keep);
    b.or(root, jump)
}
/// Capability rules for the guaranteed fallback, whole-image virtualization.
///
/// `Emit` tries a native word first at every step and otherwise uses one
/// fixed sequence built from `basis` families; it never chooses between two
/// alternative primitive sets. The native spill path (SP-relative slots) is
/// optional: when it fails, `rewrite::rewrite` virtualizes the whole image,
/// which addresses guest registers through r12 and emits only basis words.
/// The rules therefore partition `basis` exactly, one rule per family, with
/// each family restricted like `basis` (no r13-r15 operands, no PC
/// destination). Every capability is required, so `solve` accepts a legal
/// set exactly when `basis` is a subset of it. The test
/// `lowering_rules_partition_the_basis` enforces that equivalence.
///
/// - B EQ, B CS, B MI, B VS, B AL: flag tests, guards and jumps. Odd
///   conditions are complemented with a skip.
/// - AND, ADD, ADC, SBC, SUBS, MOV, MVN with an unshifted register operand.
///   ORR, EOR, BIC, data-only SUB and constants are lowered to these.
/// - MOVS LSL #1, MOV(S) LSR/ASR/ROR #1 and RRX: the immediate shifts.
/// - LDR, STR, LDRB, STRB `[rn, #0]`: guest memory accesses.
/// - LDR, STR `[r12, #0..60]`: the virtual register bank.
/// - MOV pc, rN: computed jumps.
///
/// Halfword and PC-relative accesses, writeback and offset addressing,
/// multiplies and block transfers are never emitted by this path; they stay legal only where the
/// caller requires them, for example as program words it cannot rewrite.
pub fn rules(b: &mut Bdd) -> RuleSet {
    use Capability as C;
    let root = basis(b);
    let mut family = |m: u32, v: u32| {
        let cube = b.cube(m, v);
        b.and(cube, root)
    };
    // Same families as `basis`, one encoding set each.
    let bcc = |cc: u32| (0xff00_0000, cc << 28 | 0x0a00_0000);
    let reg = |op: u32| {
        let unary = op == 13 || op == 15;
        (
            0xffe0_0ff0 | if unary { 0xf_0000 } else { 0 },
            dp(op, 0, 0, 0),
        )
    };
    // Only LSL #1 must set flags. The other shifts leave S free.
    let shift = |sh: u32, s: bool| {
        let s = if s { 1 << 20 } else { 0 };
        (0xffef_0ff0 | s, dp(13, 0, 0, sh | s))
    };
    // `basis` leaves L free in one family; split it into loads and stores.
    let access = |load: bool, byte: bool| (0xfff0_0fff, mem(load, byte, 0, 0, 0));
    let mut rule = |name: &str, yields, (m, v): (u32, u32)| {
        Rule::new(name, yields, 1).emits(name, family(m, v))
    };
    let mut rules = vec![
        rule("b eq", C::BranchIfZero, bcc(0)),
        rule("b cs", C::Target("branch-carry"), bcc(2)),
        rule("b mi", C::Target("branch-negative"), bcc(4)),
        rule("b vs", C::Target("branch-overflow"), bcc(6)),
        rule("b al", C::Jump, bcc(14)),
        rule("and", C::And, reg(0)),
        rule("subs", C::Target("subtract-flags"), {
            let (m, v) = reg(2);
            (m | 1 << 20, v | 1 << 20)
        }),
        rule("add", C::Add, reg(4)),
        rule("adc", C::Target("add-carry"), reg(5)),
        rule("sbc", C::Target("subtract-carry"), reg(6)),
        rule("mov", C::Move, reg(13)),
        rule("mvn", C::Not, reg(15)),
        rule(
            "movs lsl #1",
            C::Target("shift-left-flags"),
            shift(0x80, true),
        ),
        rule("mov lsr #1", C::ShiftRightLogical, shift(0xa0, false)),
        rule("mov asr #1", C::ShiftRightArithmetic, shift(0xc0, false)),
        rule("mov ror #1", C::Target("rotate"), shift(0xe0, false)),
        rule("mov rrx", C::Target("rotate-extend"), shift(0x60, false)),
        rule(
            "ldr [rn]",
            C::LoadComputed(Width::Word),
            access(true, false),
        ),
        rule(
            "str [rn]",
            C::StoreComputed(Width::Word),
            access(false, false),
        ),
        rule(
            "ldrb [rn]",
            C::LoadComputed(Width::Byte),
            access(true, true),
        ),
        rule(
            "strb [rn]",
            C::StoreComputed(Width::Byte),
            access(false, true),
        ),
        rule(
            "ldr/str [r12, #0..60]",
            C::Target("register-bank"),
            (0xffef_0fc3, mem(false, false, 0, 12, 0)),
        ),
        rule("mov pc, rn", C::JumpComputed, (0xffff_fff0, 0xe1a0_f000)),
    ];
    let derived = [
        // `unit` and `zero` build 0 and 1 from MVN, AND and ADD; `constant`
        // doubles and adds.
        Rule::new("binary constant", C::Constant, 1).needs([C::Not, C::And, C::Add]),
        // ~(~a + b) without touching flags.
        Rule::new("complement subtract", C::Subtract, 1).needs([C::Not, C::Add]),
        Rule::new("de Morgan or", C::Or, 1).needs([C::Not, C::And]),
        Rule::new("and-not xor", C::Xor, 1).needs([C::Not, C::And]),
    ];
    let mut required: Vec<C> = vec![];
    for rule in rules.iter().chain(&derived) {
        if !required.contains(&rule.yields) {
            required.push(rule.yields)
        }
    }
    rules.extend(derived);
    RuleSet::new(required, rules).expect("ARM lowering rules are well formed")
}
pub struct Emit<'a> {
    pub words: Vec<u32>,
    pub b: &'a Bdd,
    pub legal: Id,
    pub pc: u32,
    pub at: u32,
    // Native snippets save only registers they clobber. Virtual snippets
    // access guest registers through r12 and never touch the guest stack.
    pub virtualized: bool,
    live: u32,
    saved: u32,
    dirty: u32,
    pc_dest: bool,
    sp_dest: bool,
}
impl<'a> Emit<'a> {
    pub fn new(b: &'a Bdd, legal: Id, pc: u32, at: u32, virtualized: bool) -> Self {
        Self {
            words: vec![],
            b,
            legal,
            pc,
            at,
            virtualized,
            live: ALL,
            saved: 0,
            dirty: 0,
            pc_dest: false,
            sp_dest: false,
        }
    }
    pub fn with_live(mut self, live: u32) -> Self {
        if !self.virtualized {
            self.live = live;
        }
        self
    }
    pub fn ok(&self, w: u32) -> bool {
        self.b.test(self.legal, w)
    }
    fn push(&mut self, w: u32) {
        self.words.push(w)
    }
    fn pos(&self) -> u32 {
        self.at + 4 * self.words.len() as u32
    }
    fn skip(&mut self, mut cc: u32) -> usize {
        if cc < 8 && cc & 1 != 0 && !self.ok(branch(cc, self.pos(), self.pos() + 8)) {
            // Complement a single-flag test with a skip over the branch.
            self.push(branch(cc ^ 1, self.pos(), self.pos() + 8));
            cc = 14;
        }
        let i = self.words.len();
        self.push(cc << 28);
        i
    }
    fn patch_to(&mut self, i: usize, target: u32) {
        self.words[i] = branch(self.words[i] >> 28, self.at + i as u32 * 4, target)
    }
    fn patch(&mut self, i: usize) {
        self.patch_to(i, self.pos())
    }
    fn jump_if(&mut self, cc: u32, target: u32) {
        if self.ok(branch(cc, self.pos(), target)) {
            self.push(branch(cc, self.pos(), target));
        } else {
            let slot = self.skip(cc);
            self.patch_to(slot, target);
        }
    }
    fn guard(&mut self, cc: u32) {
        if cc == 14 {
            return;
        }
        let reject = self.pc + 4;
        if self.ok(branch(cc ^ 1, self.pos(), reject)) {
            self.push(branch(cc ^ 1, self.pos(), reject));
            return;
        }
        // The last success path falls straight into the snippet.
        fn emit(e: &mut Emit<'_>, tree: &Decision, good: &mut Vec<usize>, reject: u32, tail: bool) {
            match tree {
                Decision::Exit(true) if tail => {}
                Decision::Exit(true) => good.push(e.skip(14)),
                Decision::Exit(false) => e.push(branch(14, e.pos(), reject)),
                Decision::Test(flag, low, high) => {
                    let split = e.skip(2 * *flag as u32);
                    emit(e, low, good, reject, false);
                    e.patch(split);
                    emit(e, high, good, reject, tail);
                }
            }
        }
        let mut success = vec![];
        emit(
            self,
            &lowering::condition(super::arm::condition_table(cc)),
            &mut success,
            reject,
            true,
        );
        for slot in success {
            self.patch(slot);
        }
    }
    fn op(&mut self, op: u32, d: u32, a: u32, x: u32) {
        let w = dp(op, d, a, x);
        if self.ok(w) {
            self.push(w);
            return;
        }
        // These alternatives consume only unshifted operands. Only the
        // final logical instruction may write flags, preserving C and V.
        let flags = x & 0x100000;
        let b = x & 15;
        match op {
            3 | 7 => self.op(op - 1, d, b, a | flags),
            1 | 12 | 14 => {
                let mut free = [6, 7, 11].into_iter().filter(|r| *r != a && *r != b);
                let (Some(t0), Some(t1)) = (free.next(), free.next()) else {
                    self.push(w);
                    return;
                };
                let regs = [a, b, t0, t1];
                let table = match op {
                    1 => lowering::XOR,
                    12 => lowering::OR,
                    _ => lowering::AND_NOT,
                };
                let program = lowering::logic(table);
                for &(dest, step) in &program.steps {
                    match step {
                        Logic::Not(src) => self.complement(regs[dest], regs[src]),
                        Logic::And(l, r) => self.push(dp(0, regs[dest], regs[l], regs[r])),
                    }
                }
                let r = regs[program.result];
                self.push(dp(0, d, r, r | flags));
            }
            2 if flags == 0 => {
                let mut temps = [6, 7, 11].into_iter().filter(|&r| r != a && r != b);
                if let (Some(tmp), Some(one)) = (temps.next(), temps.next()) {
                    // The destination can be scratch until the final addition
                    // if it is neither input.
                    lowering::subtract(self, d, a, b, tmp, |emit, t| {
                        emit.unit(one);
                        emit.add(t, t, one);
                    });
                } else {
                    self.push(w);
                }
            }
            8..=11 => self.op([0, 1, 2, 4][(op - 8) as usize], 11, a, x),
            _ => self.push(w),
        }
    }
    fn mov(&mut self, d: u32, x: u32) {
        if d != x {
            self.op(13, d, 0, x)
        }
    }
    // Starting from zero, ~(~0 + ~0) gives one modulo 2^32 without
    // touching flags. Prefer the native immediate when it is legal.
    fn unit(&mut self, d: u32) {
        let mov = dp(13, d, 0, 1 << 25 | 1);
        if self.ok(mov) {
            self.push(mov);
        } else {
            self.zero(d);
            self.push(dp(15, d, 0, d));
            self.push(dp(4, d, d, d));
            self.push(dp(15, d, 0, d));
        }
    }
    fn zero(&mut self, d: u32) {
        let sub = dp(2, d, 0, 0);
        if self.ok(sub) {
            self.push(sub);
            return;
        }
        let input = u32::from(d == 0);
        self.complement(d, input);
        self.push(dp(0, d, input, d));
    }
    fn constant(&mut self, d: u32, x: u32) {
        // Try every rotated-byte encoding, including MVN and alternate rotations.
        for (op, value) in [(13, x), (15, !x)] {
            for rot in 0..16 {
                let byte = value.rotate_left(2 * rot);
                if byte <= 255 {
                    let w = dp(op, d, 0, 1 << 25 | rot << 8 | byte);
                    if self.ok(w) {
                        self.push(w);
                        return;
                    }
                }
            }
        }
        let start = self.words.len();
        for shift in [0, 8, 16, 24] {
            let val = (x >> shift) & 255;
            if val == 0 {
                continue;
            }
            let first = start == self.words.len();
            let w = dp(
                if first { 13 } else { 12 },
                d,
                if first { 0 } else { d },
                1 << 25 | ((16 - shift / 2) % 16) << 8 | val,
            );
            if !self.ok(w) {
                self.words.truncate(start);
                break;
            }
            self.push(w)
        }
        if self.words.len() > start {
            return;
        }
        // Binary construction needs only 0, 1 and register addition.
        if x == 0 {
            self.zero(d);
            return;
        }
        self.unit(d);
        for i in (0..31 - x.leading_zeros()).rev() {
            self.op(4, d, d, d);
            if x >> i & 1 != 0 {
                self.unit(11);
                self.op(4, d, d, 11)
            }
        }
    }
    fn shift(&mut self, d: u32, m: u32, kind: u32, n: u32, flags: bool) {
        let s = (flags as u32) << 20;
        let w = dp(13, d, 0, s | m | kind << 5 | n << 7);
        if self.ok(w) {
            self.push(w);
            return;
        }
        if n == 0 && kind == 0 {
            self.op(13, d, 0, s | m);
            return;
        }
        if n == 0 && kind == 3 {
            self.op(13, d, 0, s | m | 0x60);
            return;
        }
        // Minimum-cost decomposition by allowed immediate shift amounts.
        let count = if n == 0 { 32 } else { n as usize };
        let mut cost = [99; 33];
        let mut last = [0; 33];
        cost[0] = 0;
        for j in 1..=count {
            for k in 1..=j.min(31) {
                let src = if j == k { m } else { d };
                let x = dp(
                    13,
                    d,
                    0,
                    src | kind << 5 | (k as u32) << 7 | if j == count { s } else { 0 },
                );
                if cost[j - k] + 1 < cost[j] && self.ok(x) {
                    cost[j] = cost[j - k] + 1;
                    last[j] = k
                }
            }
        }
        if cost[count] == 99 && kind == 0 {
            if flags {
                if count > 1 {
                    lowering::shift_left(self, d, m, count as u32 - 1);
                }
                self.push(dp(13, d, 0, s | 0x80 | if count > 1 { d } else { m }));
            } else {
                lowering::shift_left(self, d, m, count as u32);
            }
            return;
        }
        let mut j = count;
        let mut seq = vec![];
        while j > 0 {
            let k = last[j].max(1);
            seq.push(dp(
                13,
                d,
                0,
                (if j == k { m } else { d })
                    | kind << 5
                    | (k as u32) << 7
                    | if j == count { s } else { 0 },
            ));
            j -= k
        }
        self.words.extend(seq.into_iter().rev())
    }
    pub(crate) fn slot(load: bool, d: u32, r: u32) -> u32 {
        // Our board reserves private scratch below the current SP on this single-threaded
        // board. Leave room for a complete descending store-multiple.
        mem(load, false, d, 13, 128 + r * 4) & !(1 << 23)
    }
    fn get(&mut self, d: u32, r: u32) {
        if r == 15 {
            self.constant(d, self.pc + 8)
        } else if self.virtualized {
            self.push(mem(true, false, d, 12, r * 4))
        } else {
            self.saved |= 1 << r;
            self.push(Self::slot(true, d, r))
        }
    }
    fn set(&mut self, r: u32, d: u32) {
        if self.virtualized {
            if r == 15 {
                self.mov(15, d);
                self.pc_dest = true
            } else {
                self.push(mem(false, false, d, 12, r * 4))
            }
        } else {
            self.dirty |= 1 << r;
            self.push(Self::slot(false, d, r));
            self.pc_dest |= r == 15;
            self.sp_dest |= r == 13;
        }
    }
    // Save flags without MRS. MOV with no shift keeps C and V, so r8 holds
    // a representative result for N/Z. r9 and r10 hold carry and overflow.
    fn save_flags(&mut self, nz: bool) {
        if nz {
            self.constant(8, 1);
            let i = self.skip(1);
            self.constant(8, 0);
            self.patch(i);
            let i = self.skip(5);
            self.op(15, 8, 0, 8);
            self.patch(i)
        }
        // ADC without S captures carry in constant time, even on cores
        // where an otherwise dead shifter carry differs from ARM's value.
        self.constant(9, 0);
        self.op(5, 9, 9, 9);
        self.constant(10, 0);
        let i = self.skip(7);
        self.constant(10, 1);
        self.patch(i)
    }
    fn restore(&mut self, nz: bool) {
        // Adding two sign bits overflows exactly when saved V was set.
        self.shift(10, 10, 0, 31, false);
        self.op(4, 10, 10, 10 | 1 << 20);
        self.op(13, 10, 0, 9 | 0xa0 | 1 << 20);
        if nz {
            self.op(13, 8, 0, 8 | 1 << 20)
        }
    }
    fn mult(&mut self, w: u32, wide: bool) {
        let (hi, lo, rs, rm) = (w >> 16 & 15, w >> 12 & 15, w >> 8 & 15, w & 15);
        let acc = w & 0x200000 != 0;
        let signed = wide && w & 0x400000 != 0;
        let flags = w & 0x100000 != 0;
        self.get(0, rm);
        self.get(1, rs);
        if acc {
            self.get(2, lo)
        } else {
            self.constant(2, 0)
        }
        if wide {
            if acc {
                self.get(3, hi)
            } else {
                self.constant(3, 0)
            }
        }
        if self.live & FLAGS != 0 {
            self.save_flags(!flags);
        }
        if wide {
            if signed {
                // Signed multiplier correction: unsigned bits of a negative multiplier
                // add one extra copy of the multiplicand to the high word.
                self.shift(4, 1, 2, 31, false);
                self.op(0, 4, 4, 0);
                self.op(2, 3, 3, 4);
                self.shift(4, 0, 2, 31, false)
            } else {
                self.constant(4, 0)
            }
        }
        // Stop as soon as no multiplier bits remain. Carry from the right shift
        // selects an addition, followed by a two-register left shift.
        let top = self.pos();
        self.shift(1, 1, 1, 1, true);
        let no = self.skip(3);
        self.op(4, 2, 2, if wide { 1 << 20 } else { 0 });
        if wide {
            self.op(5, 3, 3, 4)
        }
        self.patch(no);
        self.op(4, 0, 0, if wide { 1 << 20 } else { 0 });
        if wide {
            self.op(5, 4, 4, 4);
            self.op(8, 0, 1, 1 | 1 << 20)
        }
        self.jump_if(1, top);
        if self.live & FLAGS != 0 {
            self.restore(!flags);
        }
        if flags {
            if wide {
                self.op(8, 0, 3, 3 | 1 << 20);
                let i = self.skip(1);
                self.shift(5, 2, 0, 1, false);
                self.op(12, 5, 2, 5);
                self.shift(5, 5, 1, 1, false);
                self.op(8, 0, 5, 5 | 1 << 20);
                self.patch(i)
            } else {
                self.op(8, 0, 2, 2 | 1 << 20)
            }
        }
        self.set(hi, if wide { 3 } else { 2 });
        if wide {
            self.set(lo, 2)
        }
    }
    fn data(&mut self, w: u32) {
        let (op, rn, rd) = (w >> 21 & 15, w >> 16 & 15, w >> 12 & 15);
        let s = w & 0x100000;
        let logic = matches!(op, 0 | 1 | 8 | 9 | 12..=15);
        let unary = op == 13 || op == 15;
        if !unary {
            self.get(0, rn)
        }
        if w & 1 << 25 != 0 {
            self.constant(1, imm(w));
            if logic && s != 0 && w & 0xf00 != 0 {
                self.shift(7, 1, 0, 1, true);
            }
        } else {
            if w & 31 == 31 {
                self.constant(1, self.pc + 12)
            } else {
                self.get(1, w & 15)
            }
            let kind = w >> 5 & 3;
            if w & 16 == 0 {
                self.shift(1, 1, kind, w >> 7 & 31, logic && s != 0)
            } else {
                self.get(2, w >> 8 & 15);
                // ADC/SBC/RSC consume the old carry even with dead outputs.
                let preserve = self.live & FLAGS != 0 || matches!(op, 5..=7);
                if preserve {
                    self.save_flags(true);
                }
                self.constant(3, 255);
                self.op(0, 2, 2, 3 | 1 << 20);
                let empty = self.skip(0);
                self.constant(3, 1);
                let top = self.pos();
                self.shift(1, 1, kind, 1, true);
                if logic && s != 0 {
                    self.constant(9, 0);
                    let i = self.skip(3);
                    self.constant(9, 1);
                    self.patch(i)
                }
                self.op(2, 2, 2, 3 | 1 << 20);
                self.jump_if(1, top);
                self.patch(empty);
                if preserve {
                    self.restore(true);
                }
            }
        }
        let test = (8..=11).contains(&op);
        self.op(op, if test { 0 } else { 2 }, 0, s | 1);
        if !test {
            self.set(rd, 2)
        }
    }
    fn memory(&mut self, w: u32) {
        let (rn, rd) = (w >> 16 & 15, w >> 12 & 15);
        let bit = |i: u32| w >> i & 1 != 0;
        let half = !bit(26);
        self.get(0, rn);
        if half {
            if bit(22) {
                self.constant(1, (w >> 4 & 240) | (w & 15))
            } else {
                self.get(1, w & 15)
            }
        } else if bit(25) {
            self.get(1, w & 15);
            self.shift(1, 1, w >> 5 & 3, w >> 7 & 31, false)
        } else {
            self.constant(1, w & 4095)
        }
        self.op(if bit(23) { 4 } else { 2 }, 2, 0, 1);
        let base = if bit(24) { 2 } else { 0 };
        if !bit(20) {
            if rd == 15 {
                self.constant(3, self.pc + 12)
            } else {
                self.get(3, rd)
            }
        }
        self.push(mem(bit(20), half || bit(22), 3, base, 0));
        if half && bit(5) {
            self.constant(4, 1);
            self.op(4, 4, base, 4);
            if bit(20) {
                self.push(mem(true, true, 5, 4, 0));
                self.shift(5, 5, 0, 8, false);
                self.op(12, 3, 3, 5)
            } else {
                self.shift(5, 3, 1, 8, false);
                self.push(mem(false, true, 5, 4, 0))
            }
        }
        if half && bit(6) {
            let n = if bit(5) { 16 } else { 24 };
            self.shift(3, 3, 0, n, false);
            self.shift(3, 3, 2, n, false)
        }
        if !bit(24) || bit(21) {
            self.set(rn, 2)
        }
        if bit(20) {
            self.set(rd, 3)
        }
    }
    fn block(&mut self, w: u32) {
        let rn = w >> 16 & 15;
        let n = (w & 65535).count_ones() * 4;
        let inc = w & 1 << 23 != 0;
        let pre = w & 1 << 24 != 0;
        let load = w & 1 << 20 != 0;
        self.get(0, rn);
        self.constant(1, n);
        self.op(if inc { 4 } else { 2 }, 2, 0, 1);
        self.mov(3, if inc { 0 } else { 2 });
        self.constant(4, 4);
        if inc == pre {
            self.op(4, 3, 3, 4)
        }
        for r in 0..16 {
            if w >> r & 1 != 0 {
                if !load {
                    if r == 15 {
                        self.constant(5, self.pc + 12)
                    } else {
                        self.get(5, r)
                    }
                }
                self.push(mem(load, false, 5, 3, 0));
                if load && r != 15 {
                    self.set(r, 5)
                }
                self.op(4, 3, 3, 4)
            }
        }
        if w & 1 << 21 != 0 {
            self.set(rn, 2)
        }
        if load && w & 0x8000 != 0 {
            self.set(15, 5)
        }
    }
    // The destination itself is a free temporary for MOVs and non-aliasing
    // data operations. This avoids a save/restore pair on common hot paths.
    fn fast(&mut self, w: u32) -> bool {
        let (rn, rd, rm) = (w >> 16 & 15, w >> 12 & 15, w & 15);
        let op = w >> 21 & 15;
        let flags = w & 0x100000 != 0;
        let simple = rd != 15 && rn != 15 && !(8..=11).contains(&op);
        match w >> 25 & 7 {
            0 if simple && w & 16 == 0 && rm != 15 && op == 13 => {
                self.shift(rd, rm, w >> 5 & 3, w >> 7 & 31, flags);
            }
            1 if simple && op == 13 && !flags => {
                self.constant(rd, imm(w));
                if self.words.len() > 4
                    || self.words.len() > 1 && self.words.contains(&dp(13, 11, 0, 1 << 25 | 1))
                {
                    return false;
                }
            }
            1 if simple && rd != rn && !flags && op != 13 => {
                self.constant(rd, imm(w));
                if self.words.len() > 4
                    || self.words.len() > 1 && self.words.contains(&dp(13, 11, 0, 1 << 25 | 1))
                {
                    return false;
                }
                self.push(dp(op, rd, rn, rd));
            }
            0 if simple
                && rd != rn
                && w & 16 == 0
                && rm != 15
                && (!flags || matches!(op, 2..=7)) =>
            {
                self.shift(rd, rm, w >> 5 & 3, w >> 7 & 31, false);
                self.push(dp(op, rd, rn, rd | w & 0x100000));
            }
            3 if rd != 15 && rn != 15 && rm != 15 && rd != rn && w & 0x01300000 == 0x01100000 => {
                self.shift(rd, rm, w >> 5 & 3, w >> 7 & 31, false);
                self.push(dp(if w & 1 << 23 != 0 { 4 } else { 2 }, rd, rn, rd));
                self.push(mem(true, w & 1 << 22 != 0, rd, rd, 0));
            }
            4 if rn != 15 && w >> rn & 1 == 0 => {
                let down = w & 1 << 23 == 0;
                let pre = w & 1 << 24 != 0;
                let load = w & 1 << 20 != 0;
                let size = (w & 65535).count_ones() * 4;
                if w & 0x8000 != 0 {
                    return false;
                }
                let mut off = if down { -(size as i32) } else { 0 } + 4 * (pre != down) as i32;
                for r in 0..15 {
                    if w >> r & 1 != 0 {
                        let mut x = mem(load, false, r, rn, off.unsigned_abs());
                        if off < 0 {
                            x &= !(1 << 23)
                        }
                        self.push(x);
                        off += 4;
                    }
                }
                if w & 1 << 21 != 0 {
                    self.push(dp(if down { 2 } else { 4 }, rn, rn, (1 << 25) | size))
                }
            }
            _ => {
                // Applying predication to the trampoline branch may make the
                // original instruction legal with AL. Never relocate PC operands.
                if w >> 28 == 14
                    || !(matches!(w >> 25 & 7, 0..=3)
                        && rn != 15
                        && rd != 15
                        && rm != 15
                        && w >> 8 & 15 != 15)
                {
                    return false;
                }
                self.push(w & 0xfffffff | AL);
            }
        }
        self.push(branch(14, self.pos(), self.pc + 4));
        self.words.iter().all(|&x| self.ok(x))
    }
    pub fn lower(self, w: u32) -> Result<Vec<u32>> {
        self.lower_with_guard(w, false)
    }
    pub fn lower_with_guard(mut self, w: u32, guard: bool) -> Result<Vec<u32>> {
        // The first board instruction establishes SP. No spills are valid
        // before it. Construct its power-of-two constant by repeated doubling.
        if !self.virtualized && w == 0xe3a0d401 {
            self.unit(13);
            for _ in 0..24 {
                self.push(dp(4, 13, 13, 13))
            }
            self.push(branch(14, self.pos(), self.pc + 4));
            ensure!(
                self.words.iter().all(|&x| self.ok(x)),
                "startup requires virtual registers"
            );
            return Ok(self.words);
        }
        if !self.virtualized && !guard {
            if self.fast(w) {
                return Ok(self.words);
            }
            self.words.clear()
        }
        if self.virtualized || guard {
            self.guard(w >> 28);
        }
        let prefix = self.words.len();
        if self.virtualized {
            self.constant(12, 0x8000);
        }
        let mut dest = self.pc + 4;
        match w >> 25 & 7 {
            5 => {
                if w & 1 << 24 != 0 {
                    self.constant(0, dest);
                    self.set(14, 0)
                }
                dest = super::branch_target(self.pc, w)
            }
            4 => self.block(w),
            0 if w & 0x0ffffff0 == 0x012fff10 => {
                self.get(0, w & 15);
                self.set(15, 0)
            }
            0 if w & 0x0fb00ff0 == 0x01000090 => {
                // The simulated single-core board has no competing memory agents.
                self.get(0, w >> 16 & 15);
                self.get(1, w & 15);
                let byte = w & 1 << 22 != 0;
                self.push(mem(true, byte, 2, 0, 0));
                self.push(mem(false, byte, 1, 0, 0));
                self.set(w >> 12 & 15, 2)
            }
            0 if w & 0x0fc000f0 == 0x90 => self.mult(w, false),
            0 if w & 0x0f8000f0 == 0x00800090 => self.mult(w, true),
            0 if w & 0x90 == 0x90 => self.memory(w),
            0 | 1 => self.data(w),
            2 | 3 => self.memory(w),
            _ => bail!("unsupported instruction {w:x}"),
        }
        if !self.virtualized {
            ensure!(!(self.sp_dest && self.pc_dest), "two control destinations");
            // Branch displacements inside a snippet are relative and survive prefixing.
            let mut clobbered = self.saved;
            for &x in &self.words {
                if x >> 25 & 7 != 5 && (x & 1 << 26 == 0 || x & 1 << 20 != 0) {
                    clobbered |= 1 << (x >> 12 & 15)
                }
            }
            // Reads still require the old value in a slot, even for a dead
            // output. Only live, non-destination scratch values need restoring.
            let preserve = clobbered & self.live & !self.dirty;
            let mut save = vec![];
            for i in 0..15 {
                if (preserve | self.saved) >> i & 1 != 0 {
                    save.push(Self::slot(false, i, i))
                }
                if i != 13 && (preserve | self.dirty) >> i & 1 != 0 {
                    self.push(Self::slot(true, i, i))
                }
            }
            if self.sp_dest {
                self.push(Self::slot(true, 13, 13))
            }
            if self.pc_dest {
                self.push(Self::slot(true, 15, 15))
            }
            self.words.splice(prefix..prefix, save);
        }
        if !self.pc_dest {
            self.push(branch(14, self.pos(), dest))
        }
        ensure!(
            self.words.iter().all(|&x| self.ok(x)),
            "replacement outside ISA at {:x}",
            self.pc
        );
        Ok(self.words)
    }
}

impl Additive for Emit<'_> {
    type Reg = u32;
    fn complement(&mut self, dest: u32, src: u32) {
        self.push(dp(15, dest, 0, src));
    }
    fn add(&mut self, dest: u32, a: u32, b: u32) {
        self.push(dp(4, dest, a, b));
    }
}
