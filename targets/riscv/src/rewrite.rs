//! Address-stable lowering of RV32 arithmetic and direct conditions.
//! Stubs save scratch state and retain the original control destinations.
//! A scratch register that is dead after the original instruction (see
//! `crate::liveness`) is neither saved nor restored, and a live scratch
//! register is renamed to an unused dead one when that keeps every word
//! legal. Where several recipes exist the emitter picks the shortest one
//! whose words are all legal; see docs/fallback-basis.md.
use crate::{
    isa::{self, Op, imm_b, imm_i, rd, rs1, rs2},
    program::{EXTRA, NOP, Program},
};
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, path::Path, time::Instant};
use tailor_core::{
    bdd::{Bdd, Id},
    lowering::{self, Additive, Logic},
};

/// Identifies the rewriter's output format. Bump it whenever a change can
/// alter `application_rewritten.elf` for the same input, witnesses and
/// options, so `verify` can report saved runs from older rewriters as stale
/// instead of as an unexplained replay mismatch. Runs saved before this
/// field existed have no `rewrite-provenance.json` and count as stale.
pub const REWRITER_VERSION: u32 = 2;

const SP: usize = 2;
const A: usize = 5;
const B: usize = 6;
const AH: usize = 7;
const LO: usize = 28;
const HI: usize = 29;
const TMP: usize = 30;
const N: usize = 31;
const SA: usize = 10;
const SB: usize = 11;
const X: usize = 12;
const SCRATCH: [usize; 10] = [A, B, AH, LO, HI, TMP, N, SA, SB, X];
// These scratch registers are reserved for lowering primitive operations
// inside a snippet. They are spilled only if a fallback actually uses them.
const P: usize = 14;
const Q: usize = 15;
const R: usize = 16;
const T: usize = 17;
const EXTRA_SCRATCH: [usize; 4] = [P, Q, R, T];
const FRAME: i32 = 64;

fn i(op: u32, f: u32, d: usize, a: usize, imm: i32) -> u32 {
    ((imm as u32 & 4095) << 20) | (a as u32) << 15 | f << 12 | (d as u32) << 7 | op
}
fn r(f: u32, high: u32, d: usize, a: usize, b: usize) -> u32 {
    high << 25 | (b as u32) << 20 | (a as u32) << 15 | f << 12 | (d as u32) << 7 | 0x33
}
fn store(b: usize, off: i32) -> u32 {
    let v = off as u32;
    (v >> 5) << 25 | (b as u32) << 20 | (SP as u32) << 15 | 2 << 12 | (v & 31) << 7 | 0x23
}

fn jump(pc: u32, dest: u32) -> Result<u32> {
    let diff = i64::from(dest) - i64::from(pc);
    ensure!(
        (-0x100000..0x100000).contains(&diff) && diff % 4 == 0,
        "RV redirect {pc:#x} to {dest:#x} outside JAL range"
    );
    let b = diff as u32;
    Ok(((b >> 20) & 1) << 31
        | ((b >> 1) & 0x3ff) << 21
        | ((b >> 11) & 1) << 20
        | ((b >> 12) & 0xff) << 12
        | 0x6f)
}

/// Loop shape of a recipe, for the dynamic cost estimate. Straight-line
/// recipes cost their static size; loops use per-family estimates.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Loop {
    None,
    Shift,
    Multiply,
    WideMultiply,
    Divide,
}

/// Size and estimated executed instructions of one lowered site.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cost {
    pub words: usize,
    pub instructions: u64,
}

impl Loop {
    /// Estimated instructions per visit. Straight-line and branch stubs
    /// count every word, so both exits are charged; loop figures are the
    /// calibrated per-family estimates and are not exact.
    fn instructions(self, words: usize) -> u64 {
        let w = words as u64;
        match self {
            Loop::None => w,
            Loop::Shift => w + 60,
            Loop::Multiply => 100.max(w * 2),
            Loop::WideMultiply => 190.max(w * 3),
            Loop::Divide => 325.max(w * 6),
        }
    }
}

/// `value` as ADDI digits joined by SLLI, built in `d` alone: the low
/// signed 12 bits are added after the rest is built and shifted by its
/// trailing zero count. None if a SLLI word is illegal. At most three
/// digits, since each shift is at least 12.
fn shifted_constant(d: usize, value: u32, legal: &dyn Fn(u32) -> bool) -> Option<Vec<u32>> {
    let lo = isa::sign(value & 4095, 12) as i32;
    if value == lo as u32 {
        return Some(vec![i(0x13, 0, d, 0, lo)]);
    }
    let rest = value.wrapping_sub(lo as u32);
    let shift = rest.trailing_zeros();
    let mut words = shifted_constant(d, ((rest as i32) >> shift) as u32, legal)?;
    let slli = i(0x13, 1, d, d, shift as i32);
    legal(slli).then_some(())?;
    words.push(slli);
    if lo != 0 {
        words.push(i(0x13, 0, d, d, lo));
    }
    Some(words)
}

/// Register fields (rd, rs1, rs2) present in the formats stubs emit.
fn fields(word: u32) -> [bool; 3] {
    match word & 0x7f {
        0x13 | 0x03 | 0x67 => [true, true, false],
        0x33 => [true, true, true],
        0x63 | 0x23 => [false, true, true],
        0x37 | 0x17 | 0x6f => [true, false, false],
        _ => [false; 3],
    }
}

const SHIFTS: [u32; 3] = [7, 15, 20];

/// Registers a word names (bit n = xn).
fn registers(word: u32) -> u32 {
    (0..3)
        .filter(|&k| fields(word)[k])
        .fold(0, |m, k| m | 1 << ((word >> SHIFTS[k]) & 31))
}

/// `word` with every field naming `from` changed to `to`.
fn rename(word: u32, from: usize, to: usize) -> u32 {
    (0..3).fold(word, |w, k| {
        if fields(word)[k] && (w >> SHIFTS[k]) & 31 == from as u32 {
            w & !(31 << SHIFTS[k]) | (to as u32) << SHIFTS[k]
        } else {
            w
        }
    })
}

struct Code<'a> {
    words: Vec<u32>,
    shape: Loop,
    legal: &'a dyn Fn(u32) -> bool,
    // Inputs that must be read from their entry values after an earlier
    // operand copy could have overwritten them.
    reloads: u32,
    // First local branch that could not be encoded. Reported by `stub`.
    fault: Option<anyhow::Error>,
}

impl Additive for Code<'_> {
    type Reg = usize;
    /// `xori d, src, -1`, else `sub d, x0, src; addi d, d, -1` (rule
    /// `sub-not`), since -src - 1 = !src.
    fn complement(&mut self, d: usize, src: usize) {
        let word = i(0x13, 4, d, src, -1);
        let negate = r(0, 0x20, d, 0, src);
        if !(self.legal)(word) && (self.legal)(negate) {
            self.words.push(negate);
            self.words.push(i(0x13, 0, d, d, -1));
        } else {
            self.words.push(word);
        }
    }
    fn add(&mut self, d: usize, a: usize, b: usize) {
        self.words.push(r(0, 0, d, a, b));
    }
}

impl Code<'_> {
    fn increment(&mut self, d: usize) {
        self.words.push(i(0x13, 0, d, d, 1));
    }
    fn op(&mut self, f: u32, d: usize, a: usize, b: usize) {
        self.binary(f, 0, d, a, b);
    }
    fn sub(&mut self, d: usize, a: usize, b: usize) {
        self.binary(0, 0x20, d, a, b);
    }
    fn binary(&mut self, f: u32, high: u32, d: usize, a: usize, b: usize) {
        let word = r(f, high, d, a, b);
        if (self.legal)(word) {
            self.words.push(word);
            return;
        }
        match isa::decode(word) {
            Some(Op::Sub) => {
                lowering::subtract(self, d, a, b, P, Self::increment);
            }
            Some(Op::Or | Op::Xor) => {
                let regs = [a, b, P, Q];
                let plan = lowering::logic(if f == 4 { lowering::XOR } else { lowering::OR });
                for &(dest, step) in &plan.steps {
                    match step {
                        Logic::Not(src) => self.complement(regs[dest], regs[src]),
                        Logic::And(l, rhs) => {
                            self.words.push(r(7, 0, regs[dest], regs[l], regs[rhs]))
                        }
                    }
                }
                self.mov(d, regs[plan.result]);
            }
            Some(Op::Sll) => {
                self.shape = Loop::Shift;
                self.words.push(i(0x13, 0, T, 0, 31));
                self.words.push(r(7, 0, T, b, T));
                self.mov(d, a);
                let done = self.branch(0, T, 0);
                let top = self.here();
                self.add(d, d, d);
                self.words.push(i(0x13, 0, T, T, -1));
                let back = self.branch(1, T, 0);
                self.patch(back, top);
                self.patch(done, self.here());
            }
            Some(Op::Sra) => {
                self.words.push(i(0x13, 0, T, 0, 31));
                self.words.push(r(5, 0, P, a, T));
                let positive = self.branch(0, P, 0);
                // On a negative word, complement before and after the
                // logical shift so the injected bits become ones.
                self.complement(P, a);
                self.words.push(r(5, 0, d, P, b));
                self.complement(d, d);
                let done = self.local_jump();
                self.patch(positive, self.here());
                self.words.push(r(5, 0, d, a, b));
                self.patch(done, self.here());
            }
            Some(Op::Slt | Op::Sltu) => {
                self.words.push(i(0x13, 0, T, 0, 31));
                self.words.push(r(5, 0, P, a, T));
                self.words.push(r(5, 0, Q, b, T));
                let same_sign = self.branch(0, P, Q);
                self.mov(d, if f == 2 { P } else { Q });
                let done = self.local_jump();
                self.patch(same_sign, self.here());
                // With equal sign bits, subtraction cannot overflow and
                // its sign determines both signed and unsigned order.
                lowering::subtract(self, P, a, b, P, Self::increment);
                self.words.push(r(5, 0, d, P, T));
                self.patch(done, self.here());
            }
            _ => self.words.push(word),
        }
    }
    fn imm(&mut self, f: u32, d: usize, a: usize, v: i32) {
        let word = i(0x13, f, d, a, v);
        if (self.legal)(word) {
            self.words.push(word);
        } else if f == 1 {
            let count = (v & 31) as u32;
            if count == 0 {
                self.mov(d, a);
            } else {
                // Retain the shorter register shift when it is available.
                let shifted = r(1, 0, d, a, T);
                if (self.legal)(shifted) && count > 2 {
                    self.words.push(i(0x13, 0, T, 0, count as i32));
                    self.words.push(shifted);
                } else {
                    lowering::shift_left(self, d, a, count);
                }
            }
        } else if let Some((f, high)) = isa::decode(word).and_then(isa::register_form) {
            // X is spare at the immediate sites of the M recipes.
            let v = if f == 5 { v & 31 } else { v };
            self.words.push(i(0x13, 0, X, 0, v));
            self.binary(f, high, d, a, X);
        } else {
            self.words.push(word);
        }
    }
    fn mov(&mut self, d: usize, a: usize) {
        if d != a {
            self.words.push(i(0x13, 0, d, a, 0));
        }
    }
    /// Build `value` in `d`, touching no other register. Candidates: one
    /// ADDI; LUI and ADDI (rule `lui-constant`); ADDI digits joined by SLLI
    /// (rule `slli-constant`); 11-bit ADDI digits joined by additions (rule
    /// `addi-digits`). The shortest candidate whose words are all legal wins.
    fn constant(&mut self, d: usize, value: u32) {
        let lo = isa::sign(value & 4095, 12) as i32;
        if value == lo as u32 {
            self.words.push(i(0x13, 0, d, 0, lo));
            return;
        }
        let mut best: Option<Vec<u32>> = None;
        let mut offer = |words: Vec<u32>| {
            if best.as_ref().is_none_or(|b| words.len() < b.len()) {
                best = Some(words);
            }
        };
        let lui = value.wrapping_sub(lo as u32) | (d as u32) << 7 | 0x37;
        if (self.legal)(lui) {
            offer(if lo != 0 {
                vec![lui, i(0x13, 0, d, d, lo)]
            } else {
                vec![lui]
            });
        }
        if let Some(words) = shifted_constant(d, value, self.legal) {
            offer(words);
        }
        // Positive 11-bit digits fit ADDI, even when the sign bit of the
        // resulting word is set. Only the destination is live here.
        let start = self.words.len();
        let mut source = 0;
        for shift in [22, 11, 0] {
            let digit = (value >> shift) & 2047;
            if source != 0 {
                lowering::shift_left(self, d, d, 11);
            }
            if digit != 0 || (source == 0 && shift == 0) {
                self.words.push(i(0x13, 0, d, source, digit as i32));
                source = d;
            }
        }
        let digits = self.words.split_off(start);
        offer(digits);
        self.words
            .extend(best.expect("the digit recipe always exists"));
    }
    fn here(&self) -> usize {
        self.words.len()
    }
    fn raw_branch(&mut self, f: u32, a: usize, b: usize) -> usize {
        let at = self.here();
        self.words
            .push((b as u32) << 20 | (a as u32) << 15 | f << 12 | 0x63);
        at
    }
    fn local_jump(&mut self) -> usize {
        let at = self.here();
        self.words.push(0x6f);
        at
    }
    /// Branch on `f` and return the word to patch with the taken target.
    /// Recipes, in order: the native branch; the inverse branch over a JAL
    /// (rule `bne-jump` for BEQ); for the ordered conditions, SLT or SLTU
    /// into R and a branch on R. An illegal BEQ or BNE with no legal inverse
    /// is emitted as is and rejected by the final legality check.
    fn branch(&mut self, f: u32, a: usize, b: usize) -> usize {
        let word = |f: u32| (b as u32) << 20 | (a as u32) << 15 | f << 12 | 0x63;
        if (self.legal)(word(f)) {
            return self.raw_branch(f, a, b);
        }
        if (self.legal)(word(f ^ 1)) || f == 1 {
            let skip = self.raw_branch(f ^ 1, a, b);
            let target = self.local_jump();
            self.patch(skip, self.here());
            return target;
        }
        if f == 0 {
            return self.raw_branch(f, a, b);
        }
        self.binary(if f < 6 { 2 } else { 3 }, 0, R, a, b);
        self.branch(if f & 1 == 0 { 1 } else { 0 }, R, 0)
    }
    fn patch(&mut self, at: usize, to: usize) {
        if self.words[at] == 0x6f {
            match jump(at as u32 * 4, to as u32 * 4) {
                Ok(word) => self.words[at] = word,
                Err(e) => _ = self.fault.get_or_insert(e),
            }
        } else {
            let b = ((to as i32 - at as i32) * 4) as u32;
            if !(-4096..4096).contains(&(b as i32)) {
                self.fault
                    .get_or_insert_with(|| anyhow::anyhow!("stub branch {b:#x} out of range"));
            }
            self.words[at] |= ((b >> 12) & 1) << 31
                | ((b >> 5) & 63) << 25
                | ((b >> 1) & 15) << 8
                | ((b >> 11) & 1) << 7;
        }
    }
    fn source(&mut self, dest: usize, source: usize) {
        if source == SP {
            self.imm(0, dest, SP, FRAME);
        } else if let Some(slot) = SCRATCH.iter().position(|&n| n == source) {
            self.reloads |= 1 << source;
            self.words.push(i(3, 2, dest, SP, 4 * slot as i32));
        } else {
            self.mov(dest, source);
        }
    }

    /// High word of a 32x32 product from four 16x16 MUL partial products
    /// (Hacker's Delight, section 8-2). With a = a1*2^16 + a0 and
    /// b = b1*2^16 + b0, where a1 and b1 are signed for signed operands:
    /// t = a1*b0 + (a0*b0 >>u 16), w1 = (t & 0xffff) + a0*b1, and
    /// high = a1*b1 + (t >> 16) + (w1 >> 16). Neither t nor w1 overflows,
    /// so each shift is arithmetic exactly when its operand is signed.
    /// None, emitting nothing, unless the four MUL words are legal.
    fn partial_products(&mut self, op: Op) -> Option<usize> {
        let mul = |d, a, b| r(0, 1, d, a, b);
        let products = [
            mul(LO, A, B),
            mul(HI, SA, B),
            mul(TMP, A, SB),
            mul(TMP, SA, SB),
        ];
        if !products.iter().all(|&w| (self.legal)(w)) {
            return None;
        }
        let signed_a = matches!(op, Op::Mulh | Op::Mulhsu);
        let signed_b = op == Op::Mulh;
        let high = |signed: bool| if signed { 0x400 | 16 } else { 16 };
        self.imm(5, SA, A, high(signed_a));
        self.imm(5, SB, B, high(signed_b));
        // Low halves through AND with 0xffff in N; AND and SRL are basis
        // words, unlike a SLLI/SRLI pair.
        self.imm(0, N, 0, -1);
        self.imm(5, N, N, 16);
        self.op(7, A, A, N);
        self.op(7, B, B, N);
        self.words.push(products[0]);
        self.imm(5, LO, LO, 16);
        self.words.push(products[1]);
        self.add(HI, HI, LO);
        self.op(7, LO, HI, N);
        self.imm(5, HI, HI, high(signed_a));
        self.words.push(products[2]);
        self.add(LO, LO, TMP);
        self.imm(5, LO, LO, high(signed_b));
        self.words.push(products[3]);
        self.add(HI, HI, TMP);
        self.add(HI, HI, LO);
        Some(HI)
    }

    fn multiply(&mut self, op: Op) -> usize {
        if op != Op::Mul
            && let Some(result) = self.partial_products(op)
        {
            return result;
        }
        let wide = op != Op::Mul;
        self.shape = if wide {
            Loop::WideMultiply
        } else {
            Loop::Multiply
        };
        // The loop runs once per bit of B up to its highest set bit, so
        // put the unsigned smaller operand there when BGEU is legal. Only
        // MULHSU is not symmetric in its operands.
        let order = (B as u32) << 20 | (A as u32) << 15 | 7 << 12 | 0x63;
        if op != Op::Mulhsu && (self.legal)(order) {
            let keep = self.raw_branch(7, A, B);
            self.mov(TMP, A);
            self.mov(A, B);
            self.mov(B, TMP);
            self.patch(keep, self.here());
        }
        let signed_a = matches!(op, Op::Mulh | Op::Mulhsu);
        let signed_b = op == Op::Mulh;
        if signed_a {
            self.mov(SA, A);
            self.mov(SB, B);
        }
        self.mov(LO, 0);
        if wide {
            self.mov(HI, 0);
            self.mov(AH, 0);
        }
        // Add the shifted 64-bit multiplicand for each set multiplier bit.
        let empty = self.branch(0, B, 0);
        let loop_start = self.here();
        self.imm(7, TMP, B, 1);
        let skip = self.branch(0, TMP, 0);
        if wide {
            self.op(0, X, LO, A);
            self.op(3, TMP, X, LO);
            self.op(0, HI, HI, AH);
            self.op(0, HI, HI, TMP);
            self.mov(LO, X);
        } else {
            self.op(0, LO, LO, A);
        }
        self.patch(skip, self.here());
        if wide {
            self.imm(5, TMP, A, 31);
            self.imm(1, AH, AH, 1);
            self.op(6, AH, AH, TMP);
        }
        self.imm(1, A, A, 1);
        self.imm(5, B, B, 1);
        let back = self.branch(1, B, 0);
        self.patch(back, loop_start);
        self.patch(empty, self.here());
        // Reinterpreting a negative operand subtracts its partner from
        // the unsigned high word since (a - 2^32)*b = a*b - 2^32*b.
        if signed_a {
            let skip = self.branch(5, SA, 0);
            self.sub(HI, HI, SB);
            self.patch(skip, self.here());
        }
        if signed_b {
            let skip = self.branch(5, SB, 0);
            self.sub(HI, HI, SA);
            self.patch(skip, self.here());
        }
        if wide { HI } else { LO }
    }

    fn divide(&mut self, op: Op) -> usize {
        let signed = matches!(op, Op::Div | Op::Rem);
        let result = if matches!(op, Op::Div | Op::Divu) {
            LO
        } else {
            HI
        };
        self.shape = Loop::Divide;
        self.imm(0, LO, 0, -1);
        self.mov(HI, A);
        let zero_divisor = self.branch(0, B, 0);
        if signed {
            self.imm(5, SA, A, 0x41f);
            self.imm(5, SB, B, 0x41f);
            self.op(4, A, A, SA);
            self.op(4, B, B, SB);
            self.sub(A, A, SA);
            self.sub(B, B, SB);
        }
        self.mov(LO, 0);
        self.mov(HI, 0);
        self.imm(0, N, 0, 32);
        // Before each iteration HI is the remainder of the consumed
        // dividend prefix. AH retains the overflow bit of its next shift.
        let loop_start = self.here();
        self.imm(5, AH, HI, 31);
        self.imm(1, HI, HI, 1);
        self.imm(5, TMP, A, 31);
        self.op(6, HI, HI, TMP);
        self.imm(1, A, A, 1);
        self.imm(1, LO, LO, 1);
        let overflow = self.branch(1, AH, 0);
        let less = self.branch(6, HI, B);
        self.patch(overflow, self.here());
        self.sub(HI, HI, B);
        self.imm(6, LO, LO, 1);
        self.patch(less, self.here());
        self.imm(0, N, N, -1);
        let back = self.branch(1, N, 0);
        self.patch(back, loop_start);
        if signed {
            let sign = if result == LO {
                self.op(4, SB, SA, SB);
                SB
            } else {
                SA
            };
            self.op(4, result, result, sign);
            self.sub(result, result, sign);
        }
        self.patch(zero_divisor, self.here());
        result
    }
}

/// Lower `word` at `pc` into a stub placed at `base`. `dead` holds the
/// registers (bit n = xn) that are dead after `pc` on every path; those are
/// clobbered without a restore. Pass 0 to preserve every scratch register.
fn stub(
    word: u32,
    op: Op,
    pc: u32,
    base: u32,
    dead: u32,
    legal: &dyn Fn(u32) -> bool,
) -> Result<(Vec<u32>, Loop)> {
    let mut c = Code {
        words: vec![],
        shape: Loop::None,
        legal,
        reloads: 0,
        fault: None,
    };
    let dest = rd(word);
    if matches!(op, Op::Lui | Op::Auipc) {
        let origin = if op == Op::Auipc { pc } else { 0 };
        c.constant(dest, origin.wrapping_add(word & 0xfffff000));
        c.words.push(jump(base + 4 * c.here() as u32, pc + 4)?);
        return Ok((c.words, Loop::None));
    }
    let f = (word >> 12) & 7;
    let branch = word & 0x7f == 0x63;
    let immediate = isa::register_form(op).is_some();
    let out_reg = (!branch).then_some(dest);
    let input_a = rs1(word);
    let input_b = if immediate { 0 } else { rs2(word) };
    // Most simple expressions can write straight to the guest destination.
    // Move into the canonical scratch registers only when an operand would
    // conflict with the compiler's internal work registers or adjusted SP.
    let safe = |reg| reg != SP && reg != X && !EXTRA_SCRATCH.contains(&reg);
    let native = !isa::m_op(op) && safe(input_a) && safe(input_b) && out_reg.is_none_or(safe);
    let (a, b, d) = if native {
        (input_a, input_b, dest)
    } else {
        c.source(A, input_a);
        if !immediate {
            c.source(B, input_b);
        }
        (A, B, LO)
    };
    let mut taken = None;
    let result = if immediate {
        c.imm(f, d, a, imm_i(word) as i32);
        d
    } else if branch {
        taken = Some(c.branch(f, a, b));
        0
    } else if matches!(op, Op::Mul | Op::Mulh | Op::Mulhsu | Op::Mulhu) {
        c.multiply(op)
    } else if isa::m_op(op) {
        c.divide(op)
    } else {
        c.binary(f, word >> 25, d, a, b);
        d
    };
    if let Some(dest) = out_reg {
        if dest == SP {
            c.words.push(store(result, FRAME - 4));
        } else {
            c.mov(dest, result);
        }
    }
    // Rename each live scratch register the body writes to a dead register
    // the body does not name, so it needs no spill. Guest operands, the
    // destination, x0 and SP keep their numbers: the body reads them as guest
    // state. A rename is kept only if every renamed word stays legal.
    let guest = 1 | 1 << SP | 1 << input_a | 1 << input_b | out_reg.map_or(0, |d| 1 << d);
    let written = |words: &[u32]| {
        words
            .iter()
            .filter(|w| matches!(*w & 0x7f, 0x03 | 0x13 | 0x33))
            .fold(0_u32, |mask, &w| mask | 1 << rd(w))
    };
    let mut named = c.words.iter().fold(0, |m, &w| m | registers(w));
    for reg in 1..32 {
        let bit = 1 << reg;
        if written(&c.words) & bit == 0 || (dead | guest) & bit != 0 {
            continue;
        }
        let free = (1..32).filter(|&f| (dead & !guest & !named) & (1 << f) != 0);
        for f in free {
            let renamed: Vec<u32> = c.words.iter().map(|&w| rename(w, reg, f)).collect();
            if renamed.iter().all(|&w| legal(w)) {
                c.words = renamed;
                named = named & !bit | 1 << f;
                break;
            }
        }
    }
    // Infer spills from the generated instructions. The prologue saves
    // entry operands and clobbered scratch, and writes to the guest
    // destination remain visible. Each scratch register has a fixed slot.
    // Registers dead after `pc` need no save or restore. Both exits of a
    // branch stub are successors of `pc`, so one mask covers both. An operand
    // reloaded from its slot is still stored, since reloads read entry values.
    let clobbered = written(&c.words);
    let preserve = out_reg.map_or(clobbered, |d| clobbered & !(1 << d)) & !dead;
    let mut head = vec![];
    let mut restore = vec![];
    for (slot, reg) in SCRATCH.into_iter().chain(EXTRA_SCRATCH).enumerate() {
        let bit = 1 << reg;
        if (preserve | c.reloads) & bit != 0 {
            head.push(store(reg, 4 * slot as i32));
        }
        if preserve & bit != 0 {
            restore.push(i(3, 2, reg, SP, 4 * slot as i32));
        }
    }
    if !head.is_empty() || out_reg == Some(SP) || input_a == SP || input_b == SP {
        head.insert(0, i(0x13, 0, SP, SP, -FRAME));
        restore.push(if out_reg == Some(SP) {
            i(3, 2, SP, SP, FRAME - 4)
        } else {
            i(0x13, 0, SP, SP, FRAME)
        });
    }
    // Without a frame, a taken edge that leaves through a local JAL jumps
    // straight to the guest target instead of through an exit block.
    if let Some(at) = taken
        && restore.is_empty()
        && c.words[at] == 0x6f
    {
        c.words[at] = jump(base + 4 * at as u32, pc.wrapping_add(imm_b(word)))?;
        taken = None;
    }
    c.words.extend_from_slice(&restore);
    c.words
        .push(jump(base + 4 * (head.len() + c.here()) as u32, pc + 4)?);
    if let Some(branch) = taken {
        c.patch(branch, c.here());
        c.words.extend_from_slice(&restore);
        c.words.push(jump(
            base + 4 * (head.len() + c.here()) as u32,
            pc.wrapping_add(imm_b(word)),
        )?);
    }
    if let Some(fault) = c.fault {
        return Err(fault);
    }
    head.extend(c.words);
    Ok((head, c.shape))
}

/// Cost of a stub from the same emitter and the same dead mask as `emit`,
/// so the word count is exact. The recipe is chosen from legality alone,
/// so it does not depend on the stub address. Executed instructions are
/// exact for straight-line stubs up to the untaken exit (both exits are
/// charged) and estimated per family for loops (see `Loop`).
pub fn expansion(word: u32, op: Op, dead: u32, bdd: &Bdd, legal: Id) -> Option<Cost> {
    stub(word, op, crate::program::ENTRY, EXTRA, dead, &|w| {
        bdd.test(legal, w)
    })
    .ok()
    .filter(|(s, _)| s.iter().all(|&w| bdd.test(legal, w)))
    .map(|(s, shape)| Cost {
        words: s.len(),
        instructions: shape.instructions(s.len()),
    })
}

pub fn has_fallback(word: u32, op: Op) -> bool {
    // Match instruction families by encoding. The adapter lifts arithmetic
    // and conditional control to the shared value rules above.
    matches!(word & 0x7f, 0x33 | 0x63)
        || isa::register_form(op).is_some()
        || matches!(op, Op::Lui | Op::Auipc)
}

/// A single register move or clear can implement several degenerate
/// cases. This also avoids spilling for arithmetic whose result is x0.
fn trivial(word: u32, op: Op) -> Option<u32> {
    let (dest, a, b) = (rd(word), rs1(word), rs2(word));
    if dest == 0 && (op == Op::Auipc || crate::machine::arithmetic(op, word, 0, 0).is_some()) {
        return Some(NOP);
    }
    let (source, value) = match op {
        Op::Mul | Op::Mulh | Op::Mulhsu | Op::Mulhu if a == 0 || b == 0 => (0, 0),
        Op::Div | Op::Divu if b == 0 => (0, -1),
        Op::Rem | Op::Remu if a == 0 || a == b => (0, 0),
        Op::Rem | Op::Remu if b == 0 => (a, 0),
        _ => return None,
    };
    Some(i(0x13, 0, dest, source, value))
}

/// Single words equal to `word` in every state, in preference order:
/// operand swaps of symmetric operations, register and immediate
/// identities (x0 operands, equal operands, zero shifts, `slli rd, a, 1`
/// as `add rd, a, a`), and branch identities (BNE and BEQ against x0 as
/// unsigned comparisons with x0 and back, branches that are never or
/// always taken as NOP or JAL).
fn identities(word: u32, op: Op) -> Vec<u32> {
    use Op::*;
    let (d, a, b) = (rd(word), rs1(word), rs2(word));
    let imm = imm_i(word) as i32;
    let mv = |src: usize| i(0x13, 0, d, src, 0);
    let li = |v: i32| i(0x13, 0, d, 0, v);
    let swapped = (word & !0x01ff8000) | (a as u32) << 20 | (b as u32) << 15;
    // Same branch offset with another condition and operands.
    let branch = |f: u32, x: usize, y: usize| {
        word & !0x01fff000 | f << 12 | (x as u32) << 15 | (y as u32) << 20
    };
    // JAL x0 with the branch's offset; the anchor only fixes the difference.
    let always = jump(0x4000_0000, 0x4000_0000_u32.wrapping_add(imm_b(word))).ok();
    let mut out = vec![];
    if matches!(op, Add | And | Or | Xor | Mul | Mulh | Mulhu | Beq | Bne) {
        out.push(swapped);
    }
    match op {
        Add | Or | Xor if b == 0 => out.push(mv(a)),
        Add | Or | Xor if a == 0 => out.push(mv(b)),
        Sub | Sll | Srl | Sra if b == 0 => out.push(mv(a)),
        And if a == 0 || b == 0 => out.push(li(0)),
        And | Or if a == b => out.push(mv(a)),
        Xor | Sub | Slt | Sltu if a == b => out.push(li(0)),
        Slli | Srli | Srai if imm & 31 == 0 => out.push(mv(a)),
        Slli if imm == 1 => out.push(r(0, 0, d, a, a)),
        Ori | Xori if imm == 0 => out.push(mv(a)),
        Andi if imm == -1 => out.push(mv(a)),
        Ori | Xori if a == 0 => out.push(li(imm)),
        Andi if a == 0 || imm == 0 => out.push(li(0)),
        Lui if word >> 12 == 0 => out.push(li(0)),
        Beq | Bge | Bgeu if a == b => out.extend(always),
        Bne | Blt | Bltu if a == b => out.push(NOP),
        Bne if b == 0 => out.push(branch(6, 0, a)),
        Bne if a == 0 => out.push(branch(6, 0, b)),
        Beq if b == 0 => out.push(branch(7, 0, a)),
        Beq if a == 0 => out.push(branch(7, 0, b)),
        Bltu if b == 0 => out.push(NOP),
        Bgeu if b == 0 => out.extend(always),
        Bltu if a == 0 => out.push(branch(1, b, 0)),
        Bgeu if a == 0 => out.push(branch(0, b, 0)),
        _ => {}
    }
    out
}

pub fn in_place(word: u32, op: Op, bdd: &Bdd, legal: Id) -> Option<u32> {
    trivial(word, op)
        .into_iter()
        .chain(identities(word, op))
        .find(|&w| bdd.test(legal, w))
}

pub type Replacements = BTreeMap<u32, u32>;

/// Record the actual STOKE witnesses. Replay rechecks those witnesses
/// instead of depending on solver timing or the search's random walk.
pub fn emit(
    program: &Program,
    bdd: &Bdd,
    legal: Id,
    out: &Path,
    replay: Option<&Replacements>,
    adapter: tailor_core::stoke_isa::Adapter,
    end: Instant,
) -> Result<Replacements> {
    let plan = plan(&program.code, bdd, legal, replay, adapter, end)?;
    program.save(&plan.patches, &plan.stubs, out)?;
    Program::load(out)?.validate(bdd, legal)?;
    Ok(plan.direct)
}

/// Text patches, the stub area at `EXTRA`, and the STOKE witnesses used.
pub(crate) struct Plan {
    pub patches: Vec<(u32, u32)>,
    pub stubs: Vec<u32>,
    pub direct: Replacements,
}

pub(crate) fn plan(
    code: &BTreeMap<u32, u32>,
    bdd: &Bdd,
    legal: Id,
    replay: Option<&Replacements>,
    adapter: tailor_core::stoke_isa::Adapter,
    end: Instant,
) -> Result<Plan> {
    let mut patches = vec![];
    let mut stubs = vec![];
    let mut direct = Replacements::new();
    let mut unsuccessful = std::collections::BTreeSet::new();
    let dead = crate::liveness::dead_after(code)?;
    for (&pc, &word) in code {
        if bdd.test(legal, word) {
            continue;
        }
        let op = isa::decode(word)
            .with_context(|| format!("unknown instruction {word:08x} at {pc:#x}"))?;
        let simple = in_place(word, op, bdd, legal);
        let stoke = if simple.is_some() {
            None
        } else if let Some(&value) = direct.get(&word) {
            Some(value)
        } else if let Some(replay) = replay {
            if let Some(&value) = replay.get(&word) {
                ensure!(
                    bdd.test(legal, value)
                        && (crate::stoke_rv::equivalent(word, value, end)
                            || crate::stoke_rv::equivalent_generic(word, value, end)),
                    "invalid recorded RV replacement {word:08x} -> {value:08x}"
                );
                Some(value)
            } else {
                None
            }
        } else if unsuccessful.len() < 32 && unsuccessful.insert(word) {
            match adapter {
                tailor_core::stoke_isa::Adapter::Native => {
                    crate::stoke_rv::solve(word, &|w| bdd.test(legal, w), end)
                }
                tailor_core::stoke_isa::Adapter::Generic => {
                    crate::stoke_rv::solve_generic(word, &|w| bdd.test(legal, w), end)
                }
            }
        } else {
            None
        };
        if let Some(value) = stoke {
            direct.insert(word, value);
        }
        let replacement = if let Some(word) = simple.or(stoke) {
            word
        } else {
            ensure!(
                has_fallback(word, op) && pc < EXTRA,
                "no RV lowering for {op:?} ({word:08x}) at {pc:#x}"
            );
            let base = EXTRA + 4 * stubs.len() as u32;
            let (code, _) = stub(word, op, pc, base, dead[&pc], &|w| bdd.test(legal, w))
                .with_context(|| format!("cannot lower {op:?} ({word:08x}) at {pc:#x}"))?;
            ensure!(
                code.iter().all(|&w| bdd.test(legal, w)),
                "RV software basis is absent for {op:?} ({word:08x}) at {pc:#x}"
            );
            stubs.extend(code);
            jump(pc, base)?
        };
        patches.push((pc, replacement));
    }
    ensure!(
        replay.is_none_or(|recorded| recorded == &direct),
        "unused recorded RV replacement"
    );
    Ok(Plan {
        patches,
        stubs,
        direct,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        machine,
        program::{ENTRY, RAM, UART},
    };
    use std::time::Duration;

    #[test]
    fn all_m_stubs_preserve_registers_and_arithmetic_corner_cases() -> Result<()> {
        let cases = [0, 1, 3, 0x12345678, 0x80000000, 0x80000001, u32::MAX];
        let mut ram = vec![0; RAM];
        let end = Instant::now() + Duration::from_secs(25);
        for f in 0..8 {
            for (dest, a, b) in [
                (8, 9, 13),
                (A, B, A),
                (B, B, LO),
                (SP, SP, SA),
                (SA, SP, SP),
            ] {
                let word = r(f, 1, dest, a, b);
                let op = isa::decode(word).unwrap();
                let (code, _) = stub(word, op, ENTRY, EXTRA, 0, &|w| isa::in_basis(w))?;
                assert!(code.iter().all(|&w| isa::in_basis(w)));
                let mut image =
                    BTreeMap::from([(ENTRY, jump(ENTRY, EXTRA)?), (ENTRY + 4, 0x0041a223)]);
                for (offset, &word) in code.iter().enumerate() {
                    image.insert(EXTRA + offset as u32 * 4, word);
                }
                for x in cases {
                    for y in cases {
                        let mut regs = std::array::from_fn(|r| (r as u32) * 273);
                        regs[a] = x;
                        regs[b] = y;
                        regs[3] = UART;
                        regs[SP] = 0x1ff000;
                        ram[0x1fefc0..0x1ff000].fill(0);
                        let expected = machine::multiply_divide(op, regs[a], regs[b]);
                        let result = machine::run_image(&image, ram.clone(), regs, 8000, end)?;
                        regs[dest] = expected;
                        assert_eq!(result.regs, regs, "{op:?} {x:08x} {y:08x}");
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn small_basis_reconstructs_alu_branches_and_pc_relative_constants() -> Result<()> {
        let words = [
            r(0, 0x20, 14, 5, 6),
            r(4, 0, 5, 5, 6),
            r(6, 0, 6, 5, 6),
            r(1, 0, 13, 5, 6),
            r(5, 0x20, 13, 5, 6),
            r(2, 0, 13, 5, 6),
            r(3, 0, 13, 5, 6),
            i(0x13, 4, 13, 5, 274),
            i(0x13, 5, 13, 5, 0x41f),
            0x81234597,
            0xf00ff637,
            0x00629463,
            0x0062c463,
            0x0062d463,
            0x0062e463,
            0x0062f463,
        ];
        let end = Instant::now() + Duration::from_secs(15);
        let values = [0, 1, 31, 32, 0x7fffffff, 0x80000000, 0xfffffffe, u32::MAX];
        for word in words {
            let op = isa::decode(word).unwrap();
            // Distinct exit values detect an incorrect conditional edge.
            let fall = 0x0041a223; // sw x4,4(x3)
            let taken = 0x0121a223; // sw x18,4(x3)
            let original = BTreeMap::from([(ENTRY, word), (ENTRY + 4, fall), (ENTRY + 8, taken)]);
            let (code, _) = stub(word, op, ENTRY, EXTRA, 0, &isa::in_basis)?;
            assert!(code.iter().all(|&w| isa::in_basis(w)));
            let mut rewritten = original.clone();
            rewritten.insert(ENTRY, jump(ENTRY, EXTRA)?);
            rewritten.extend(
                code.into_iter()
                    .enumerate()
                    .map(|(i, w)| (EXTRA + 4 * i as u32, w)),
            );
            for a in values {
                for b in values {
                    let mut regs = std::array::from_fn(|i| i as u32 * 51);
                    regs[SP] = 0x1ff000;
                    regs[3] = UART;
                    regs[5] = a;
                    regs[6] = b;
                    let old = machine::run_image(&original, vec![0; RAM], regs, 1000, end)?;
                    let new = machine::run_image(&rewritten, vec![0; RAM], regs, 1000, end)?;
                    assert_eq!(old.regs, new.regs, "{op:?} {a:08x} {b:08x}");
                    assert!(old.same(&new), "{op:?} {a:08x} {b:08x}");
                }
            }
        }
        Ok(())
    }

    /// A DIVU stub after which most scratch registers are overwritten. Only
    /// LO (x28) survives, so it must still be saved and restored.
    #[test]
    fn dead_scratch_is_not_spilled_and_live_scratch_is() -> Result<()> {
        let word = r(5, 1, 8, 9, 13); // divu x8,x9,x13
        let op = isa::decode(word).unwrap();
        let mut original = BTreeMap::from([(ENTRY, word)]);
        let overwritten = [A, B, AH, SA, SB, X, P, Q, R, T, HI, TMP, N];
        for (k, &reg) in overwritten.iter().enumerate() {
            original.insert(ENTRY + 4 * (k as u32 + 1), i(0x13, 0, reg, 0, 0));
        }
        let tail = ENTRY + 4 * (overwritten.len() as u32 + 1);
        original.insert(tail, r(0, 0, LO, LO, 8)); // add x28,x28,x8
        original.insert(tail + 4, 0x01c1a223); // sw x28,4(x3): exit status
        let dead = crate::liveness::dead_after(&original)?[&ENTRY];
        let (lean, _) = stub(word, op, ENTRY, EXTRA, dead, &isa::in_basis)?;
        let (full, _) = stub(word, op, ENTRY, EXTRA, 0, &isa::in_basis)?;
        assert!(lean.len() < full.len(), "{} vs {}", lean.len(), full.len());
        // LO (slot 3) is live: it is spilled or renamed to a free dead
        // register (P, Q, R and T are dead and unused by DIVU). A (slot 0)
        // is clobbered but dead.
        let writes_lo = lean
            .iter()
            .any(|&w| matches!(w & 0x7f, 0x13 | 0x33) && rd(w) == LO);
        assert!(!writes_lo || lean.contains(&store(LO, 12)) && lean.contains(&i(3, 2, LO, SP, 12)));
        assert!(!lean.contains(&store(A, 0)) && full.contains(&store(A, 0)));

        let mut rewritten = original.clone();
        rewritten.insert(ENTRY, jump(ENTRY, EXTRA)?);
        rewritten.extend((0..).map(|k| EXTRA + 4 * k).zip(lean));
        let end = Instant::now() + Duration::from_secs(15);
        for (x, y) in [(7, 2), (0x80000000, 3), (5, 0), (u32::MAX, u32::MAX)] {
            let mut regs = std::array::from_fn(|n| n as u32 * 97);
            (regs[9], regs[13], regs[3], regs[SP]) = (x, y, UART, 0x1ff000);
            let old = machine::run_image(&original, vec![0; RAM], regs, 8000, end)?;
            let new = machine::run_image(&rewritten, vec![0; RAM], regs, 8000, end)?;
            // Every dead register is overwritten before the exit, so the
            // final states agree in full.
            assert!(old.same(&new) && old.regs == new.regs, "{x:08x} {y:08x}");
        }
        Ok(())
    }

    /// RAM up to the end of the data the runs compare and one stack page
    /// above it, so the spill frame is writable and not compared.
    const SMALL_RAM: usize = crate::program::HEAP_END as usize + 0x1000;
    const STACK: u32 = SMALL_RAM as u32;
    const FALL: u32 = 0x0041a223; // sw x4,4(x3): exit status x4
    const TAKEN: u32 = 0x0121a223; // sw x18,4(x3): exit status x18

    /// Operand pairs: every pair of edge values around the 16-bit halves
    /// and the sign bit, then every pair of pseudo-random words.
    fn pairs() -> Vec<(u32, u32)> {
        let edge = [
            0,
            1,
            3,
            0x8000,
            0xffff,
            0x10000,
            0x7fffffff,
            0x80000000,
            0x80000001,
            u32::MAX,
        ];
        let mut x = 0x9e37_79b9_u32;
        let random: Vec<u32> = (0..4)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 17;
                x ^= x << 5;
                x
            })
            .collect();
        let all = |v: &[u32]| {
            v.iter()
                .flat_map(|&x| v.iter().map(move |&y| (x, y)))
                .collect::<Vec<_>>()
        };
        [all(&edge), all(&random)].concat()
    }

    /// Run `word` at ENTRY (branches jump 8 bytes ahead) and the image with
    /// `replacement` at ENTRY plus `stub` at EXTRA, for every pair of input
    /// values in rs1 and rs2. Registers in `dead` are not compared.
    fn agrees(word: u32, replacement: u32, stub: &[u32], dead: u32) -> Result<()> {
        let original = BTreeMap::from([(ENTRY, word), (ENTRY + 4, FALL), (ENTRY + 8, TAKEN)]);
        let mut rewritten = original.clone();
        rewritten.insert(ENTRY, replacement);
        rewritten.extend((0..).map(|k| EXTRA + 4 * k).zip(stub.iter().copied()));
        let end = Instant::now() + Duration::from_secs(60);
        let (a, b) = (rs1(word), rs2(word));
        for (x, y) in pairs() {
            let mut regs = std::array::from_fn(|n| (n as u32).wrapping_mul(0x01010101) ^ 0x5a);
            regs[0] = 0;
            regs[a] = x;
            regs[b] = y;
            regs[0] = 0;
            // An SP operand keeps the stack address; x3 addresses the exit.
            regs[SP] = STACK;
            regs[3] = UART;
            let old = machine::run_image(&original, vec![0; SMALL_RAM], regs, 20000, end)?;
            let new = machine::run_image(&rewritten, vec![0; SMALL_RAM], regs, 20000, end)?;
            let mask = |r: [u32; 32]| {
                let mut r = r;
                (0..32)
                    .filter(|n| dead & 1 << n != 0)
                    .for_each(|n| r[n] = 0);
                r
            };
            let text = format!("{word:08x} -> {replacement:08x} {x:08x} {y:08x}");
            ensure!(
                mask(old.regs) == mask(new.regs) && old.same(&new),
                "{text}: {:08x?} vs {:08x?}",
                old.regs,
                new.regs
            );
        }
        Ok(())
    }

    /// Guest words covering every lowered family, with operand registers
    /// that collide with the stub scratch registers and with SP.
    fn guest_words() -> Vec<u32> {
        let mut words = vec![0x81234597, 0xf00ff637, 0x00050737, 0x41c657b7, 0x00001537];
        for (d, a, b) in [(10, 11, 12), (A, B, A), (15, 14, 16), (8, SP, 9)] {
            for f in 0..8 {
                for high in [0, 1] {
                    words.push(r(f, high, d, a, b));
                }
                if f == 0 || f == 5 {
                    words.push(r(f, 0x20, d, a, b));
                }
                if ![2, 3].contains(&f) && a != SP && b != SP {
                    // Offset 8: taken skips the fall-through exit.
                    words.push((b as u32) << 20 | (a as u32) << 15 | f << 12 | 0x400 | 0x63);
                }
            }
            for (f, imm) in [(2, -5), (3, 7), (4, 0x2aa), (6, -256), (7, 0x7f0), (1, 13)] {
                words.push(i(0x13, f, d, a, imm));
            }
            words.push(i(0x13, 5, d, a, 17));
            words.push(i(0x13, 5, d, a, 0x400 | 9));
        }
        words
    }

    /// Every recipe agrees with the interpreter on edge and random values
    /// under legal sets that select it, with and without dead registers to
    /// rename into, and emits only legal words.
    #[test]
    fn every_recipe_agrees_with_the_interpreter() -> Result<()> {
        fn cube(op: Op) -> impl Fn(u32) -> bool + Copy {
            let (m, v) = isa::encoding(op);
            move |w: u32| w & m == v
        }
        let xori_not = |w: u32| cube(Op::Xori)(w) && w >> 20 == 0xfff;
        type Legal = Box<dyn Fn(u32) -> bool>;
        let scenarios: Vec<(&str, Legal)> = vec![
            ("basis", Box::new(isa::in_basis)),
            (
                "mul",
                Box::new(move |w| isa::in_basis(w) || cube(Op::Mul)(w)),
            ),
            (
                "bgeu",
                Box::new(move |w| isa::in_basis(w) || cube(Op::Bgeu)(w)),
            ),
            (
                "bne-jump",
                Box::new(move |w| (isa::in_basis(w) && !cube(Op::Beq)(w)) || cube(Op::Bne)(w)),
            ),
            (
                "sub-not",
                Box::new(move |w| (isa::in_basis(w) && !xori_not(w)) || cube(Op::Sub)(w)),
            ),
            (
                "slli",
                Box::new(move |w| isa::in_basis(w) || cube(Op::Slli)(w)),
            ),
            (
                "bge",
                Box::new(move |w| isa::in_basis(w) || cube(Op::Bge)(w) || cube(Op::Bltu)(w)),
            ),
        ];
        // Dead registers that are free for renaming at every test site. The
        // exits read x3, x4 and x18, so those stay live.
        let dead = (19..28).fold(0, |m, n| m | 1 << n);
        let mut lowered = 0;
        for (name, legal) in &scenarios {
            for word in guest_words() {
                let op = isa::decode(word).unwrap();
                if legal(word) || !has_fallback(word, op) {
                    continue;
                }
                // Renaming is checked where most recipes differ: the basis.
                let free = dead & !(1 << rd(word) | 1 << rs1(word) | 1 << rs2(word));
                let masks = if *name == "basis" {
                    vec![0, free]
                } else {
                    vec![free]
                };
                for dead in masks {
                    let (code, _) = stub(word, op, ENTRY, EXTRA, dead, legal.as_ref())?;
                    assert!(code.iter().all(|&w| legal(w)), "{name} {word:08x}");
                    agrees(word, jump(ENTRY, EXTRA)?, &code, dead)
                        .with_context(|| format!("{name} {op:?} dead {dead:08x} {code:08x?}"))?;
                    lowered += 1;
                }
            }
        }
        assert!(lowered > 300, "only {lowered} stubs checked");
        Ok(())
    }

    /// The cheaper recipes are actually chosen when their words are legal.
    #[test]
    fn cheaper_recipes_are_chosen_when_legal() -> Result<()> {
        let basis_and = |extra: u32, mask: u32| move |w: u32| isa::in_basis(w) || w & mask == extra;
        let size = |word: u32, legal: &dyn Fn(u32) -> bool, dead: u32| {
            let op = isa::decode(word).unwrap();
            stub(word, op, ENTRY, EXTRA, dead, legal).unwrap().0.len()
        };
        let mulhu = r(3, 1, 10, 11, 12);
        let mul = basis_and(0x0200_0033, 0xfe00_707f);
        let cost = |legal: &dyn Fn(u32) -> bool| {
            let (code, shape) = stub(mulhu, Op::Mulhu, ENTRY, EXTRA, 0, legal).unwrap();
            shape.instructions(code.len())
        };
        assert!(cost(&mul) * 4 < cost(&isa::in_basis));
        // lui a5, 0x50 is ADDI and SLLI when SLLI is legal.
        let slli = basis_and(0x1013, 0xfc00_707f);
        assert_eq!(size(0x000507b7, &slli, 0), 3);
        // BNE with only BEQ: BEQ over a JAL, which leaves straight to the
        // target, and the return. No exit block is needed.
        assert_eq!(size(0x00941463, &isa::in_basis, 0), 3);
        // With enough dead, unnamed registers, every live scratch register
        // the DIVU loop writes is renamed and the frame disappears.
        let dead = (18..28).fold(1 << 1 | 1 << 4, |m, n| m | 1 << n);
        let divu = r(5, 1, 8, 9, 13);
        let (code, _) = stub(divu, Op::Divu, ENTRY, EXTRA, dead, &isa::in_basis)?;
        assert!(
            !code.iter().any(|&w| w & 0x7f == 0x23),
            "spill in {code:08x?}"
        );
        Ok(())
    }

    /// Each single-word identity equals the original instruction.
    #[test]
    fn identities_agree_with_the_interpreter() -> Result<()> {
        let mut words = vec![0x00000537, 0x0012_1513 /* slli x10,x4,1 */];
        for (a, b) in [(11, 0), (0, 11), (11, 11), (11, 12)] {
            for f in 0..8 {
                words.push(r(f, 0, 10, a, b));
                if [0, 5].contains(&f) {
                    words.push(r(f, 0x20, 10, a, b));
                }
                if ![2, 3].contains(&f) {
                    words.push((b as u32) << 20 | (a as u32) << 15 | f << 12 | 0x400 | 0x63);
                }
            }
            for (f, imm) in [
                (1, 0),
                (5, 0),
                (5, 0x400),
                (4, 0),
                (6, 0),
                (6, 9),
                (4, 9),
                (7, -1),
                (7, 0),
            ] {
                words.push(i(0x13, f, 10, a, imm));
            }
        }
        let mut checked = 0;
        for word in words {
            let op = isa::decode(word).unwrap();
            for alternative in identities(word, op) {
                agrees(word, alternative, &[], 0).with_context(|| format!("{op:?}"))?;
                checked += 1;
            }
        }
        assert!(checked > 40, "only {checked} identities checked");
        Ok(())
    }

    #[test]
    fn rd_zero_does_not_turn_control_flow_into_a_nop() {
        assert_eq!(trivial(jump(ENTRY, ENTRY + 16).unwrap(), Op::Jal), None);
    }
}
