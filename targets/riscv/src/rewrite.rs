//! Address-stable lowering of RV32 arithmetic and direct conditions.
//! Stubs save scratch state and retain the original control destinations.
//! A scratch register that is dead after the original instruction (see
//! `crate::liveness`) is neither saved nor restored.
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
pub const REWRITER_VERSION: u32 = 1;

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

struct Code<'a> {
    words: Vec<u32>,
    legal: &'a dyn Fn(u32) -> bool,
    // Inputs that must be read from their entry values after an earlier
    // operand copy could have overwritten them.
    reloads: u32,
    // First local branch that could not be encoded. Reported by `stub`.
    fault: Option<anyhow::Error>,
}

impl Additive for Code<'_> {
    type Reg = usize;
    fn complement(&mut self, d: usize, src: usize) {
        self.words.push(i(0x13, 4, d, src, -1));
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
    fn constant(&mut self, d: usize, value: u32) {
        let lo = isa::sign(value & 4095, 12) as i32;
        if value == lo as u32 {
            self.words.push(i(0x13, 0, d, 0, lo));
            return;
        }
        let lui = value.wrapping_sub(lo as u32) | (d as u32) << 7 | 0x37;
        if (self.legal)(lui) {
            self.words.push(lui);
            if lo != 0 {
                self.words.push(i(0x13, 0, d, d, lo));
            }
            return;
        }
        // Positive 11-bit digits fit ADDI, even when the sign bit of the
        // resulting word is set. Only the destination is live here.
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
    fn branch(&mut self, f: u32, a: usize, b: usize) -> usize {
        let base = (b as u32) << 20 | (a as u32) << 15 | f << 12 | 0x63;
        if (self.legal)(base) || f == 0 {
            return self.raw_branch(f, a, b);
        }
        if f == 1 {
            let skip = self.raw_branch(0, a, b);
            let target = self.local_jump();
            self.patch(skip, self.here());
            return target;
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

    fn multiply(&mut self, op: Op) -> usize {
        let wide = op != Op::Mul;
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
) -> Result<Vec<u32>> {
    let mut c = Code {
        words: vec![],
        legal,
        reloads: 0,
        fault: None,
    };
    let dest = rd(word);
    if matches!(op, Op::Lui | Op::Auipc) {
        let origin = if op == Op::Auipc { pc } else { 0 };
        c.constant(dest, origin.wrapping_add(word & 0xfffff000));
        c.words.push(jump(base + 4 * c.here() as u32, pc + 4)?);
        return Ok(c.words);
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
    // Infer spills from the generated instructions. The prologue saves
    // entry operands and clobbered scratch, and writes to the guest
    // destination remain visible. Each scratch register has a fixed slot.
    // Registers dead after `pc` need no save or restore. Both exits of a
    // branch stub are successors of `pc`, so one mask covers both. An operand
    // reloaded from its slot is still stored, since reloads read entry values.
    let clobbered = c
        .words
        .iter()
        .filter(|w| matches!(*w & 0x7f, 0x03 | 0x13 | 0x33))
        .fold(0_u32, |mask, &w| mask | 1 << rd(w));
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
    Ok(head)
}

/// Estimate static expansion using the same emitter and the same dead mask
/// as `emit`, so the word count is exact. Runtime for variable shifts and M
/// loops is still estimated from their instruction family.
pub fn expansion(word: u32, op: Op, dead: u32, bdd: &Bdd, legal: Id) -> Option<usize> {
    stub(word, op, crate::program::ENTRY, EXTRA, dead, &|w| {
        bdd.test(legal, w)
    })
    .ok()
    .filter(|s| s.iter().all(|&w| bdd.test(legal, w)))
    .map(|s| s.len())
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

pub fn in_place(word: u32, op: Op, bdd: &Bdd, legal: Id) -> Option<u32> {
    if let Some(alternative) = trivial(word, op).filter(|w| bdd.test(legal, *w)) {
        return Some(alternative);
    }
    if matches!(
        op,
        Op::Add | Op::And | Op::Or | Op::Xor | Op::Mul | Op::Mulh | Op::Mulhu
    ) {
        let swapped = (word & !0x01ff8000) | (rs1(word) as u32) << 20 | (rs2(word) as u32) << 15;
        return bdd.test(legal, swapped).then_some(swapped);
    }
    None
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
    let mut patches = vec![];
    let mut stubs = vec![];
    let mut direct = Replacements::new();
    let mut unsuccessful = std::collections::BTreeSet::new();
    let dead = crate::liveness::dead_after(&program.code)?;
    for (&pc, &word) in &program.code {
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
            let code = stub(word, op, pc, base, dead[&pc], &|w| bdd.test(legal, w))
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
    program.save(&patches, &stubs, out)?;
    Program::load(out)?.validate(bdd, legal)?;
    Ok(direct)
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
                let code = stub(word, op, ENTRY, EXTRA, 0, &|w| isa::in_basis(w))?;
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
            let code = stub(word, op, ENTRY, EXTRA, 0, &isa::in_basis)?;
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
        let lean = stub(word, op, ENTRY, EXTRA, dead, &isa::in_basis)?;
        let full = stub(word, op, ENTRY, EXTRA, 0, &isa::in_basis)?;
        assert!(lean.len() < full.len(), "{} vs {}", lean.len(), full.len());
        // LO is slot 3. A (slot 0) is clobbered but dead.
        assert!(lean.contains(&store(LO, 12)) && lean.contains(&i(3, 2, LO, SP, 12)));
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

    #[test]
    fn rd_zero_does_not_turn_control_flow_into_a_nop() {
        assert_eq!(trivial(jump(ENTRY, ENTRY + 16).unwrap(), Op::Jal), None);
    }
}
