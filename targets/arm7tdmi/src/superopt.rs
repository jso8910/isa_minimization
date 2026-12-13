//! Bounded superoptimization for flag-preserving ARM immediate operations.
//! Enumerate the first immediate and solve for the second. The GA reuses a
//! per-word list. Only the selected pairs are submitted to Z3.
use crate::{
    arm::imm,
    bdd::{Bdd, Id},
    lower::dp,
};
use anyhow::{Result, bail, ensure};
use std::{
    collections::{BTreeSet, HashMap},
    fmt::Write,
    fs,
    path::Path,
    process::Command,
    sync::OnceLock,
};

pub type Pair = [u32; 2];
const IMM: u32 = 1 << 25;
fn op(w: u32) -> u32 {
    (w >> 21) & 15
}
fn rd(w: u32) -> u32 {
    (w >> 12) & 15
}
fn rn(w: u32) -> u32 {
    (w >> 16) & 15
}

// Only the result register can be overwritten. That allows Rd == Rn and
// avoids loading a scratch register or preserving any extra machine state.
pub fn enumerate(w: u32) -> Vec<Pair> {
    let mut pairs = vec![];
    let (o, d, a) = (op(w), rd(w), rn(w));
    if w & 0x0e10_0000 != IMM || d == 15 || a == 15 || !matches!(o, 0 | 1 | 2 | 4 | 12..=15) {
        return pairs;
    }
    let k = imm(w);
    let unary = matches!(o, 13 | 15);
    let target = if o == 15 { !k } else { k };
    if o == 13 {
        // MOV followed by LSL can avoid the rotate field altogether.
        for n in 1..=target.trailing_zeros().min(31) {
            if target >> n <= 255 {
                pairs.push([dp(13, d, 0, IMM | target >> n), dp(13, d, 0, d | n << 7)]);
            }
        }
    }
    // Prefer low encodings when a value has multiple rotated representations.
    static CODES: OnceLock<HashMap<u32, u32>> = OnceLock::new();
    let enc = CODES.get_or_init(|| (0..4096).rev().map(|e| (imm(e), e)).collect());
    for e in 0..4096 {
        let x = imm(e);
        if x == 0 {
            continue;
        }
        let (first, second, y) = match o {
            1 => (1, 1, k ^ x),
            2 | 4 => (o, o, k.wrapping_sub(x)),
            12 | 14 if x & !k == 0 => (o, o, k & !x),
            0 if k & !x == 0 => (0, 14, x & !k),
            13 | 15 => (13, 4, target.wrapping_sub(x)),
            _ => continue,
        };
        let head = dp(first, d, if unary { 0 } else { a }, IMM | e);
        if let Some(&code) = enc.get(&y) {
            pairs.push([head, dp(second, d, d, IMM | code)]);
        }
        if matches!(second, 2 | 4)
            && let Some(&code) = enc.get(&y.wrapping_neg())
        {
            pairs.push([head, dp(6 - second, d, d, IMM | code)]);
        }
        if pairs.len() >= 32 {
            break;
        }
    }
    pairs
}

pub fn select(pairs: &[Pair], b: &Bdd, legal: Id) -> Option<Pair> {
    pairs
        .iter()
        .copied()
        .find(|&[x, y]| b.test(legal, x) && b.test(legal, y))
}

// Decode the emitted words independently of the enumeration equations. The
// type checks here exclude effects outside the single expression being proved.
fn expr(w: u32, input: &str, source: u32, dest: u32) -> Result<String> {
    ensure!(dest != 15 && source != 15 && rd(w) == dest && w & 0x0010_0000 == 0);
    if w & 0x0fff_0070 == 0x01a0_0000 {
        ensure!(w & 15 == source);
        return Ok(format!("(bvshl {input} #x{:08x})", (w >> 7) & 31));
    }
    ensure!(w & 0x0e00_0000 == IMM);
    ensure!(rn(w) == if matches!(op(w), 13 | 15) { 0 } else { source });
    let k = format!(
        "((_ rotate_right {}) #x{:08x})",
        ((w >> 8) & 15) * 2,
        w & 255
    );
    Ok(match op(w) {
        0 => format!("(bvand {input} {k})"),
        1 => format!("(bvxor {input} {k})"),
        2 => format!("(bvsub {input} {k})"),
        4 => format!("(bvadd {input} {k})"),
        12 => format!("(bvor {input} {k})"),
        13 => k,
        14 => format!("(bvand {input} (bvnot {k}))"),
        15 => format!("(bvnot {k})"),
        _ => bail!("unexpected superoptimizer opcode"),
    })
}

pub fn prove(out: &Path, selected: &BTreeSet<(u32, Pair)>, timeout: u64) -> Result<()> {
    let mut smt = String::from("(set-logic QF_BV)\n(declare-const x (_ BitVec 32))\n");
    for &(w, [first, second]) in selected {
        ensure!(first >> 28 == 14 && second >> 28 == 14);
        let original = expr(w, "x", rn(w), rd(w))?;
        let middle = expr(first, "x", rn(w), rd(w))?;
        let result = expr(second, &middle, rd(w), rd(w))?;
        writeln!(
            smt,
            "; {w:08x} -> {first:08x} {second:08x}\n(push)\n(assert (distinct {original} {result}))\n(check-sat)\n(pop)"
        )?;
    }
    fs::write(out.join("rewrites.smt2"), smt)?;
    if selected.is_empty() {
        fs::write(
            out.join("rewrites.log"),
            "No enumerated instruction pairs selected.\n",
        )?;
        return Ok(());
    }
    let z = Command::new("timeout")
        .args([&timeout.to_string(), "z3", "rewrites.smt2"])
        .current_dir(out)
        .output()?;
    fs::write(
        out.join("rewrites.log"),
        [&z.stdout[..], &z.stderr[..]].concat(),
    )?;
    ensure!(
        z.status.success() && z.stdout == b"unsat\n".repeat(selected.len()),
        "pair proof failed, see rewrites.log"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn prove_pairs_and_reject_counterexample() -> Result<()> {
        let out = std::env::temp_dir().join(format!("isaopt-smt-{}", std::process::id()));
        fs::create_dir_all(&out)?;
        let mut pairs = BTreeSet::new();
        for o in [0, 1, 2, 4, 12, 13, 14, 15] {
            let w = dp(o, 4, if matches!(o, 13 | 15) { 0 } else { 4 }, IMM | 0x81);
            let v = enumerate(w);
            assert!(!v.is_empty());
            pairs.extend(v.into_iter().map(|p| (w, p)))
        }
        let w = 0x13a04000 | 0x401;
        pairs.extend(enumerate(w).into_iter().map(|p| (w, p)));
        prove(&out, &pairs, 10)?;
        let (w, [x, y]) = *pairs.first().unwrap();
        // Deliberately force a different, flag-preserving result.
        let bad = BTreeSet::from([(w, [x, dp(13, rd(y), 0, IMM | 37)])]);
        assert!(prove(&out, &bad, 10).is_err());
        assert_eq!(fs::read_to_string(out.join("rewrites.log"))?, "sat\n");
        Ok(())
    }
}
