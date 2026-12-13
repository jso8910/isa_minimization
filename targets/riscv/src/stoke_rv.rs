//! RV32 arithmetic adapter to TAILOR's shared STOKE search. A one-word
//! replacement retains the destination and cannot change memory or the PC.
use crate::{
    isa::{self, Op, imm_i, rd, rs1, rs2},
    machine,
};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    collections::BTreeSet,
    time::{Duration, Instant},
};
use tailor_core::stoke::{self, Verdict};
use z3::{SatResult, Solver, ast::BV, with_z3_config};

const RD: u32 = 0xf80;
const RS1: u32 = 0xf8000;
const RS2: u32 = 0x1f00000;
const IMM: u32 = 0xfff00000;
const REG: &[u32] = &[
    0x33, 0x40000033, 0x1033, 0x2033, 0x3033, 0x4033, 0x5033, 0x40005033, 0x6033, 0x7033,
    0x02000033, 0x02001033, 0x02002033, 0x02003033, 0x02004033, 0x02005033, 0x02006033, 0x02007033,
];

struct Arithmetic<'a> {
    source: u32,
    probes: Vec<[u32; 32]>,
    legal: &'a dyn Fn(u32) -> bool,
}

impl stoke::Problem for Arithmetic<'_> {
    fn vocabulary(&self) -> Vec<(u32, Vec<u32>)> {
        let regs = [0, rs1(self.source), rs2(self.source), rd(self.source)]
            .into_iter()
            .collect::<BTreeSet<_>>();
        let d = (rd(self.source) as u32) << 7;
        let mut candidates = vec![];
        for a in regs.iter().map(|&r| (r as u32) << 15) {
            for b in regs.iter().map(|&r| (r as u32) << 20) {
                candidates.extend(
                    REG.iter()
                        .map(|op| (op | d | a | b, vec![!(RD | RS1 | RS2), RS1, RS2])),
                );
            }
            for imm in [-1, 0, 1, 2, 4, 8, 16, 31, imm_i(self.source) as i32] {
                let v = ((imm as u32) & 4095) << 20;
                for f in [0, 2, 3, 4, 6, 7] {
                    candidates.push((
                        0x13 | (f << 12) | d | a | v,
                        vec![!(RD | RS1 | IMM), RS1, IMM],
                    ));
                }
                for op in [0x1013, 0x5013, 0x40005013] {
                    candidates.push((op | d | a | (v & RS2), vec![!(RD | RS1 | RS2), RS1, RS2]));
                }
            }
        }
        candidates.retain(|(word, _)| (self.legal)(*word));
        candidates.sort_unstable();
        candidates.dedup();
        candidates
    }

    fn error(&self, body: &[u32]) -> u64 {
        let a = self.source;
        let b = body[0];
        self.probes
            .iter()
            .map(|regs| {
                let eval = |word| {
                    machine::arithmetic(
                        isa::decode(word).unwrap(),
                        word,
                        regs[rs1(word)],
                        regs[rs2(word)],
                    )
                    .unwrap()
                };
                u64::from((eval(a) ^ eval(b)).count_ones())
            })
            .sum()
    }

    fn cost(&self, body: &[u32]) -> u64 {
        body.len() as u64
    }

    fn validate(&mut self, body: &[u32], until: Instant) -> Verdict {
        let ms = until
            .saturating_duration_since(Instant::now())
            .as_millis()
            .min(50);
        if ms == 0 {
            return Verdict::Unknown;
        }
        let mut cfg = z3::Config::new();
        cfg.set_timeout_msec(ms as u64);
        with_z3_config(&cfg, || {
            let regs: [BV; 32] = std::array::from_fn(|r| {
                if r == 0 {
                    bv(0)
                } else {
                    BV::new_const(format!("x{r}"), 32)
                }
            });
            let result = |w| expr(w, &regs[rs1(w)], &regs[rs2(w)]).unwrap();
            let solver = Solver::new();
            solver.assert(result(self.source).eq(result(body[0])).not());
            match solver.check() {
                SatResult::Unsat => Verdict::Proved,
                SatResult::Unknown => Verdict::Unknown,
                SatResult::Sat => {
                    let model = solver.get_model().unwrap();
                    self.probes.push(std::array::from_fn(|r| {
                        model.eval(&regs[r], true).and_then(|x| x.as_u64()).unwrap() as u32
                    }));
                    Verdict::Refined
                }
            }
        })
    }
}

fn bv(x: u32) -> BV {
    BV::from_u64(u64::from(x), 32)
}

fn expr(word: u32, a: &BV, b: &BV) -> Option<BV> {
    use Op::*;
    let imm = bv(imm_i(word));
    let shift = bv(imm_i(word) & 31);
    let shreg = b.bvand(bv(31));
    let ult = |b: &BV| a.bvult(b).ite(&bv(1), &bv(0));
    let slt = |b: &BV| a.bvslt(b).ite(&bv(1), &bv(0));
    Some(match isa::decode(word)? {
        Lui => bv(word & 0xfffff000),
        Add => a.bvadd(b),
        Addi => a.bvadd(imm),
        Sub => a.bvsub(b),
        Sll => a.bvshl(shreg),
        Srl => a.bvlshr(shreg),
        Sra => a.bvashr(shreg),
        Slli => a.bvshl(shift),
        Srli => a.bvlshr(shift),
        Srai => a.bvashr(shift),
        Slt => slt(b),
        Sltu => ult(b),
        Slti => slt(&imm),
        Sltiu => ult(&imm),
        Xor => a.bvxor(b),
        Xori => a.bvxor(imm),
        Or => a.bvor(b),
        Ori => a.bvor(imm),
        And => a.bvand(b),
        Andi => a.bvand(imm),
        Mul => a.bvmul(b),
        Mulh => a.sign_ext(32).bvmul(b.sign_ext(32)).extract(63, 32),
        Mulhsu => a.sign_ext(32).bvmul(b.zero_ext(32)).extract(63, 32),
        Mulhu => a.zero_ext(32).bvmul(b.zero_ext(32)).extract(63, 32),
        Div => b.eq(bv(0)).ite(&bv(u32::MAX), &a.bvsdiv(b)),
        Divu => a.bvudiv(b),
        Rem => a.bvsrem(b),
        Remu => a.bvurem(b),
        _ => return None,
    })
}

pub fn solve(source: u32, legal: &dyn Fn(u32) -> bool, end: Instant) -> Option<u32> {
    let op = isa::decode(source)?;
    machine::arithmetic(op, source, 0, 1)?;
    let seed = u64::from(source);
    let mut rng = StdRng::seed_from_u64(seed);
    let mut probes = vec![];
    for x in [0, 1, 3, u32::MAX, 0x80000000] {
        let mut probe = [x; 32];
        probe[0] = 0;
        probes.push(probe);
    }
    for _ in 0..8 {
        let mut probe: [u32; 32] = rng.random();
        probe[0] = 0;
        probes.push(probe);
    }
    let mut problem = Arithmetic {
        source,
        probes,
        legal,
    };
    stoke::search(
        &mut problem,
        1,
        640,
        seed,
        end.min(Instant::now() + Duration::from_millis(75)),
    )
    .best
    .map(|words| words[0])
}

/// Validate a recorded in-place result independently of the search's runtime.
pub fn equivalent(source: u32, result: u32, end: Instant) -> bool {
    if rd(source) != rd(result)
        || isa::decode(source)
            .and_then(|op| machine::arithmetic(op, source, 0, 1))
            .is_none()
        || isa::decode(result)
            .and_then(|op| machine::arithmetic(op, result, 0, 1))
            .is_none()
    {
        return false;
    }
    let mut p = Arithmetic {
        source,
        probes: vec![],
        legal: &|_| true,
    };
    matches!(
        stoke::Problem::validate(&mut p, &[result], end),
        Verdict::Proved
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_operand_swap_to_satisfy_register_policy() {
        // add x10,x5,x6 is excluded but add x10,x6,x5 is legal.
        // Restrict the vocabulary to exercise finding the only valid candidate.
        let source = 0x00628533;
        let replacement = 0x00530533;
        let end = Instant::now() + Duration::from_secs(2);
        assert_eq!(solve(source, &|w| w == replacement, end), Some(replacement));
        assert!(!equivalent(source, 0x40530533, end));
    }
}
