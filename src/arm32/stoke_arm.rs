//! ARM bindings for the portable STOKE walk. This first vocabulary excludes
//! conditionals, flag setters, memory and PC/SP. The ELF translator handles those.
use super::{arm, definitions, lower::dp};
use isa_minimization::{
    bit::BitPattern,
    isa_specification::{ISA, StackDirection, StackPointer},
    semantic_matching::{BddEquality, Z3EquivalenceManager},
    stoke::{self, Problem, Verdict},
    superoptimization::Program,
};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    collections::BTreeMap,
    time::{Duration, Instant},
};

pub fn isa() -> ISA {
    ISA {
        registers: definitions::registers(),
        instructions: definitions::instructions(),
        sp: StackPointer {
            register: definitions::gpr(13),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: definitions::gpr(15),
    }
}
thread_local! { static ISA_DEF:ISA=isa(); }

/// Input and output register masks for the supported, flag-independent subset.
/// Recheck even serialized words before allowing the fast register evaluator.
fn effects(w: u32) -> Option<(u32, u32)> {
    if w >> 28 != 14 || w & (1 << 20) != 0 {
        return None;
    }
    let r = |n: u32| 1u32 << (w >> n & 15);
    let (a, d, s, m) = (r(16), r(12), r(8), r(0));
    let (read, write) = if w & 0x0fc000f0 == 0x90 {
        if a == m || (w & (1 << 21) == 0 && d != 1) {
            return None;
        }
        (m | s | if w & (1 << 21) != 0 { d } else { 0 }, a)
    } else if w & 0x0fa000f0 == 0x00800090 {
        if a == d || m & (a | d) != 0 {
            return None;
        }
        (m | s, a | d)
    } else if w & 0x0e000010 == 0 || w & 0x0e000000 == 0x02000000 {
        let op = w >> 21 & 15;
        if !matches!(op,0..=4|12..=15) {
            return None;
        }
        if matches!(op, 13 | 15) && a != 1 {
            return None;
        }
        let base = if matches!(op, 13 | 15) { 0 } else { a };
        if w & (1 << 25) == 0 && w & 0xff0 == 0x60 {
            return None;
        }
        (base | if w & (1 << 25) == 0 { m } else { 0 }, d)
    } else {
        return None;
    };
    ((read | write) & 0xa000 == 0).then_some((read, write))
}
pub fn eligible(w: u32) -> bool {
    effects(w).is_some()
}
fn decode(words: &[u32], target: &ISA) -> Option<Program> {
    let instructions = words
        .iter()
        .map(|&w| {
            effects(w)?;
            let bits = BitPattern::parse(&format!("{w:032b}"));
            target
                .instructions
                .iter()
                .find_map(|i| i.find_match(&bits.bits))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Program::from_instructions(instructions, words.len()))
}

type State = [u32; 16];
fn compare(src: &[u32], body: &[u32], live: u32, deadline: Instant) -> Option<BddEquality> {
    if body.is_empty() || body.len() > 4 || src.is_empty() {
        return None;
    }
    ISA_DEF.with(|target| {
        let left = decode(src, target)?;
        let right = decode(body, target)?;
        let regs = target
            .registers
            .iter()
            .filter(|r| r.identifier >= 15 || live & (1 << r.identifier) != 0)
            .cloned()
            .collect();
        let mut check = Z3EquivalenceManager::from_instructions_with_live_out_registers(
            &left, &right, target, regs,
        );
        check.try_compare(
            deadline
                .checked_duration_since(Instant::now())?
                .min(Duration::from_millis(250)),
        )
    })
}

pub fn verified(src: u32, body: &[u32], live: u32, deadline: Instant) -> bool {
    matches!(
        compare(&[src], body, live, deadline),
        Some(BddEquality::Equal)
    )
}

struct Arm<'a> {
    source: &'a [u32],
    live: u32,
    inputs: u32,
    outputs: u32,
    probes: Vec<(State, State)>,
    legal: &'a dyn Fn(u32) -> bool,
}
impl Arm<'_> {
    fn add(&mut self, input: State) {
        self.probes.push((input, arm::alu(self.source, input)))
    }
}

impl Problem for Arm<'_> {
    fn vocabulary(&self) -> Vec<(u32, Vec<u32>)> {
        // Build a finite operand domain from actual register roles. Limit scratch
        // destinations to one dead register to avoid enumerating the whole file.
        let mut pool = BTreeMap::new();
        let mut offer = |w, fields: &[u32]| {
            if eligible(w) && (self.legal)(w) {
                pool.insert(w, fields.to_vec());
            }
        };
        let regs: Vec<u32> = (0..15)
            .filter(|i| (self.inputs | self.outputs) >> i & 1 != 0)
            .collect();
        let dead = (0..15)
            .rev()
            .find(|&i| i != 13 && (self.inputs | self.outputs | self.live) >> i & 1 == 0);
        let dest: Vec<_> = regs
            .iter()
            .copied()
            .filter(|i| self.outputs >> i & 1 != 0)
            .collect();
        let immediate = self.source.iter().find(|w| *w >> 25 & 7 == 1);
        for &d in &dest {
            // Zero, one, and their complements are useful even when the
            // source has no immediate operand (e.g. a bitwise operation).
            if immediate.is_none() {
                for op in [13, 15] {
                    for k in [0, 1] {
                        offer(
                            dp(op, d, 0, 1 << 25 | k),
                            &[0x1e00000, 0xff, 0xf0000, 0xf000],
                        );
                    }
                }
            }
            // An in-place unary operation cannot overwrite its only input
            // while constructing a second operand. Offer a dead temporary.
            if regs.len() == 1
                && let Some(tmp) = dead
            {
                for op in [13, 15] {
                    for k in [0, 1] {
                        offer(
                            dp(op, tmp, 0, 1 << 25 | k),
                            &[0x1e00000, 0xff, 0xf0000, 0xf000],
                        );
                    }
                }
                for op in [0, 1, 2, 3, 4, 12, 14] {
                    for (a, m) in [(d, tmp), (tmp, d)] {
                        offer(dp(op, d, a, m), &[0x1e00000, 0xf0000, 0xf000, 15]);
                    }
                }
            }
            for &a in &regs {
                if let Some(&orig) = immediate {
                    // Explore every unrotated constant, including values outside the
                    // cheap pair cache. Other families remain available to the walk.
                    for op in [orig >> 21 & 15, 4, 2, 13, 12, 1] {
                        if matches!(op, 13 | 15) && a != d {
                            continue;
                        }
                        for k in 0..=255 {
                            offer(
                                dp(
                                    op,
                                    d,
                                    if matches!(op, 13 | 15) { 0 } else { a },
                                    1 << 25 | k,
                                ),
                                &[0x1e00000, 0xff, 0xf0000, 0xf000],
                            );
                        }
                    }
                }
                for &m in &regs {
                    for op in [0, 1, 2, 3, 4, 12, 13, 14, 15] {
                        offer(
                            dp(op, d, if matches!(op, 13 | 15) { 0 } else { a }, m),
                            &[0x1e00000, 0xf0000, 0xf000, 15],
                        );
                    }
                    for sh in 1..=31 {
                        offer(dp(13, d, 0, m | sh << 7), &[0x1e00000, 0xf80, 15, 0xf000]);
                    }
                    offer(
                        0xe0000090 | d << 16 | a << 8 | m,
                        &[1 << 21, 0xf0000, 0xf00, 15],
                    );
                    for &acc in &regs {
                        offer(
                            0xe0200090 | d << 16 | acc << 12 | a << 8 | m,
                            &[1 << 21, 0xf0000, 0xf00, 15, 0xf000],
                        );
                    }
                    for hi in dead.into_iter().chain(dest.iter().copied()) {
                        for sign in [0, 1 << 22] {
                            offer(
                                0xe0800090 | sign | hi << 16 | d << 12 | a << 8 | m,
                                &[1 << 22, 0xf0000, 0xf000, 0xf00, 15],
                            );
                        }
                    }
                }
            }
        }
        pool.into_iter().collect()
    }
    fn cost(&self, body: &[u32]) -> u64 {
        if body.len() == 1 {
            1
        } else {
            body.len() as u64 + 2
        }
    }
    fn error(&self, body: &[u32]) -> u64 {
        let mut error = 0;
        let writes = body.iter().fold(0, |m, &w| m | effects(w).unwrap().1);
        for &(input, expected) in &self.probes {
            let actual = arm::alu(body, input);
            let mut mask = (self.outputs | writes) & self.live & 0x7fff;
            while mask != 0 {
                let r = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                let mut diff = (actual[r] ^ expected[r]).count_ones();
                // STOKE Eq. 15. A misplaced value helps guide search but never
                // scores zero unless the correct architectural register matches.
                if diff > 1 {
                    for value in &actual[..15] {
                        diff = diff.min(1 + (value ^ expected[r]).count_ones());
                    }
                }
                error += u64::from(diff);
            }
        }
        error
    }
    fn validate(&mut self, body: &[u32], until: Instant) -> Verdict {
        match compare(self.source, body, self.live, until) {
            Some(BddEquality::Equal) => Verdict::Proved,
            Some(BddEquality::Unequal(ex)) => {
                let mut sample = [0; 16];
                for (id, v) in ex.registers {
                    if id < 15 {
                        sample[id as usize] = v.value as u32
                    }
                }
                self.add(sample);
                Verdict::Refined
            }
            None => Verdict::Unknown,
        }
    }
}

pub fn solve(
    source: &[u32],
    live: u32,
    allowed: &dyn Fn(u32) -> bool,
    steps: usize,
    seed: u64,
    end: Instant,
) -> stoke::Outcome {
    let mut problem = Arm {
        source,
        live,
        inputs: 0,
        outputs: 0,
        probes: vec![],
        legal: allowed,
    };
    for &w in source {
        let Some((read, write)) = effects(w) else {
            return stoke::Outcome::default();
        };
        problem.inputs |= read;
        problem.outputs |= write;
    }
    if problem.outputs & live == 0 {
        return stoke::Outcome::default();
    }
    let mut rng = StdRng::seed_from_u64(seed);
    for value in [0, 1, u32::MAX, 0x80000000] {
        problem.add([value; 16])
    }
    for _ in 0..8 {
        problem.add(rng.random())
    }
    stoke::search(&mut problem, 2, steps, seed, end)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn low_product_and_live_clobber() {
        let end = Instant::now() + Duration::from_secs(8);
        let (src, wide) = (0xe0070093, 0xe08e7093);
        let dead = 0xffff & !(1 << 14);
        assert!(verified(src, &[wide], dead, end));
        assert!(!verified(src, &[wide], 0xffff, end));
        assert!(!verified(src, &[0xe3a07000], dead, end));
        let result = solve(&[src], dead, &|w| w & 0x0fc000f0 != 0x90, 25000, 42, end);
        assert_eq!(result.best.unwrap().len(), 1);
    }
    #[test]
    fn reject_unsafe_words() {
        for w in [
            0xe59f0000, 0xe12fff1e, 0xe0100092, 0xe1a0000f, 0xe1a00060, 0x12811001, 0xe0810191,
        ] {
            assert!(!eligible(w), "{w:08x}");
        }
    }
}
