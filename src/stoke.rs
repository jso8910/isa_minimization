//! Bounded stochastic superoptimization. Based on Schkufza, Sharma and Aiken,
//! ASPLOS 2013 §§3–4. Architectural decoding, execution and proof live in the adapter.
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    collections::{HashMap, HashSet},
    time::Instant,
};

pub enum Verdict {
    Proved,
    Refined, // The adapter appended a solver counterexample.
    Unknown,
}
pub trait Problem {
    /// Each legal instruction and the disjoint opcode/operand fields it can mutate.
    fn vocabulary(&self) -> Vec<(u32, Vec<u32>)>;
    fn error(&self, body: &[u32]) -> u64;
    fn cost(&self, body: &[u32]) -> u64;
    fn validate(&mut self, body: &[u32], until: Instant) -> Verdict;
}
#[derive(Default)]
pub struct Outcome {
    pub best: Option<Vec<u32>>,
    pub steps: usize,
    pub proofs: usize,
    pub counterexamples: usize,
    pub unknown: usize,
}

/// Keep an instruction even in an inactive slot. Uniformly replacing both
/// components makes the reverse draw equally likely, including unused slots.
#[derive(Clone, Copy)]
struct Slot {
    index: usize,
    active: bool,
}

pub fn search(
    problem: &mut impl Problem,
    slots: usize,
    steps: usize,
    seed: u64,
    until: Instant,
) -> Outcome {
    let mut rng = StdRng::seed_from_u64(seed);
    let pool = problem.vocabulary();
    let mut stats = Outcome::default();
    if slots == 0 || pool.is_empty() {
        return stats;
    }
    // Equivalence classes for reversible changes. A field move leaves the
    // layout unchanged, so the reverse move samples the very same bucket.
    let mut classes = HashMap::new();
    for (i, (w, masks)) in pool.iter().enumerate() {
        for &mask in masks {
            classes
                .entry((masks.clone(), mask, w & !mask))
                .or_insert_with(Vec::new)
                .push(i);
        }
    }
    let draw = |r: &mut StdRng| Slot {
        index: r.random_range(0..pool.len()),
        active: r.random_bool(0.75),
    };
    // Whole-slot proposals use a fair activity bit for symmetric transition
    // probabilities. The initial distribution may favor non-empty sequences.
    let mut current: Vec<_> = (0..slots).map(|_| draw(&mut rng)).collect();
    let body = |seq: &[Slot]| {
        seq.iter()
            .filter(|s| s.active)
            .map(|s| pool[s.index].0)
            .collect::<Vec<_>>()
    };
    let mut seen = HashSet::new();
    let mut score = f64::INFINITY;
    for step in 0..steps {
        if step % 64 == 0 && Instant::now() >= until {
            break;
        }
        stats.steps += 1;
        let mut next = current.clone();
        let i = rng.random_range(0..slots);
        let slot = &mut next[i];
        match rng.random_range(0..4) {
            mode @ 0..=1 => {
                let (w, masks) = &pool[slot.index];
                let field = if mode == 0 || masks.len() == 1 {
                    0
                } else {
                    rng.random_range(1..masks.len())
                };
                let mask = masks[field];
                let choices = &classes[&(masks.clone(), mask, w & !mask)];
                slot.index = choices[rng.random_range(0..choices.len())];
            }
            2 => next.swap(i, rng.random_range(0..slots)),
            _ => {
                *slot = Slot {
                    index: rng.random_range(0..pool.len()),
                    active: rng.random(),
                }
            }
        }
        let proposal = body(&next);
        if proposal.is_empty() {
            continue;
        }
        let error = problem.error(&proposal);
        let cost = problem.cost(&proposal);
        if error == 0 && stats.best.as_ref().is_none_or(|b| cost < problem.cost(b)) {
            if !seen.insert(proposal.clone()) {
                continue;
            }
            if Instant::now() >= until {
                break;
            }
            stats.proofs += 1;
            match problem.validate(&proposal, until) {
                Verdict::Proved => {
                    stats.best = Some(proposal);
                    if cost <= 1 {
                        break;
                    }
                    // Start the performance phase at a verified solution.
                    current = next;
                    score = cost as f64;
                    continue;
                }
                Verdict::Refined => {
                    stats.counterexamples += 1;
                    let old = body(&current);
                    if !old.is_empty() {
                        score = problem.error(&old) as f64
                            + if stats.best.is_some() {
                                problem.cost(&old) as f64
                            } else {
                                0.
                            };
                    }
                    continue;
                }
                Verdict::Unknown => {
                    stats.unknown += 1;
                    continue;
                }
            }
        }
        let candidate = error as f64
            + if stats.best.is_some() {
                cost as f64
            } else {
                0.
            };
        // STOKE Eq. 5 with symmetric proposals. Compare in log space.
        if candidate <= score || rng.random::<f64>().ln() < 0.5 * (score - candidate) {
            current = next;
            score = candidate;
        }
    }
    stats
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    // A flagless target with two abstract operations. Unknown and test-only
    // matches must never escape the portable engine as certified recipes.
    struct Toy {
        allow: bool,
    }
    impl Problem for Toy {
        fn vocabulary(&self) -> Vec<(u32, Vec<u32>)> {
            vec![(2, vec![1]), (3, vec![1])]
        }
        fn error(&self, body: &[u32]) -> u64 {
            u64::from(!body.contains(&3))
        }
        fn cost(&self, body: &[u32]) -> u64 {
            body.len() as u64
        }
        fn validate(&mut self, _: &[u32], _: Instant) -> Verdict {
            if self.allow {
                Verdict::Proved
            } else {
                Verdict::Unknown
            }
        }
    }
    #[test]
    fn solver_unknown_and_deadline_are_not_success() {
        let end = Instant::now() + Duration::from_secs(2);
        let rejected = search(&mut Toy { allow: false }, 2, 500, 42, end);
        assert!(rejected.unknown > 0 && rejected.best.is_none());
        let accepted = search(&mut Toy { allow: true }, 2, 500, 42, end);
        assert_eq!(accepted.best, Some(vec![3]));
        assert_eq!(
            search(&mut Toy { allow: true }, 2, 500, 42, Instant::now()).steps,
            0
        );
    }
}
