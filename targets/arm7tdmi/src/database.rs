//! Persistent verified rewrites and bounded search observations. Never infer
//! legality or correctness from similarity. Only the scheduler uses neighbors.
use crate::{
    bdd::{Bdd, Id},
    rewrite::{self, Group, Replacement},
    stoke_arm,
};
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::{Duration, Instant},
};

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct Recipe {
    pub word: u32,
    pub live: u32,
    pub body: Vec<u32>,
}
impl Recipe {
    pub fn cost(&self) -> u64 {
        crate::program::replacement_fetches(self.body.len())
    }
}
#[derive(Default, Clone, Serialize, Deserialize)]
pub struct Book {
    entries: BTreeMap<u32, Vec<Recipe>>,
}
impl Book {
    pub fn put(&mut self, recipe: Recipe) -> bool {
        let entries = self.entries.entry(recipe.word).or_default();
        if entries.contains(&recipe) {
            return false;
        }
        entries.push(recipe);
        entries.sort_by_key(|r| (r.cost(), r.body.clone(), r.live));
        true
    }
    pub fn get(&self, w: u32, live: u32, b: &Bdd, l: Id) -> Option<&Recipe> {
        self.entries.get(&w)?.iter().find(|r| {
            r.word == w
                && live & !r.live == 0
                && (1..=2).contains(&r.body.len())
                && r.body
                    .iter()
                    .all(|&x| b.test(l, x) && stoke_arm::eligible(x))
        })
    }
    fn extend(&mut self, other: &Self) {
        for entry in other.entries.values().flatten() {
            self.put(entry.clone());
        }
    }
}
/// Version of the cost model behind `Attempt::before` and `after`. Version 2
/// added block merging (docs/block-rewriting.md). Records without the field
/// deserialize as 0 and no longer inform scheduling. Recipes need no version:
/// every reuse rechecks the policy and live set, and replay re-proves them.
pub const COST_MODEL: u32 = 2;

#[derive(Clone, Serialize, Deserialize)]
struct Attempt {
    #[serde(default)]
    model: u32,
    word: u32,
    live: u32,
    signature: u64,
    before: f64,
    after: f64,
    micros: u64,
    steps: usize,
    budget: usize,
    #[serde(default)]
    predicted_saved: f64,
    #[serde(default)]
    uses: usize,
    #[serde(default)]
    executions: u64,
    proofs: usize,
    counterexamples: usize,
    unknown: usize,
    timed_out: bool,
    seed: u64,
}
#[derive(Default, Serialize, Deserialize)]
struct Store {
    book: Book,
    attempts: Vec<Attempt>,
}
fn read(path: &Path) -> Result<Store> {
    if path.try_exists()? {
        Ok(serde_json::from_slice(&fs::read(path)?)?)
    } else {
        Ok(Store::default())
    }
}
#[derive(Clone, Copy, clap::ValueEnum)]
pub enum Schedule {
    Frequency,
    Payoff,
}
pub struct Database {
    pub book: Book,
    history: Vec<Attempt>,
    recent: Vec<Attempt>,
    tried: BTreeSet<(u32, u32, u64)>,
    limit: usize,
    steps: usize,
    seed: u64,
    mode: Schedule,
    adapter: tailor_core::stoke_isa::Adapter,
}
struct Request {
    w: u32,
    live: u32,
    l: Id,
    signature: u64,
    before: f64,
    frequency: u64,
    priority: f64,
    prediction: f64,
    uses: usize,
}
// A cheap description of relevant operations. Two candidates can differ in
// thousands of branch encodings without changing any of these ALU options.
fn signature(w: u32, b: &Bdd, l: Id) -> u64 {
    let d = (w >> 12) & 15;
    let mut bits = 0u64;
    for i in 0..16 {
        let mut probes = [
            crate::lower::dp(i, d, 0, 1),
            crate::lower::dp(4, d, d, (1 << 25) | (1 << (i % 8))),
            crate::lower::dp(13, d, 0, (i << 7) | 1),
            0xe0810293,
        ];
        if i >= 8 {
            probes[1] = crate::lower::dp(4, d, d, (1 << 25) | (255 ^ (1 << (i - 8))))
        }
        probes[3] = [0xe0810293, 0xe0010293, 0xe0214293, 0xe0c10293][i as usize % 4];
        for (j, p) in probes.iter().enumerate() {
            bits |= u64::from(b.test(l, *p)) << (4 * i + j as u32);
        }
    }
    bits
}

impl Database {
    pub fn open(cfg: &crate::Cli) -> Result<Self> {
        let saved = if cfg.no_cache {
            Store::default()
        } else {
            read(&cfg.database)?
        };
        Ok(Self {
            book: saved.book,
            history: saved.attempts,
            recent: vec![],
            tried: BTreeSet::new(),
            steps: cfg.steps,
            limit: cfg.searches,
            seed: cfg.seed,
            mode: cfg.schedule,
            adapter: cfg.stoke_adapter,
        })
    }
    pub fn save(&self, cfg: &crate::Cli) -> Result<()> {
        crate::write(&cfg.out.join("searches.json"), &self.recent)?;
        if cfg.no_cache || self.recent.is_empty() {
            return Ok(());
        }
        let path = &cfg.database;
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        // Different benchmarks may run concurrently. Merge only under a short
        // file lock and atomically publish the complete new snapshot.
        let lock = fs::File::options()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(path.with_extension("lock"))?;
        lock.lock()?;
        let mut saved = read(path)?;
        saved.book.extend(&self.book);
        saved.attempts.extend_from_slice(&self.recent);
        let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
        ensure!(tmp.as_path() != path.as_path());
        crate::write(&tmp, &saved)?;
        fs::rename(tmp, path)?;
        Ok(())
    }
    fn prioritize(&self, r: &mut Request) {
        let mut near: Vec<_> = self
            .history
            .iter()
            .chain(&self.recent)
            .rev()
            .take(2048)
            .filter(|a| {
                a.model == COST_MODEL && a.budget == self.steps && a.word >> 21 == r.w >> 21
            })
            .collect();
        near.sort_by_key(|a| {
            (a.signature ^ r.signature).count_ones() * 4
                + (a.live ^ r.live).count_ones()
                + (a.word ^ r.w).count_ones()
        });
        // Predict improvement per unit time. Include misses and a prior for
        // unobserved tasks, so the first timeout cannot starve a whole family.
        let mut savings = 0.25;
        let mut micros = 2000.;
        for a in near.iter().take(6) {
            savings += ((a.before - a.after) / a.before.max(1.)).clamp(0., 1.);
            micros += a.micros as f64;
        }
        let n = 1. + (near.len().min(6)) as f64;
        r.prediction = (r.before - 1.) * savings / n;
        r.priority = match self.mode {
            Schedule::Frequency => r.frequency as f64,
            Schedule::Payoff => {
                r.frequency as f64 * r.prediction / (micros / n) * (r.uses as f64).sqrt()
            }
        };
    }
    /// Schedule only misses that could beat the current expansion. Sharing keys
    /// affect scheduling only. Every reuse checks the exact BDD independently.
    pub fn improve(
        &mut self,
        profile: &[Group],
        b: &Bdd,
        policies: &[Id],
        quota: usize,
        end: Instant,
    ) -> bool {
        if self.recent.len() >= self.limit || Instant::now() >= end {
            return false;
        }
        let mut jobs = BTreeMap::new();
        let total_fetches = profile.iter().map(|g| g.frequency.fetched).sum::<u64>();
        for &l in policies {
            for group in profile {
                let (w, live, f) = (group.word, group.live, group.frequency);
                if !stoke_arm::eligible(w) {
                    continue;
                }
                let (before, frequency) = match group.replacement(b, l, &self.book) {
                    Replacement::Keep | Replacement::Single(_) => continue,
                    Replacement::Learned(r) if r.cost() == 1 => continue,
                    Replacement::Learned(_) | Replacement::Pair(_) => {
                        (crate::program::replacement_fetches(2) as f64, f.taken)
                    }
                    Replacement::Lower => match rewrite::expansion(w, live, b, l) {
                        Some(n) => (
                            1. + n as f64 + f.loop_extra as f64 / f.taken.max(1) as f64,
                            f.taken,
                        ),
                        // A recipe could avoid virtualizing the entire image.
                        None => (26., total_fetches),
                    },
                };
                if frequency == 0 || before <= 1. {
                    continue;
                }
                let sig = signature(w, b, l);
                let key = (w, live, sig);
                if self.tried.contains(&key) {
                    continue;
                }
                let job = jobs.entry(key).or_insert(Request {
                    w,
                    live,
                    l,
                    signature: sig,
                    before,
                    frequency,
                    priority: 0.,
                    prediction: 0.,
                    uses: 0,
                });
                job.uses += 1;
            }
        }
        let mut jobs: Vec<_> = jobs.into_values().collect();
        for j in &mut jobs {
            self.prioritize(j)
        }
        jobs.sort_by(|a, b| b.priority.total_cmp(&a.priority));
        let mut changed = false;
        for _ in 0..quota {
            let n = self.recent.len();
            if n >= self.limit || jobs.is_empty() || Instant::now() >= end {
                break;
            }
            let seed = self.seed.wrapping_add(n as u64);
            // Explore outside the top-ranked set every tenth attempt.
            let j = jobs.remove(if n % 10 == 9 {
                seed as usize % jobs.len()
            } else {
                0
            });
            self.tried.insert((j.w, j.live, j.signature));
            let start = Instant::now();
            let until = end.min(start + Duration::from_millis(500));
            let legal = |w| b.test(j.l, w);
            let output = match self.adapter {
                tailor_core::stoke_isa::Adapter::Native => {
                    stoke_arm::solve(&[j.w], j.live, &legal, self.steps, seed, until)
                }
                tailor_core::stoke_isa::Adapter::Generic => {
                    stoke_arm::solve_generic(&[j.w], j.live, &legal, self.steps, seed, until)
                }
            };
            let mut after = j.before;
            if let Some(body) = output.best {
                let recipe = Recipe {
                    word: j.w,
                    live: j.live,
                    body,
                };
                after = after.min(recipe.cost() as f64);
                if after < j.before {
                    changed |= self.book.put(recipe);
                }
            }
            self.recent.push(Attempt {
                model: COST_MODEL,
                word: j.w,
                live: j.live,
                signature: j.signature,
                before: j.before,
                after,
                micros: start.elapsed().as_micros() as u64,
                steps: output.steps,
                budget: self.steps,
                predicted_saved: j.prediction,
                uses: j.uses,
                executions: j.frequency,
                proofs: output.proofs,
                counterexamples: output.counterexamples,
                unknown: output.unknown,
                timed_out: Instant::now() >= until,
                seed,
            });
        }
        changed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[test]
    fn reuse_checks_fresh_policy_and_live_outputs() {
        let mut b = Bdd::new();
        let mut book = Book::default();
        // The high half of the product clobbers LR, which must be dead.
        let w = 0xe0070093;
        let wide = 0xe08e7093;
        let live = 0xffff ^ (1 << 14);
        let r = Recipe {
            word: w,
            live,
            body: vec![wide],
        };
        assert!(book.put(r.clone()));
        assert!(!book.put(r));
        let exact = b.cube(u32::MAX, wide);
        let other = b.not(exact);
        assert!(book.get(w, live, &b, exact).is_some());
        assert!(book.get(w, 1 << 7, &b, exact).is_some());
        assert!(book.get(w, 0xffff, &b, exact).is_none());
        assert!(book.get(w, live, &b, other).is_none());
        assert!(book.get(w ^ 1, live, &b, exact).is_none());
    }

    #[test]
    fn missed_attempt_lowers_forecast_but_does_not_prove_impossibility() {
        let cfg = crate::Cli::parse_from(["tailor", "probe", "--no-cache"]);
        let mut db = Database::open(&cfg).unwrap();
        let mut r = Request {
            w: 0xe2866d05,
            live: 0xffff,
            l: 1,
            signature: 12,
            before: 26.,
            frequency: 1300,
            priority: 0.,
            prediction: 0.,
            uses: 1,
        };
        db.prioritize(&mut r);
        let prior = r.priority;
        db.history.push(Attempt {
            model: COST_MODEL,
            word: r.w,
            live: r.live,
            signature: r.signature,
            before: r.before,
            after: r.before,
            micros: 500000,
            budget: cfg.steps,
            steps: 3000,
            proofs: 0,
            counterexamples: 0,
            unknown: 0,
            timed_out: true,
            seed: cfg.seed,
            predicted_saved: r.prediction,
            uses: 1,
            executions: r.frequency,
        });
        db.prioritize(&mut r);
        assert!(0. < r.priority && r.priority < prior);
        // A different step budget has no evidence yet.
        db.steps *= 2;
        db.prioritize(&mut r);
        assert_eq!(r.priority, prior);
    }
}
