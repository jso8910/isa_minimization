//! NSGA-II search. Only symbolic construction needs mutable BDD access.
//! Evaluation of the resulting immutable roots is parallel and deterministic.
use crate::{
    bdd::Id,
    isa::{Expr, Isa, Policy},
};
use anyhow::Result;
use rayon::prelude::*;
use serde::Serialize;
use std::{
    collections::{HashMap, HashSet},
    time::Instant,
};

#[derive(Clone, Serialize)]
pub struct Candidate {
    #[serde(skip)]
    pub legal: Id,
    #[serde(skip)]
    genes: u128,
    pub policy: Policy,
    pub estimated_area: f64,
    pub estimated_cycles: u64,
    pub estimated_words: usize,
}
impl Candidate {
    fn costs(&self) -> [f64; 3] {
        [
            self.estimated_area,
            self.estimated_cycles as f64,
            self.estimated_words as f64,
        ]
    }
    pub fn score(&self) -> f64 {
        self.estimated_area * self.estimated_cycles as f64
    }
    fn dominates(&self, x: &Self) -> bool {
        let a = self.costs();
        let b = x.costs();
        a != b && (0..3).all(|i| a[i] <= b[i])
    }
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
}
// Shared-field mutations affect all their forms. Scoped variants let the
// search retain a cheap primitive while removing a more expensive variant.
fn genes(isa: &mut Isa, basis: Id) -> Result<Vec<(Expr, Id)>> {
    let form = |s: &str| Expr::Form { form: s.into() };
    let eq = |s: &str, x, m| Expr::Eq {
        field: s.into(),
        eq: x,
        mask: m,
    };
    let spec = &isa.def.search;
    let mut all: Vec<_> = spec.forms.iter().map(|s| form(s)).collect();
    for (name, values) in &spec.values {
        for &k in values {
            all.push(eq(name, k, None))
        }
    }
    for f in &spec.bits {
        for bit in 0..isa.bits(f)?.len() {
            all.push(eq(f, 1 << bit, Some(1 << bit)))
        }
    }
    for family in &spec.scoped_forms {
        for expr in &spec.scoped_rules {
            all.push(Expr::All {
                all: vec![form(family), expr.clone()],
            })
        }
    }
    let mut out = vec![];
    let mut seen = HashSet::new();
    for e in all {
        let x = isa.expr(&e)?;
        let id = isa.b.and(x, isa.base);
        if id != 0 && !isa.b.intersects(basis, id) && seen.insert(id) {
            out.push((e, isa.b.not(id)))
        }
    }
    anyhow::ensure!(
        out.len() <= 128,
        "{} independent GA rules exceed the 128-bit genome",
        out.len()
    );
    Ok(out)
}
// Non-dominated sorting and normalized crowding distance. Keep distinct
// cost points ahead of duplicates so a flat objective cannot fill a front.
fn rank(pop: &[Candidate], limit: usize) -> Vec<usize> {
    let n = pop.len();
    let mut lost = vec![0; n];
    let mut beats = vec![vec![]; n];
    for i in 0..n {
        for j in 0..n {
            if pop[i].dominates(&pop[j]) {
                lost[j] += 1;
                beats[i].push(j)
            }
        }
    }
    let mut front: Vec<_> = (0..n).filter(|&i| lost[i] == 0).collect();
    let mut selected = vec![];
    while !front.is_empty() && selected.len() < limit {
        let mut dist = vec![0.; n];
        for k in 0..3 {
            let cost = |&i: &usize| pop[i].costs()[k];
            front.sort_by(|x, y| cost(x).total_cmp(&cost(y)));
            let delta = cost(front.last().unwrap()) - cost(&front[0]);
            if delta == 0. {
                continue;
            }
            dist[front[0]] = f64::INFINITY;
            dist[*front.last().unwrap()] = f64::INFINITY;
            for w in front.windows(3) {
                dist[w[1]] += (cost(&w[2]) - cost(&w[0])) / delta
            }
        }
        front.sort_by(|&x, &y| {
            dist[y]
                .total_cmp(&dist[x])
                .then_with(|| pop[x].genes.count_ones().cmp(&pop[y].genes.count_ones()))
        });
        let mut next = vec![];
        for i in front {
            selected.push(i);
            for &j in &beats[i] {
                lost[j] -= 1;
                if lost[j] == 0 {
                    next.push(j)
                }
            }
        }
        front = next;
    }
    selected.truncate(limit);
    selected
}
pub struct Search {
    pub front: Vec<Candidate>,
    pub form_probe: Option<Candidate>,
    pub evaluated: usize,
    pub generations: usize,
}
/// Target-owned software cost model and optional superoptimizer feedback.
pub trait Feedback: Sync {
    fn estimate(&self, bdd: &crate::bdd::Bdd, legal: Id) -> (u64, usize);

    fn improve(&mut self, _bdd: &crate::bdd::Bdd, _candidates: &[Id], _until: Instant) -> bool {
        false
    }
}

pub fn run(
    isa: &mut Isa,
    basis: Id,
    estimate_area: impl Fn(&crate::bdd::Bdd, Id) -> f64 + Sync,
    feedback: &mut impl Feedback,
    cap: Option<f64>,
    pipeline: bool,
    seed: u64,
    until: Instant,
) -> Result<Search> {
    let ops = genes(isa, basis)?;
    let mut rng = Rng(seed.max(1));
    let mut seen = HashSet::new();
    let mut pop = vec![];
    let mut pool = vec![0, 1, 2, 3, 0xff, 0xf, 0x3f, 0x73, 0xf3];
    pool.extend((0..ops.len()).map(|i| 1u128 << i));
    // Preserve some low-complexity policy choices across the estimated
    // frontier. A field-heavy prediction can lose after ELF patching or
    // mapping, while a whole form can disconnect a large pipeline cone.
    let mut form_genes = 0;
    if pipeline {
        let forms: Vec<u128> = ops
            .iter()
            .enumerate()
            .filter(|(_, (expr, _))| matches!(expr, Expr::Form { .. }))
            .take(12)
            .map(|(i, _)| 1 << i)
            .collect();
        for (i, &a) in forms.iter().enumerate() {
            form_genes |= a;
            for (j, &b) in forms.iter().enumerate().skip(i + 1) {
                pool.push(a | b);
                for &c in &forms[j + 1..] {
                    pool.push(a | b | c);
                }
            }
        }
    }
    let mut best = f64::INFINITY;
    let mut stale = 0;
    let mut generations = 0;
    let mut archive: Vec<Candidate> = vec![];
    let mut front: Vec<Candidate> = vec![];
    // Root identity is canonical even when two different genomes encode the same set.
    let mut roots = HashMap::new();
    roots.insert(0u128, isa.base);
    loop {
        let mut work = vec![];
        for genome in pool.drain(..) {
            let mut key = 0;
            let mut l = isa.base;
            let mut rules = vec![];
            for (j, (e, predicate)) in ops.iter().enumerate() {
                if genome >> j & 1 == 0 {
                    continue;
                }
                key |= 1 << j;
                let old = l;
                l = *roots
                    .entry(key)
                    .or_insert_with(|| isa.b.and(old, *predicate));
                if old != l {
                    rules.push(e.clone())
                }
            }
            if seen.insert(l) {
                work.push((
                    l,
                    genome,
                    Policy {
                        exclude: rules,
                        basis_only: false,
                    },
                ))
            }
        }
        let batch: Vec<_> = work
            .into_par_iter()
            .map(|(legal, genes, policy)| {
                let estimated_area = estimate_area(&isa.b, legal);
                let (estimated_cycles, estimated_words) = feedback.estimate(&isa.b, legal);
                Candidate {
                    legal,
                    genes,
                    policy,
                    estimated_area,
                    estimated_cycles,
                    estimated_words,
                }
            })
            .collect();
        let start = archive.len();
        archive.extend(batch.iter().cloned());
        pop.extend(batch);
        let mut first = start;
        if generations % 4 == 0 {
            // Alternate product leaders with low-area candidates that may
            // become competitive after eliminating one expensive expansion.
            let mut pool = pop.iter().collect::<Vec<_>>();
            pool.sort_by(|a, b| a.score().total_cmp(&b.score()));
            let mut ids: Vec<_> = pool.iter().take(5).map(|x| x.legal).collect();
            pool.sort_by(|a, b| a.estimated_area.total_cmp(&b.estimated_area));
            ids.extend(pool.iter().take(3).map(|x| x.legal));
            if let Some(cap) = cap {
                // Include the smallest designs just above the cap. Savings
                // on a single hot expansion might bring these into contention.
                ids.extend(
                    pool.iter()
                        .filter(|c| (c.estimated_cycles as f64) <= cap)
                        .take(2)
                        .map(|c| c.legal),
                );
                ids.extend(
                    pool.iter()
                        .filter(|c| {
                            (c.estimated_cycles as f64) > cap
                                && (c.estimated_cycles as f64) < 1.25 * cap
                        })
                        .take(2)
                        .map(|c| c.legal),
                );
            }
            ids.sort_unstable();
            ids.dedup();
            if feedback.improve(&isa.b, &ids, until) {
                // Every old policy can reuse a new sequence. Rebuild dominance
                // from the archive, including previously discarded candidates.
                archive.par_iter_mut().for_each(|c| {
                    (c.estimated_cycles, c.estimated_words) = feedback.estimate(&isa.b, c.legal);
                });
                front.clear();
                first = 0;
                let costs: HashMap<_, _> = archive.iter().map(|c| (c.legal, c.costs())).collect();
                for c in &mut pop {
                    c.estimated_cycles = costs[&c.legal][1] as u64;
                    c.estimated_words = costs[&c.legal][2] as usize;
                }
            }
        }
        for x in &archive[first..] {
            if x.score() < best {
                stale = 0;
                best = x.score()
            }
            if front
                .iter()
                .any(|y| y.dominates(x) || y.costs() == x.costs())
            {
                continue;
            }
            front.retain(|y| !x.dominates(y));
            front.push(x.clone())
        }
        if first == 0 && generations > 0 {
            let mut active = pop.iter().map(|x| x.legal).collect::<HashSet<_>>();
            pop.extend(front.iter().filter(|x| active.insert(x.legal)).cloned());
        }
        let keep = rank(&pop, 48);
        pop = keep.iter().map(|&i| pop[i].clone()).collect();
        generations += 1;
        stale += 1;
        if Instant::now() >= until
            || stale >= 24
            || generations >= 120
            || isa.b.nodes.len() > 1_500_000
            || ops.is_empty()
        {
            break;
        }
        for _ in 0..64 {
            let mut parent = || {
                let i = rng.pick(pop.len()).min(rng.pick(pop.len()));
                pop[i].genes
            };
            let a = parent();
            let b = parent();
            let mask = (rng.next() as u128) << 64 | rng.next() as u128;
            let mut child = (a & mask) | (b & !mask);
            for _ in 0..=rng.pick(4) {
                child ^= 1 << rng.pick(ops.len())
            }
            pool.push(child)
        }
    }
    front.sort_by(|x, y| {
        x.score()
            .total_cmp(&y.score())
            .then(x.estimated_words.cmp(&y.estimated_words))
    });
    let form_probe = archive
        .into_iter()
        .filter(|c| c.genes != 0 && c.genes & !form_genes == 0)
        .filter(|c| cap.is_none_or(|cap| c.estimated_cycles as f64 <= cap))
        .min_by(|a, b| {
            if cap.is_some() {
                a.estimated_area
                    .total_cmp(&b.estimated_area)
                    .then(a.estimated_cycles.cmp(&b.estimated_cycles))
            } else {
                a.score().total_cmp(&b.score())
            }
        });
    Ok(Search {
        front,
        form_probe,
        evaluated: seen.len(),
        generations,
    })
}
