//! NSGA-II search. Only symbolic construction needs mutable BDD access.
//! Evaluation of the resulting immutable roots is parallel and deterministic.
use crate::{
    bdd::{Bdd, Id},
    genome::{Genome, Rng, Space},
    isa::{Expr, Isa, Policy},
};
use anyhow::{Result, ensure};
use rayon::prelude::*;
use serde::Serialize;
use std::{
    collections::{BTreeSet, HashMap, HashSet},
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
    /// Whether the software model found an implementation. Test this before
    /// comparing costs. `u64::MAX` loses its identity when converted to `f64`.
    pub fn feasible(&self) -> bool {
        self.estimated_cycles != u64::MAX && self.estimated_area.is_finite()
    }
    pub fn score(&self) -> f64 {
        self.estimated_area * self.estimated_cycles as f64
    }
    fn dominates(&self, x: &Self) -> bool {
        dominates(&self.costs(), &x.costs())
    }
}
fn dominates(a: &[f64; 3], b: &[f64; 3]) -> bool {
    a != b && (0..3).all(|i| a[i] <= b[i])
}
// Shared-field mutations affect all their forms. Scoped variants let the
// search retain a cheap primitive while removing a more expensive variant.
pub(crate) fn presets(isa: &Isa) -> Result<Vec<Expr>> {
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
    Ok(all)
}
fn genes(isa: &mut Isa, basis: Id) -> Result<Vec<(Expr, Id)>> {
    let mut out = vec![];
    let mut seen = HashSet::new();
    for e in presets(isa)? {
        let x = isa.expr(&e)?;
        let id = isa.b.and(x, isa.base);
        if id != 0 && !isa.b.intersects(basis, id) && seen.insert(id) {
            out.push((e, isa.b.not(id)))
        }
    }
    ensure!(
        out.len() <= 128,
        "{} independent GA rules exceed the 128-bit genome",
        out.len()
    );
    Ok(out)
}
// Non-dominated sorting and normalized crowding distance. Keep distinct
// cost points ahead of duplicates so a flat objective cannot fill a front.
// Complexity breaks the remaining ties.
fn rank(costs: &[[f64; 3]], complexity: &[u32], limit: usize) -> Vec<usize> {
    let n = costs.len();
    let mut lost = vec![0; n];
    let mut beats = vec![vec![]; n];
    for i in 0..n {
        for j in 0..n {
            if dominates(&costs[i], &costs[j]) {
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
            let cost = |&i: &usize| costs[i][k];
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
                .then_with(|| complexity[x].cmp(&complexity[y]))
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
/// Why a search ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Stop {
    /// `until` passed. The result depends on machine speed.
    Deadline,
    /// The BDD reached its node limit.
    Nodes,
    /// No recent generation improved the best costs, or nothing can vary.
    Converged,
    /// The generation limit was reached.
    Generations,
}
pub struct Search {
    pub front: Vec<Candidate>,
    pub form_probe: Option<Candidate>,
    pub evaluated: usize,
    pub generations: usize,
    /// Distinct legal sets refused by the viability check.
    pub rejected: usize,
    /// Evaluated candidates the software model cannot implement.
    pub infeasible: usize,
    /// Tightening the program-minimum seed used up its share of the time
    /// budget, so this result can depend on machine speed.
    pub seeds_truncated: bool,
    pub stop: Stop,
}
/// Target-owned software cost model and optional superoptimizer feedback.
pub trait Feedback: Sync {
    /// Estimated dynamic cost and static words. A cost of `u64::MAX` means the
    /// program cannot be rewritten for this set.
    fn estimate(&self, bdd: &crate::bdd::Bdd, legal: Id) -> (u64, usize);

    fn improve(&mut self, _bdd: &crate::bdd::Bdd, _candidates: &[Id], _until: Instant) -> bool {
        false
    }
}

/// Search over the fixed preset rules that leave `basis` intact. See
/// [`explore`] for the open-ended space.
#[allow(clippy::too_many_arguments)]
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
    let stop;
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
        let costs: Vec<_> = pop.iter().map(Candidate::costs).collect();
        let complexity: Vec<_> = pop.iter().map(|c| c.genes.count_ones()).collect();
        let keep = rank(&costs, &complexity, 48);
        pop = keep.iter().map(|&i| pop[i].clone()).collect();
        generations += 1;
        stale += 1;
        if let Some(reason) = finished(
            &isa.b,
            until,
            NODE_LIMIT,
            stale >= 24 || ops.is_empty(),
            generations >= 120,
        ) {
            stop = reason;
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
    let infeasible = archive.iter().filter(|c| !c.feasible()).count();
    let form_probe = archive
        .into_iter()
        .filter(|c| c.genes != 0 && c.genes & !form_genes == 0)
        .filter(|c| cap.is_none_or(|cap| c.estimated_cycles as f64 <= cap))
        .min_by(|a, b| probe_order(a, b, cap));
    Ok(Search {
        front,
        form_probe,
        evaluated: seen.len(),
        generations,
        rejected: 0,
        infeasible,
        seeds_truncated: false,
        stop,
    })
}
fn probe_order(a: &Candidate, b: &Candidate, cap: Option<f64>) -> std::cmp::Ordering {
    if cap.is_some() {
        a.estimated_area
            .total_cmp(&b.estimated_area)
            .then(a.estimated_cycles.cmp(&b.estimated_cycles))
    } else {
        a.score().total_cmp(&b.score())
    }
}

/// Default bound on BDD nodes. Nodes are never freed.
pub const NODE_LIMIT: usize = 1_500_000;

fn finished(
    bdd: &Bdd,
    until: Instant,
    nodes: usize,
    converged: bool,
    generations: bool,
) -> Option<Stop> {
    if Instant::now() >= until {
        Some(Stop::Deadline)
    } else if bdd.nodes.len() > nodes {
        Some(Stop::Nodes)
    } else if converged {
        Some(Stop::Converged)
    } else {
        generations.then_some(Stop::Generations)
    }
}

/// Decides whether a legal set is acceptable on its own, for example because a
/// completeness check can reconstruct every operation the target needs. May
/// build BDD nodes, which count toward the node limit. Must be a pure function
/// of the set, since verdicts are cached. Errors abort the search.
pub type Viable<'a> = dyn FnMut(&mut Bdd, Id) -> Result<bool> + 'a;

/// Inputs of [`explore`]. Start from [`Options::new`] and set what differs.
pub struct Options<'a> {
    /// Replaces the fixed basis of [`run`].
    pub viable: &'a mut Viable<'a>,
    /// Instructions of the original program. They guide seeds and mutations
    /// but may become illegal. Words outside the ISA are ignored.
    pub program_words: &'a [u32],
    /// Words every candidate must keep legal, such as runtime code that cannot
    /// be rewritten. Each must be legal in the ISA.
    pub required_words: &'a [u32],
    /// Fields that get no pattern genes. List the register operands here to
    /// exclude them from the search. Presets can still mention them.
    pub fixed_fields: &'a [&'a str],
    /// Largest acceptable estimated cost. Cheaper-area designs above it stay in
    /// the front, but at least half of the population is reserved below it.
    pub cap: Option<f64>,
    /// Seed combinations of up to three whole-form presets and report the best
    /// form-only candidate as `form_probe`.
    pub pipeline: bool,
    /// Equal seeds give equal results, whatever the thread count, unless the
    /// search stops at [`Stop::Deadline`] or sets `seeds_truncated`.
    pub seed: u64,
    pub until: Instant,
    /// Stop creating candidates once the BDD holds this many nodes. One
    /// candidate in progress may overshoot.
    pub node_limit: usize,
    pub max_generations: usize,
    /// Generations without a better score, or a smaller area under the cap.
    pub patience: usize,
    pub population: usize,
    pub children: usize,
}
impl<'a> Options<'a> {
    pub fn new(viable: &'a mut Viable<'a>, until: Instant) -> Self {
        Self {
            viable,
            program_words: &[],
            required_words: &[],
            fixed_fields: &[],
            cap: None,
            pipeline: false,
            seed: 42,
            until,
            node_limit: NODE_LIMIT,
            max_generations: 120,
            patience: 24,
            population: 48,
            children: 64,
        }
    }
}

// Archived candidate. `words` counts legal encodings to order equal costs.
struct Member {
    candidate: Candidate,
    genome: Genome,
    words: u64,
    complexity: u32,
}
impl Member {
    // At equal estimates a smaller legal set permits more hardware pruning.
    // Then prefer the simpler policy.
    fn preference(&self) -> (u64, u32) {
        (self.words, self.complexity)
    }
}

// Serial symbolic half of the search: lowers genomes and caches verdicts.
struct Builder<'a, 'b> {
    isa: &'a mut Isa,
    space: Space,
    viable: &'b mut Viable<'b>,
    verdicts: HashMap<Id, bool>,
    rejected: usize,
    seeds_truncated: bool,
    node_limit: usize,
    until: Instant,
}
impl Builder<'_, '_> {
    fn exhausted(&self) -> bool {
        self.isa.b.nodes.len() > self.node_limit || Instant::now() >= self.until
    }
    /// The legal set, if it is nonempty and viable.
    fn admit(&mut self, genome: &Genome) -> Result<Option<Id>> {
        let legal = self.space.legal(&mut self.isa.b, genome);
        if legal == 0 {
            return Ok(None);
        }
        let verdict = match self.verdicts.get(&legal) {
            Some(&verdict) => verdict,
            None => {
                let verdict = (self.viable)(&mut self.isa.b, legal)?;
                self.verdicts.insert(legal, verdict);
                self.rejected += usize::from(!verdict);
                verdict
            }
        };
        Ok(verdict.then_some(legal))
    }
    /// Repair a genome, then return about half of its remaining differences
    /// to a viable ancestor until it becomes viable too.
    fn settle(
        &mut self,
        mut genome: Genome,
        ancestor: &Genome,
        rng: &mut Rng,
    ) -> Result<Option<(Genome, Id)>> {
        for _ in 0..8 {
            self.space.repair(&mut genome);
            if let Some(legal) = self.admit(&genome)? {
                return Ok(Some((genome, legal)));
            }
            if self.exhausted() {
                break;
            }
            genome = self.space.cross(&genome, ancestor, rng)
        }
        Ok(None)
    }
    /// Program minimum with shared patterns, then with per-form patterns. If
    /// either is not viable, close in on it from the full ISA one gene at a
    /// time. This takes at most a quarter of the remaining time and nodes.
    fn program_seeds(&mut self, program: &[u32]) -> Result<Vec<Genome>> {
        let now = Instant::now();
        let until = now + self.until.saturating_duration_since(now) / 4;
        let used = self.isa.b.nodes.len();
        let nodes = used + self.node_limit.saturating_sub(used) / 4;
        let (shared, scoped) = self.space.program_minimum(&self.isa.b, program);
        let mut seeds: Vec<Genome> = vec![];
        for goal in [shared, scoped] {
            if self.admit(&goal)?.is_some() {
                seeds.push(goal);
                continue;
            }
            let start = seeds.pop().unwrap_or_else(|| self.space.full());
            if self.admit(&start)?.is_none() {
                return Ok(vec![]);
            }
            let mut current = start;
            for step in self.space.steps() {
                self.seeds_truncated |= Instant::now() >= until;
                if self.seeds_truncated || self.isa.b.nodes.len() > nodes {
                    break;
                }
                if let Some(next) = self.space.toward(&current, &goal, step)
                    && self.admit(&next)?.is_some()
                {
                    current = next
                }
            }
            seeds.push(current)
        }
        Ok(seeds)
    }
    /// Fixed starting points. Nonviable ones are dropped.
    fn seeds(&mut self, program: &[u32], pipeline: bool) -> Result<Vec<Genome>> {
        let mut pool = vec![self.space.full()];
        pool.extend(self.program_seeds(program)?);
        pool.push(self.space.anchor());
        pool.extend((0..self.space.rule_count()).map(|i| self.space.preset([i])));
        // Stack presets greedily, first those the program never misses.
        let unused = self.space.unused_rules(&self.isa.b, program);
        let mut stack = self.space.preset([]);
        for rules in [unused, (0..self.space.rule_count()).collect()] {
            for rule in rules {
                if self.exhausted() {
                    break;
                }
                let next = self.space.with_rule(&stack, rule);
                if self.admit(&next)?.is_some() {
                    stack = next
                }
            }
            pool.push(stack.clone())
        }
        if pipeline {
            // Whole forms can disconnect large pipeline cones together.
            let mut forms = vec![];
            for rule in self.space.form_rules() {
                let single = self.space.preset([rule]);
                if forms.len() < 12 && !self.exhausted() && self.admit(&single)?.is_some() {
                    forms.push(rule)
                }
            }
            for (i, &a) in forms.iter().enumerate() {
                for (j, &b) in forms.iter().enumerate().skip(i + 1) {
                    pool.push(self.space.preset([a, b]));
                    pool.extend(forms[j + 1..].iter().map(|&c| self.space.preset([a, b, c])));
                }
            }
        }
        Ok(pool)
    }
}

// Merge archive members into a front of mutually nondominated feasible costs.
// Each cost point keeps its preferred restriction.
fn merge_front(front: &mut Vec<usize>, archive: &[Member], added: std::ops::Range<usize>) {
    for i in added {
        let x = &archive[i];
        if !x.candidate.feasible()
            || front.iter().any(|&j| {
                let y = &archive[j];
                y.candidate.dominates(&x.candidate)
                    || y.candidate.costs() == x.candidate.costs()
                        && y.preference() <= x.preference()
            })
        {
            continue;
        }
        front.retain(|&j| {
            let y = &archive[j].candidate;
            !x.candidate.dominates(y) && y.costs() != x.candidate.costs()
        });
        front.push(i)
    }
}

// NSGA-II survivors. Infeasible members breed only while nothing else exists.
// With a cap, half of the slots go to members below it first, so cheap but
// slow designs cannot crowd out the usable ones.
fn survivors(
    archive: &[Member],
    pool: &BTreeSet<usize>,
    cap: Option<f64>,
    limit: usize,
) -> Vec<usize> {
    let best = |keep: &dyn Fn(&Candidate) -> bool, limit| -> Vec<usize> {
        let ids: Vec<_> = pool
            .iter()
            .copied()
            .filter(|&i| keep(&archive[i].candidate))
            .collect();
        let costs: Vec<_> = ids.iter().map(|&i| archive[i].candidate.costs()).collect();
        let complexity: Vec<_> = ids.iter().map(|&i| archive[i].complexity).collect();
        rank(&costs, &complexity, limit)
            .into_iter()
            .map(|i| ids[i])
            .collect()
    };
    let mut selected = vec![];
    if let Some(cap) = cap {
        selected = best(
            &|c| c.feasible() && c.estimated_cycles as f64 <= cap,
            limit.div_ceil(2),
        );
    }
    for i in best(&Candidate::feasible, limit) {
        if selected.len() < limit && !selected.contains(&i) {
            selected.push(i)
        }
    }
    if selected.is_empty() {
        selected = best(&|_| true, limit)
    }
    selected
}

// Product leaders, small designs, and designs near the cap, where one better
// rewrite could decide the result.
fn improvement_targets(archive: &[Member], pop: &[usize], cap: Option<f64>) -> Vec<Id> {
    let mut pool: Vec<_> = pop
        .iter()
        .map(|&i| &archive[i].candidate)
        .filter(|c| c.feasible())
        .collect();
    pool.sort_by(|a, b| a.score().total_cmp(&b.score()));
    let mut ids: Vec<_> = pool.iter().take(5).map(|c| c.legal).collect();
    pool.sort_by(|a, b| a.estimated_area.total_cmp(&b.estimated_area));
    ids.extend(pool.iter().take(3).map(|c| c.legal));
    if let Some(cap) = cap {
        for range in [0. ..=cap, cap.next_up()..=1.25 * cap] {
            ids.extend(
                pool.iter()
                    .filter(|c| range.contains(&(c.estimated_cycles as f64)))
                    .take(2)
                    .map(|c| c.legal),
            )
        }
    }
    ids.sort_unstable();
    ids.dedup();
    ids
}

/// Search arbitrary per-field patterns, form toggles, per-form overrides and
/// the definition's presets. See `docs/design.md` for the genome.
///
/// Seeds are the full ISA, the program minimum, every preset, stacked presets
/// and random genomes. Nonviable children are blended back toward a parent.
/// `estimate_area` and [`Feedback::estimate`] run in parallel on immutable
/// roots. [`Feedback::improve`] runs every fourth generation and reprices the
/// whole archive when it succeeds.
///
/// `Search::front` holds feasible candidates only, ordered by score. Every
/// candidate is viable, keeps `required_words`, and satisfies
/// `isa.restrict(&candidate.policy) == candidate.legal`. The front is empty if
/// no viable candidate was feasible. At least one viable seed is evaluated
/// even when the deadline or node limit has already passed.
pub fn explore(
    isa: &mut Isa,
    options: Options<'_>,
    estimate_area: impl Fn(&Bdd, Id) -> f64 + Sync,
    feedback: &mut impl Feedback,
) -> Result<Search> {
    let Options {
        viable,
        program_words: program,
        cap,
        until,
        ..
    } = options;
    ensure!(
        options.population > 0 && options.children > 0,
        "empty population"
    );
    let space = Space::new(isa, options.fixed_fields, options.required_words)?;
    let full = space.full();
    let (observed, _) = space.program_minimum(&isa.b, program);
    let mut rng = Rng(options.seed.max(1));
    let mut build = Builder {
        isa,
        space,
        viable,
        verdicts: HashMap::new(),
        rejected: 0,
        seeds_truncated: false,
        node_limit: options.node_limit,
        until,
    };
    let mut archive: Vec<Member> = vec![];
    let mut pop: Vec<usize> = vec![];
    let mut front: Vec<usize> = vec![];
    let mut seen = HashSet::new();
    let mut best = [f64::INFINITY; 2];
    let mut stale = 0;
    let mut generations = 0;
    // Each proposal carries the viable ancestor it may fall back to. Fixed
    // seeds have none, because a blended preset would no longer be a preset.
    let mut proposals: Vec<(Genome, Option<Genome>)> = build
        .seeds(program, options.pipeline)?
        .into_iter()
        .map(|genome| (genome, None))
        .collect();
    for _ in 0..options.population {
        proposals.push((build.space.random(&mut rng), Some(full.clone())))
    }
    let stop = loop {
        let mut work = vec![];
        for (genome, ancestor) in proposals.drain(..) {
            if build.exhausted() && !(archive.is_empty() && work.is_empty()) {
                break;
            }
            let built = match ancestor {
                Some(ancestor) => build.settle(genome, &ancestor, &mut rng)?,
                None => build.admit(&genome)?.map(|legal| (genome, legal)),
            };
            let Some((genome, legal)) = built else {
                continue;
            };
            if seen.insert(legal) {
                work.push((legal, genome))
            }
        }
        let start = archive.len();
        let bdd = &build.isa.b;
        let batch: Vec<_> = work
            .into_par_iter()
            .enumerate()
            .map(|(i, (legal, genome))| {
                // Area models can be slow, so test the deadline per candidate.
                if start + i > 0 && Instant::now() >= until {
                    return None;
                }
                let estimated_area = estimate_area(bdd, legal);
                let (estimated_cycles, estimated_words) = feedback.estimate(bdd, legal);
                Some(Member {
                    words: bdd.count(legal),
                    complexity: build.space.complexity(&genome),
                    genome,
                    candidate: Candidate {
                        legal,
                        genes: 0,
                        // Exported for reported candidates only, since export
                        // costs several times more nodes than lowering.
                        policy: Policy::default(),
                        estimated_area,
                        estimated_cycles,
                        estimated_words,
                    },
                })
            })
            .collect();
        archive.extend(batch.into_iter().flatten());
        pop.extend(start..archive.len());
        let mut first = start;
        if generations % 4 == 0 {
            let ids = improvement_targets(&archive, &pop, cap);
            if feedback.improve(bdd, &ids, until) {
                // Old candidates can use a new rewrite too, including ones
                // that were dominated or infeasible before.
                archive.par_iter_mut().for_each(|m| {
                    let c = &mut m.candidate;
                    (c.estimated_cycles, c.estimated_words) = feedback.estimate(bdd, c.legal);
                });
                front.clear();
                first = 0
            }
        }
        merge_front(&mut front, &archive, first..archive.len());
        let score = |i: &usize| archive[*i].candidate.score();
        let capped = |i: &usize| match &archive[*i].candidate {
            c if cap.is_some_and(|cap| c.estimated_cycles as f64 <= cap) => c.estimated_area,
            _ => f64::INFINITY,
        };
        stale += 1;
        let now = [
            front.iter().map(score).fold(f64::INFINITY, f64::min),
            front.iter().map(capped).fold(f64::INFINITY, f64::min),
        ];
        if now[0] < best[0] || now[1] < best[1] {
            stale = 0
        }
        best = now;
        let pool = pop.iter().chain(&front).copied().collect();
        pop = survivors(&archive, &pool, cap, options.population);
        generations += 1;
        if let Some(stop) = finished(
            bdd,
            until,
            options.node_limit,
            pop.is_empty() || stale >= options.patience,
            generations >= options.max_generations,
        ) {
            break stop;
        }
        for _ in 0..options.children {
            let mut parent = || {
                let i = rng.pick(pop.len()).min(rng.pick(pop.len()));
                &archive[pop[i]].genome
            };
            let a = parent();
            let mut b = parent();
            if rng.pick(8) == 0 {
                // Reintroduce program-observed values that selection lost.
                b = &observed
            }
            let mut child = build.space.cross(a, b, &mut rng);
            build.space.mutate(&mut child, &mut rng);
            proposals.push((child, Some(a.clone())))
        }
    };
    let probe = (0..archive.len())
        .filter(|&i| options.pipeline && build.space.forms_only(&archive[i].genome))
        .filter(|&i| {
            let c = &archive[i].candidate;
            c.legal != build.isa.base
                && c.feasible()
                && cap.is_none_or(|cap| c.estimated_cycles as f64 <= cap)
        })
        .min_by(|&a, &b| probe_order(&archive[a].candidate, &archive[b].candidate, cap));
    let mut export = |i: usize| -> Result<Candidate> {
        let Member {
            candidate, genome, ..
        } = &archive[i];
        let policy = build.space.policy(build.isa, genome, candidate.legal)?;
        Ok(Candidate {
            policy,
            ..candidate.clone()
        })
    };
    let form_probe = probe.map(&mut export).transpose()?;
    let mut front: Vec<_> = front.iter().map(|&i| export(i)).collect::<Result<_>>()?;
    front.sort_by(|x, y| {
        x.score()
            .total_cmp(&y.score())
            .then(x.estimated_words.cmp(&y.estimated_words))
    });
    Ok(Search {
        front,
        form_probe,
        evaluated: archive.len(),
        generations,
        rejected: build.rejected,
        seeds_truncated: build.seeds_truncated,
        infeasible: archive.iter().filter(|m| !m.candidate.feasible()).count(),
        stop,
    })
}
