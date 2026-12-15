//! Bounded stochastic superoptimization. Based on Schkufza, Sharma and Aiken,
//! ASPLOS 2013 §§3–4. Architectural decoding, execution and proof live in the adapter.
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proved,
    Refined, // The adapter appended a solver counterexample.
    Unknown,
}
pub trait Problem {
    /// Each legal instruction and the disjoint opcode/operand fields it can
    /// mutate. The first mask is the opcode; the list must not be empty.
    fn vocabulary(&self) -> Vec<(u32, Vec<u32>)>;
    /// Mutation masks for a seed word outside `vocabulary`, in the same layout.
    /// The search may emit the word, so return `None` unless policy allows it.
    fn masks(&self, _word: u32) -> Option<Vec<u32>> {
        None
    }
    /// Zero for every equivalent body. A nonzero error refutes without a proof.
    fn error(&self, body: &[u32]) -> u64;
    /// Must not change during a search. One is taken as the minimum.
    fn cost(&self, body: &[u32]) -> u64;
    /// The engine cannot interrupt a proof. Pass `until` to the solver and
    /// return `Unknown` when it expires.
    fn validate(&mut self, body: &[u32], until: Instant) -> Verdict;
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outcome {
    pub best: Option<Vec<u32>>,
    pub steps: usize,
    pub proofs: usize,
    pub counterexamples: usize,
    pub unknown: usize,
    /// Result for `Options::initial`, if it was checked. `Refined` means that a
    /// probe or the solver refuted it. The walk still starts there.
    pub initial: Option<Verdict>,
}

/// Why a starting body cannot be used. Nothing was searched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedError {
    Empty,
    /// Neither `Problem::vocabulary` nor `Problem::masks` offers this word.
    Unsupported(u32),
}
impl std::fmt::Display for SeedError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "initial body is empty"),
            Self::Unsupported(w) => write!(f, "initial word {w:08x} is outside the vocabulary"),
        }
    }
}
impl std::error::Error for SeedError {}

/// Search settings. `Options::new` gives the behavior of `search`.
#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    /// Maximum body length. A longer `initial` raises it to its own length,
    /// since truncating correct code would change its meaning.
    pub slots: usize,
    pub steps: usize,
    pub seed: u64,
    pub until: Instant,
    /// Start here instead of at a random body. It must be legal, but it is
    /// proved like any other body before it can be returned.
    pub initial: Option<&'a [u32]>,
    /// Return only bodies strictly cheaper than this.
    pub cost_bound: Option<u64>,
    /// After this many proposals without a newly proved body, return to the
    /// cheapest proved body, else `initial`, else a new random body. 0 is never.
    pub restart: usize,
    /// Longest time for one proof, so a hard one cannot use the whole budget.
    pub proof_limit: Option<Duration>,
}
impl Options<'_> {
    pub fn new(slots: usize, steps: usize, seed: u64, until: Instant) -> Self {
        Self {
            slots,
            steps,
            seed,
            until,
            initial: None,
            cost_bound: None,
            restart: 0,
            proof_limit: None,
        }
    }
}

/// Keep an instruction even in an inactive slot. Uniformly replacing both
/// components makes the reverse draw equally likely, including unused slots.
#[derive(Clone, Copy)]
struct Slot {
    index: usize,
    active: bool,
}

/// Equivalence classes for reversible changes. A field move leaves the
/// layout unchanged, so the reverse move samples the very same bucket.
struct Moves {
    buckets: Vec<Vec<usize>>,
    /// Bucket of each field of each pool entry.
    fields: Vec<Vec<usize>>,
}
impl Moves {
    fn new(pool: &[(u32, Vec<u32>)]) -> Self {
        let mut ids = HashMap::new();
        let mut buckets: Vec<Vec<usize>> = vec![];
        let fields = pool
            .iter()
            .enumerate()
            .map(|(i, (w, masks))| {
                masks
                    .iter()
                    .map(|&mask| {
                        let id = *ids
                            .entry((masks.as_slice(), mask, w & !mask))
                            .or_insert_with(|| {
                                buckets.push(vec![]);
                                buckets.len() - 1
                            });
                        buckets[id].push(i);
                        id
                    })
                    .collect()
            })
            .collect();
        Self { buckets, fields }
    }
}

/// Find the pool entries of a starting body. Missing words join the pool before
/// the buckets are built, so moves to and from them stay equally likely.
fn resolve(
    problem: &impl Problem,
    pool: &mut Vec<(u32, Vec<u32>)>,
    body: &[u32],
) -> Result<Vec<usize>, SeedError> {
    if body.is_empty() {
        return Err(SeedError::Empty);
    }
    body.iter()
        .map(|&word| {
            if let Some(i) = pool.iter().position(|(w, _)| *w == word) {
                return Ok(i);
            }
            let masks = problem.masks(word).filter(|m| !m.is_empty());
            pool.push((word, masks.ok_or(SeedError::Unsupported(word))?));
            Ok(pool.len() - 1)
        })
        .collect()
}

fn prove(
    problem: &mut impl Problem,
    body: &[u32],
    options: &Options,
    stats: &mut Outcome,
) -> Verdict {
    let end = options
        .proof_limit
        .and_then(|limit| Instant::now().checked_add(limit))
        .map_or(options.until, |end| end.min(options.until));
    stats.proofs += 1;
    let verdict = problem.validate(body, end);
    match verdict {
        Verdict::Proved => {}
        Verdict::Refined => stats.counterexamples += 1,
        Verdict::Unknown => stats.unknown += 1,
    }
    verdict
}

fn measure(problem: &impl Problem, body: &[u32], optimizing: bool) -> f64 {
    let cost = if optimizing { problem.cost(body) } else { 0 };
    problem.error(body) as f64 + cost as f64
}

/// Search from a random body.
pub fn search(
    problem: &mut impl Problem,
    slots: usize,
    steps: usize,
    seed: u64,
    until: Instant,
) -> Outcome {
    search_with(problem, &Options::new(slots, steps, seed, until))
        .expect("only an initial body can be rejected")
}

/// Search with an optional starting body, cost bound, restarts and proof limit.
///
/// With a proved start the walk begins in STOKE's optimization phase, where
/// cost counts. Otherwise it first looks for any correct body. `best` is always
/// proved, nonempty, made of pool words and under the cost bound. A proved
/// `initial` under the bound is itself a valid `best`.
pub fn search_with(problem: &mut impl Problem, options: &Options) -> Result<Outcome, SeedError> {
    let mut rng = StdRng::seed_from_u64(options.seed);
    let mut pool = problem.vocabulary();
    let mut home = match options.initial {
        Some(body) => Some(resolve(problem, &mut pool, body)?),
        None => None,
    };
    let slots = options.slots.max(home.as_ref().map_or(0, Vec::len));
    let bound = options.cost_bound.unwrap_or(u64::MAX);
    let mut stats = Outcome::default();
    // No body costs less than one, so a bound of one leaves nothing to find.
    if slots == 0 || pool.is_empty() || bound <= 1 {
        return Ok(stats);
    }
    let moves = Moves::new(&pool);
    // Whole-slot proposals use a fair activity bit for symmetric transition
    // probabilities. The initial distribution may favor non-empty sequences.
    // A known body fills the first slots; inactive random words pad the rest.
    let start = |rng: &mut StdRng, home: Option<&Vec<usize>>| -> Vec<Slot> {
        (0..slots)
            .map(|i| match home {
                Some(h) if i < h.len() => Slot {
                    index: h[i],
                    active: true,
                },
                _ => Slot {
                    index: rng.random_range(0..pool.len()),
                    active: home.is_none() && rng.random_bool(0.75),
                },
            })
            .collect()
    };
    let fill = |body: &mut Vec<u32>, seq: &[Slot]| {
        body.clear();
        body.extend(seq.iter().filter(|s| s.active).map(|s| pool[s.index].0));
    };
    let mut current = start(&mut rng, home.as_ref());
    let mut seen = HashSet::new();
    let mut score = f64::INFINITY;
    // Only cheaper bodies are worth a proof. None until a first proved body,
    // of any cost, starts the optimization phase.
    let mut limit = None;
    let mut body = Vec::with_capacity(slots);
    if let Some(initial) = options.initial {
        if Instant::now() >= options.until {
            return Ok(stats);
        }
        seen.insert(initial.to_vec());
        let verdict = if problem.error(initial) == 0 {
            prove(problem, initial, options, &mut stats)
        } else {
            Verdict::Refined
        };
        stats.initial = Some(verdict);
        if verdict == Verdict::Proved {
            let cost = problem.cost(initial);
            if cost < bound {
                stats.best = Some(initial.to_vec());
            }
            if cost <= 1 {
                return Ok(stats);
            }
            limit = Some(cost.min(bound));
        }
        score = measure(problem, initial, limit.is_some());
    }
    let mut stalled = 0;
    for _ in 0..options.steps {
        // Reading the clock is cheap next to one evaluation, and a proof may
        // have used up the time since the last proposal.
        if Instant::now() >= options.until {
            break;
        }
        if options.restart != 0 && stalled == options.restart {
            stalled = 0;
            current = start(&mut rng, home.as_ref());
            score = if home.is_some() {
                fill(&mut body, &current);
                measure(problem, &body, limit.is_some())
            } else {
                f64::INFINITY
            };
        }
        stats.steps += 1;
        stalled += 1;
        // Change `current` in place. At most slots i and j differ, so a
        // rejected proposal is undone by restoring both.
        let i = rng.random_range(0..slots);
        let mut j = i;
        let old = current[i];
        match rng.random_range(0..4) {
            mode @ 0..=1 => {
                let fields = &moves.fields[old.index];
                let field = if mode == 0 || fields.len() == 1 {
                    0
                } else {
                    rng.random_range(1..fields.len())
                };
                let choices = &moves.buckets[fields[field]];
                current[i].index = choices[rng.random_range(0..choices.len())];
            }
            2 => {
                j = rng.random_range(0..slots);
                current.swap(i, j);
            }
            _ => {
                current[i] = Slot {
                    index: rng.random_range(0..pool.len()),
                    active: rng.random(),
                }
            }
        }
        let undo = |current: &mut [Slot]| {
            if j == i {
                current[i] = old;
            } else {
                current.swap(i, j);
            }
        };
        fill(&mut body, &current);
        if body.is_empty() {
            undo(&mut current);
            continue;
        }
        let error = problem.error(&body);
        let cost = problem.cost(&body);
        if error == 0 && limit.is_none_or(|l| cost < l) {
            if seen.contains(&body) {
                undo(&mut current);
                continue;
            }
            seen.insert(body.clone());
            if Instant::now() >= options.until {
                break;
            }
            match prove(problem, &body, options, &mut stats) {
                Verdict::Proved => {
                    if cost < bound {
                        stats.best = Some(body.clone());
                    }
                    if cost <= 1 {
                        break;
                    }
                    // Start the performance phase at a verified solution.
                    limit = Some(cost.min(bound));
                    home = Some(
                        current
                            .iter()
                            .filter(|s| s.active)
                            .map(|s| s.index)
                            .collect(),
                    );
                    score = cost as f64;
                    stalled = 0;
                }
                Verdict::Refined => {
                    // The new probe can change the score of the current body.
                    undo(&mut current);
                    fill(&mut body, &current);
                    if !body.is_empty() {
                        score = measure(problem, &body, limit.is_some());
                    }
                }
                Verdict::Unknown => undo(&mut current),
            }
            continue;
        }
        let candidate = error as f64 + if limit.is_some() { cost as f64 } else { 0. };
        // STOKE Eq. 5 with symmetric proposals. Compare in log space.
        if candidate <= score || rng.random::<f64>().ln() < 0.5 * (score - candidate) {
            score = candidate;
        } else {
            undo(&mut current);
        }
    }
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;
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

    /// Three 3-bit registers, so all 512 states can be checked. Word fields:
    /// operation 6..9, destination 4..6, left 2..4, right register or
    /// immediate 0..2. Only r0 is live out.
    const OP: u32 = 7 << 6;
    const FIELDS: [u32; 4] = [OP, 3 << 4, 3 << 2, 3];
    const ADD: u32 = 0;
    const SUB: u32 = 1;
    const XOR: u32 = 2;
    const AND: u32 = 3;
    const OR: u32 = 4;
    const ADDI: u32 = 5; // Adds the right field plus one.
    const fn ins(op: u32, d: u32, a: u32, b: u32) -> u32 {
        op << 6 | d << 4 | a << 2 | b
    }
    fn run(body: &[u32], state: u32) -> u32 {
        let mut r = [state & 7, state >> 3 & 7, state >> 6 & 7];
        for w in body {
            let a = r[(w >> 2 & 3) as usize];
            let b = if w >> 6 == ADDI {
                (w & 3) + 1
            } else {
                r[(w & 3) as usize]
            };
            r[(w >> 4 & 3) as usize] = match w >> 6 {
                ADD | ADDI => a + b,
                SUB => a + 8 - b,
                XOR => a ^ b,
                AND => a & b,
                OR => a | b,
                _ => unreachable!(),
            } & 7;
        }
        r[0]
    }
    struct Tiny {
        source: Vec<u32>,
        ops: Vec<u32>,
        extra: Vec<u32>,
        probes: Vec<u32>,
        /// Make every proof run until its time limit.
        slow: bool,
        validated: Vec<Vec<u32>>,
        trace: std::cell::Cell<u64>,
    }
    impl Tiny {
        fn new(source: &[u32], ops: &[u32]) -> Self {
            Self {
                source: source.to_vec(),
                ops: ops.to_vec(),
                extra: vec![],
                probes: vec![0, 0o123, 0o777, 0o416, 0o250, 0o365],
                slow: false,
                validated: vec![],
                trace: Default::default(),
            }
        }
        fn equal(&self, body: &[u32]) -> bool {
            (0..512).all(|s| run(body, s) == run(&self.source, s))
        }
        /// Shortest equivalent length by full enumeration.
        fn optimum(&self, max: usize) -> Option<usize> {
            let pool = self.vocabulary();
            let mut bodies = vec![vec![]];
            for n in 1..=max {
                bodies = bodies
                    .iter()
                    .flat_map(|b| pool.iter().map(move |(w, _)| [&b[..], &[*w]].concat()))
                    .collect();
                if bodies.iter().any(|b| self.equal(b)) {
                    return Some(n);
                }
            }
            None
        }
    }
    impl Problem for Tiny {
        fn vocabulary(&self) -> Vec<(u32, Vec<u32>)> {
            let mut pool = vec![];
            for &op in &self.ops {
                for x in 0..36 {
                    let w = ins(op, x / 12, x / 4 % 3, x % 4);
                    if op == ADDI || w & 3 < 3 {
                        pool.push((w, FIELDS.to_vec()));
                    }
                }
            }
            pool
        }
        fn masks(&self, word: u32) -> Option<Vec<u32>> {
            self.extra.contains(&word).then(|| FIELDS.to_vec())
        }
        fn error(&self, body: &[u32]) -> u64 {
            for &w in body {
                let x = (self.trace.get() ^ u64::from(w)).wrapping_mul(0x100000001b3);
                self.trace.set(x.rotate_left(5) + 1);
            }
            self.probes
                .iter()
                .map(|&s| u64::from((run(body, s) ^ run(&self.source, s)).count_ones()))
                .sum()
        }
        fn cost(&self, body: &[u32]) -> u64 {
            body.len() as u64
        }
        fn validate(&mut self, body: &[u32], until: Instant) -> Verdict {
            self.validated.push(body.to_vec());
            if self.slow {
                std::thread::sleep(until.saturating_duration_since(Instant::now()));
                return Verdict::Unknown;
            }
            match (0..512).find(|&s| run(body, s) != run(&self.source, s)) {
                None => Verdict::Proved,
                Some(s) => {
                    self.probes.push(s);
                    Verdict::Refined
                }
            }
        }
    }
    const ALL: [u32; 6] = [ADD, SUB, XOR, AND, OR, ADDI];
    /// r0 = (r0 ^ r1) + r2, plus r2 subtracted, restored and a dead write.
    const PADDED: [u32; 5] = [
        ins(XOR, 1, 0, 1),
        ins(SUB, 0, 1, 2),
        ins(ADD, 0, 0, 2),
        ins(AND, 1, 1, 1),
        ins(ADD, 0, 0, 2),
    ];
    /// r0 = ((r0 ^ r1) + r2) & r1, plus two moves in place and a dead write.
    const MASKED: [u32; 6] = [
        ins(AND, 2, 2, 2),
        ins(XOR, 0, 0, 1),
        ins(OR, 0, 0, 0),
        ins(ADD, 0, 0, 2),
        ins(AND, 0, 0, 1),
        ins(OR, 2, 0, 0),
    ];
    fn later() -> Instant {
        Instant::now() + Duration::from_secs(60)
    }

    #[test]
    fn default_search_is_pinned() {
        // Recorded from the implementation before `search_with`. The trace
        // hashes every evaluated body, so it covers the order of random draws.
        // A new `rand` version may change StdRng and needs new records.
        let golden: [(&[u32], usize, u64, &[u32], [usize; 3], u64); 7] = [
            (
                &PADDED[..2],
                2,
                0,
                &[129, 66],
                [5000, 1, 0],
                0xcf2aeeabf0dcfeb8,
            ),
            (&PADDED[..2], 3, 1, &[], [5000, 0, 0], 0x970e47e1f9df1cc8),
            (&PADDED, 2, 0, &[], [5000, 1, 1], 0xd5c7d4372ea90629),
            (&PADDED, 3, 0, &[145, 6], [5000, 2, 1], 0xb20a47959f5fbbf7),
            (&PADDED, 3, 1, &[148, 6], [5000, 3, 1], 0x5f0394c53892293a),
            (&PADDED, 4, 0, &[129, 2], [5000, 3, 1], 0xf49cc108fb7f5392),
            (&MASKED, 3, 0, &[], [5000, 1, 1], 0x7973f2db0c850fe9),
        ];
        for (source, slots, seed, best, [steps, proofs, refined], trace) in golden {
            let mut p = Tiny::new(source, &ALL);
            let result = search(&mut p, slots, 5000, seed, later());
            let want = Outcome {
                best: (!best.is_empty()).then(|| best.to_vec()),
                steps,
                proofs,
                counterexamples: refined,
                ..Default::default()
            };
            assert_eq!((result, p.trace.get()), (want, trace), "seed {seed}");
        }
    }

    fn seeded<'a>(source: &'a [u32], steps: usize, seed: u64) -> Options<'a> {
        Options {
            initial: Some(source),
            restart: 500,
            ..Options::new(source.len(), steps, seed, later())
        }
    }

    #[test]
    fn shortens_a_redundant_body_deterministically() {
        let optimum = Tiny::new(&PADDED, &ALL).optimum(2).unwrap();
        let run = || {
            let mut p = Tiny::new(&PADDED, &ALL);
            let result = search_with(&mut p, &seeded(&PADDED, 20_000, 7)).unwrap();
            assert_eq!(p.validated[0], PADDED, "the seed is proved first");
            (result, p.trace.get())
        };
        let (result, trace) = run();
        assert_eq!(result.initial, Some(Verdict::Proved));
        let best = result.best.as_ref().unwrap();
        assert_eq!(best.len(), optimum);
        assert!(Tiny::new(&PADDED, &ALL).equal(best));
        assert_eq!(run(), (result, trace));
    }

    #[test]
    fn seed_words_outside_the_vocabulary_need_masks() {
        // Without XOR the source itself is illegal.
        let ops = [ADD, SUB, AND, OR];
        let mut p = Tiny::new(&PADDED, &ops);
        let error = search_with(&mut p, &seeded(&PADDED, 5000, 1)).unwrap_err();
        assert_eq!(error, SeedError::Unsupported(PADDED[0]));
        assert!(p.validated.is_empty());
        assert_eq!(
            search_with(&mut p, &seeded(&[], 5000, 1)),
            Err(SeedError::Empty)
        );
        // Admit one concrete XOR word. No other XOR may appear.
        p.extra = vec![PADDED[0]];
        for seed in 0..8 {
            let result = search_with(&mut p, &seeded(&PADDED, 5000, seed)).unwrap();
            let best = result.best.unwrap();
            assert!(best.len() < PADDED.len() && p.equal(&best));
            for w in p.validated.iter().flatten() {
                assert!(*w == PADDED[0] || ops.contains(&(w >> 6)), "{w:08x}");
            }
        }
    }

    #[test]
    fn extended_pool_has_reversible_moves() {
        let mut p = Tiny::new(&PADDED, &[ADD, SUB]);
        p.extra = vec![PADDED[0]];
        let mut pool = p.vocabulary();
        resolve(&p, &mut pool, &[PADDED[0], PADDED[1], PADDED[0]]).unwrap();
        assert_eq!(pool.len(), 55, "a repeated word joins the pool once");
        let moves = Moves::new(&pool);
        // i reaches j by a field move exactly when j reaches i by the same
        // field and bucket, hence with the same probability.
        for (i, fields) in moves.fields.iter().enumerate() {
            for (f, &bucket) in fields.iter().enumerate() {
                assert!(moves.buckets[bucket].contains(&i));
                for &j in &moves.buckets[bucket] {
                    assert_eq!(moves.fields[j][f], bucket);
                }
            }
        }
        // The added word is connected to the rest through its opcode.
        assert!(moves.buckets[moves.fields[54][0]].len() > 1);
    }

    #[test]
    fn wrong_or_unproved_seed_is_never_returned() {
        // With a single all-zero probe, a one-word body can agree with the
        // source on every probe without being equivalent.
        let mut p = Tiny::new(&PADDED, &ALL);
        p.probes = vec![0];
        let wrong = p
            .vocabulary()
            .iter()
            .map(|&(w, _)| [w])
            .find(|b| p.error(b) == 0 && !p.equal(b))
            .unwrap();
        let options = seeded(&wrong, 0, 1);
        let result = search_with(&mut p, &options).unwrap();
        assert_eq!(result.initial, Some(Verdict::Refined));
        assert_eq!((result.best, result.counterexamples), (None, 1));
        // The counterexample now refutes it without another proof.
        let result = search_with(&mut p, &options).unwrap();
        assert_eq!(result.initial, Some(Verdict::Refined));
        assert_eq!(result.proofs, 0);

        let mut p = Tiny::new(&PADDED, &ALL);
        p.slow = true;
        let options = Options {
            proof_limit: Some(Duration::from_millis(1)),
            ..seeded(&PADDED, 200, 1)
        };
        let result = search_with(&mut p, &options).unwrap();
        assert_eq!(result.initial, Some(Verdict::Unknown));
        assert!(result.best.is_none() && result.unknown > 0);
    }

    #[test]
    fn cost_bound_is_strict() {
        for (bound, found) in [(1, false), (2, false), (3, true)] {
            for initial in [None, Some(&PADDED[..])] {
                let mut p = Tiny::new(&PADDED, &ALL);
                let options = Options {
                    initial,
                    cost_bound: Some(bound),
                    restart: 4000,
                    ..Options::new(3, 40_000, 3, later())
                };
                let best = search_with(&mut p, &options).unwrap().best;
                assert_eq!(best.is_some(), found, "bound {bound} {initial:?}");
                assert!(best.is_none_or(|b| b.len() < bound as usize && p.equal(&b)));
            }
        }
        // A proved seed at the bound is reported but not returned.
        let options = Options {
            cost_bound: Some(5),
            ..seeded(&PADDED, 0, 1)
        };
        let result = search_with(&mut Tiny::new(&PADDED, &ALL), &options).unwrap();
        assert_eq!((result.initial, result.best), (Some(Verdict::Proved), None));
    }

    #[test]
    fn long_seed_raises_the_slot_count() {
        let mut p = Tiny::new(&PADDED, &ALL);
        let options = Options {
            slots: 2,
            ..seeded(&PADDED, 0, 1)
        };
        let result = search_with(&mut p, &options).unwrap();
        assert_eq!(result.best.as_deref(), Some(&PADDED[..]));
    }

    #[test]
    fn deadline_covers_slow_proofs() {
        let run = |proof_limit, ms| {
            let mut p = Tiny::new(&PADDED[..1], &ALL);
            p.slow = true;
            // No probes, so every body asks for a proof.
            p.probes.clear();
            let begin = Instant::now();
            let options = Options {
                proof_limit,
                ..Options::new(3, usize::MAX, 1, begin + Duration::from_millis(ms))
            };
            let result = search_with(&mut p, &options).unwrap();
            assert!(begin.elapsed() >= Duration::from_millis(ms));
            assert!(begin.elapsed() < Duration::from_secs(20));
            assert!(result.best.is_none());
            result
        };
        // One proof takes everything, and no proposal follows it.
        let result = run(None, 30);
        assert_eq!(result.proofs, 1);
        assert!(run(Some(Duration::from_millis(1)), 200).proofs > 1);

        let expired = Options {
            until: Instant::now(),
            ..seeded(&PADDED, 100, 1)
        };
        let result = search_with(&mut Tiny::new(&PADDED, &ALL), &expired).unwrap();
        assert_eq!(result, Outcome::default());
    }

    /// Measurement, not a check:
    /// `cargo test --release -p tailor-core stoke -- --ignored --nocapture`
    #[test]
    #[ignore]
    fn measure_seeded_against_unseeded() {
        const RUNS: u64 = 200;
        for source in [&PADDED[..], &MASKED[..]] {
            let optimum = Tiny::new(source, &ALL).optimum(3).unwrap();
            println!("{} words, optimum {optimum}", source.len());
            for steps in [1000, 5000, 20_000, 100_000] {
                for restart in [0, steps / 5] {
                    let hits = [None, Some(source)].map(|initial| {
                        let [mut exact, mut any] = [0; 2];
                        for seed in 0..RUNS {
                            let options = Options {
                                initial,
                                restart,
                                ..Options::new(source.len(), steps, seed, later())
                            };
                            let mut p = Tiny::new(source, &ALL);
                            let best = search_with(&mut p, &options).unwrap().best;
                            let len = best.map_or(usize::MAX, |b| b.len());
                            exact += u32::from(len == optimum);
                            any += u32::from(len < source.len());
                        }
                        (exact, any)
                    });
                    println!(
                        "steps {steps} restart {restart}: (optimum, shorter) of {RUNS}: unseeded {:?}, seeded {:?}",
                        hits[0], hits[1]
                    );
                }
            }
        }
    }
}
