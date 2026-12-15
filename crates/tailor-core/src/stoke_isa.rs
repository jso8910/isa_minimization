//! Target-neutral STOKE adapter built from the shared ISA specification.
//!
//! The candidate pool comes from the spec's encoding forms, filtered by the
//! target's legality predicate (normally the policy BDD). Test cases run on the
//! strict evaluator, read and write sets come from effect analysis, and proofs
//! use the Z3 equivalence check in `semantic_matching`. A target supplies only
//! what the spec cannot say: live-out registers, the PC convention, the cost
//! of a body and which words it can place. See `docs/stoke-isa.md`.
//!
//! Scope: register-to-register code only. Sources and candidates that access
//! memory, read the PC or write the PC are rejected; [`Unsupported`] names the
//! reason so callers can report it.
use crate::{
    bit::Bit,
    decoded_program::Program,
    effect_analysis::{Accesses, KnownAccesses, analyze_effects},
    evaluator::{Fault, PcConvention, PreparedInstruction, ReadState, State},
    isa_specification::{
        ArchitecturalRegister, DecodeIndex, DecodedInstruction, ISA, InstructionForm, Predicate,
    },
    semantic_matching::{BitWord, Equivalence, Z3EquivalenceManager, bit_mask},
    stoke::{self, Problem, Verdict},
};
use rand::{RngExt, SeedableRng, rngs::StdRng};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap},
    rc::Rc,
    time::{Duration, Instant},
};

/// Which STOKE adapter a target uses.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum)]
pub enum Adapter {
    /// The target's hand-written adapter.
    #[default]
    Native,
    /// This spec-driven adapter.
    Generic,
}

/// Address the probes place the body at. Bodies never read the PC, so the
/// value only feeds the fallthrough update.
const BASE: u128 = 0x1000;
/// Forms whose operand product exceeds this are skipped, not truncated, so
/// the pool never depends on enumeration order.
const FORM_LIMIT: usize = 1 << 16;

/// What a target supplies. Everything else is derived from the `ISA`.
pub struct Binding<'a> {
    /// Registers whose final values must match. Others may be clobbered.
    pub live_out: Vec<ArchitecturalRegister>,
    /// Number of dead registers a candidate may use as temporaries.
    pub scratch: usize,
    pub pc: PcConvention,
    /// Cost of a body of this many words. Must be at least one.
    pub cost: &'a dyn Fn(usize) -> u64,
    /// Words the target can place, normally a policy BDD test.
    pub legal: &'a dyn Fn(u32) -> bool,
}

/// Why a source cannot be searched. Nothing was searched.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unsupported {
    Empty,
    Undecodable(u32),
    /// The target excludes this word from the scope it can rewrite.
    OutOfScope(u32),
    /// Effect analysis could not derive complete access sets.
    UnknownAccesses(u32),
    Memory(u32),
    ProgramCounter(u32),
    /// A register identifier of 128 or more does not fit the write masks.
    WideIdentifier(u32),
    Unprepared(u32),
    /// The source writes no live-out register, so deletion would be correct.
    NoLiveOutput,
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "empty source"),
            Self::Undecodable(w) => write!(f, "{w:08x} does not decode"),
            Self::OutOfScope(w) => write!(f, "{w:08x} is outside the target's scope"),
            Self::UnknownAccesses(w) => write!(f, "{w:08x} has unknown accesses"),
            Self::Memory(w) => write!(f, "{w:08x} accesses memory"),
            Self::ProgramCounter(w) => write!(f, "{w:08x} reads or writes the PC"),
            Self::WideIdentifier(w) => write!(f, "{w:08x} names a register id >= 128"),
            Self::Unprepared(w) => write!(f, "{w:08x} is rejected by the evaluator"),
            Self::NoLiveOutput => write!(f, "source writes no live-out register"),
        }
    }
}

impl std::error::Error for Unsupported {}

/// The ISA plus a cache of admitted words, shared by every search on it.
/// Decoding, effect analysis and preparation dominate pool construction, and
/// the same words recur across problems. The cache never changes a result.
pub struct Context {
    pub isa: ISA,
    words: RefCell<HashMap<u32, Result<Rc<Word>, Unsupported>>>,
}

/// Entries kept before the cache is cleared, to bound memory.
const CACHE_LIMIT: usize = 1 << 17;

impl Context {
    pub fn new(isa: ISA) -> Self {
        Self {
            isa,
            words: RefCell::default(),
        }
    }

    /// Admit the uncached words in parallel. Effect analysis costs about
    /// 100 us per ARM word, so a cold pool of thousands is worth spreading.
    fn prefetch(&self, index: &DecodeIndex, words: &BTreeSet<u32>) {
        use rayon::prelude::*;
        let missing: Vec<u32> = {
            let cache = self.words.borrow();
            words
                .iter()
                .copied()
                .filter(|w| !cache.contains_key(w))
                .collect()
        };
        let isa = &self.isa;
        let admitted: Vec<_> = missing
            .par_iter()
            .map(|&w| (w, admit(isa, index, w)))
            .collect();
        let mut cache = self.words.borrow_mut();
        if cache.len() + admitted.len() > CACHE_LIMIT {
            cache.clear();
        }
        cache.extend(admitted.into_iter().map(|(w, r)| (w, r.map(Rc::new))));
    }

    fn admit(&self, index: &DecodeIndex, word: u32) -> Result<Rc<Word>, Unsupported> {
        if let Some(hit) = self.words.borrow().get(&word) {
            return hit.clone();
        }
        let result = admit(&self.isa, index, word).map(Rc::new);
        let mut cache = self.words.borrow_mut();
        if cache.len() >= CACHE_LIMIT {
            cache.clear();
        }
        cache.insert(word, result.clone());
        result
    }
}

/// One admitted word: its decoding, prepared effects and possible writes.
struct Word {
    decoded: DecodedInstruction,
    prepared: PreparedInstruction,
    reads: u128,
    writes: u128,
}

/// Register-only machine state indexed by identifier. Memory is unmapped, so
/// a stray access is an evaluator error rather than a silent value.
#[derive(Clone)]
struct Regs(Vec<Option<BitWord>>);

impl ReadState for Regs {
    fn read_register(&self, selector: BitWord) -> Result<BitWord, Fault> {
        self.0
            .get(selector.value as usize)
            .copied()
            .flatten()
            .ok_or(Fault::Unmapped)
    }
    fn register_width(&self, selector: BitWord) -> Result<u16, Fault> {
        self.read_register(selector).map(|v| v.width)
    }
    fn read_byte(&self, _: u128) -> Result<u8, Fault> {
        Err(Fault::Unmapped)
    }
    fn check_store(&self, _: u128) -> Result<(), Fault> {
        Err(Fault::Unmapped)
    }
}

impl State for Regs {
    fn write_register(&mut self, selector: BitWord, value: BitWord) {
        self.0[selector.value as usize] = Some(value);
    }
    fn write_byte(&mut self, _: u128, _: u8) {
        unreachable!("check_store refuses every store")
    }
}

fn bits(word: u32) -> [Bit; 32] {
    std::array::from_fn(|i| {
        if word & (1 << (31 - i)) != 0 {
            Bit::High
        } else {
            Bit::Low
        }
    })
}

fn mask_of(registers: &std::collections::HashSet<ArchitecturalRegister>) -> Option<u128> {
    registers.iter().try_fold(0u128, |m, r| {
        (r.identifier < 128).then(|| m | 1 << r.identifier)
    })
}

/// Decode, analyze and prepare one word, or say why it is out of scope.
fn admit(isa: &ISA, index: &DecodeIndex, word: u32) -> Result<Word, Unsupported> {
    let found = index
        .find(&bits(word))
        .ok_or(Unsupported::Undecodable(word))?;
    let decoded = found.decode(&bits(word));
    let accesses = analyze_effects(isa, &found.instruction.effects, &decoded);
    let Accesses::Known(KnownAccesses {
        registers_read,
        registers_possibly_written,
        memory_reads,
        memory_writes,
        may_write_pc,
        ..
    }) = accesses
    else {
        return Err(Unsupported::UnknownAccesses(word));
    };
    if !memory_reads.is_empty() || !memory_writes.is_empty() {
        return Err(Unsupported::Memory(word));
    }
    if may_write_pc || registers_read.contains(&isa.pc) {
        return Err(Unsupported::ProgramCounter(word));
    }
    let reads = mask_of(&registers_read).ok_or(Unsupported::WideIdentifier(word))?;
    let writes = mask_of(&registers_possibly_written).ok_or(Unsupported::WideIdentifier(word))?;
    let prepared =
        PreparedInstruction::new(&decoded, isa).map_err(|_| Unsupported::Unprepared(word))?;
    Ok(Word {
        decoded,
        prepared,
        reads,
        writes,
    })
}

/// Field values that a form's top-level `when` conjunction fixes.
fn fixed_values(predicate: &Predicate, out: &mut HashMap<String, Vec<u128>>) {
    let concrete = |p: &crate::bit::BitPattern| p.bits.iter().all(Bit::is_concrete);
    match predicate {
        Predicate::And(inner) => inner.iter().for_each(|p| fixed_values(p, out)),
        Predicate::FieldEq { field_name, value } if concrete(value) => {
            out.insert(field_name.clone(), vec![value.to_int()]);
        }
        Predicate::FieldIn { field_name, values } if values.iter().all(concrete) => {
            out.insert(
                field_name.clone(),
                values.iter().map(|v| v.to_int()).collect(),
            );
        }
        _ => {}
    }
}

/// Register, constant and selector values offered for each field. Small
/// domains keep the pool finite; the walk explores combinations of them.
struct Domains {
    reads: Vec<ArchitecturalRegister>,
    writes: Vec<ArchitecturalRegister>,
    /// Field values used by the source, by field name.
    source: HashMap<String, BTreeSet<u128>>,
}

impl Domains {
    fn values(&self, form: &InstructionForm, fixed: &HashMap<String, Vec<u128>>) -> Vec<Vec<u128>> {
        form.fields
            .iter()
            .map(|field| {
                let width = field.pattern.len();
                let all = bit_mask(width as u16);
                let Some(name) = &field.name else {
                    return vec![0];
                };
                if let Some(values) = fixed.get(name) {
                    return values.clone();
                }
                let registers = |set: &[ArchitecturalRegister]| {
                    set.iter()
                        .filter(|r| usize::from(r.identifier_width) == width)
                        .map(|r| u128::from(r.identifier))
                        .collect::<BTreeSet<_>>()
                };
                let mut values = if field.is_register_write {
                    registers(&self.writes)
                } else if field.is_register_read {
                    registers(&self.reads)
                } else if field.is_immediate {
                    // Zero, one and all ones, plus the source's own immediates
                    // and their neighbours. Masking keeps them in range. Wider
                    // default sets grew the pool more than they helped.
                    let mut v: BTreeSet<u128> = [0, 1, all].into_iter().collect();
                    for &s in self.source.get(name).into_iter().flatten() {
                        v.extend([
                            s,
                            s.wrapping_add(1),
                            s.wrapping_sub(1),
                            !s,
                            s.wrapping_neg(),
                        ]);
                    }
                    v
                } else if width <= 2 {
                    (0..=all).collect()
                } else {
                    // A wide selector such as a condition code keeps the
                    // source's value; zero stands in when the source lacks it.
                    self.source
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| [0].into_iter().collect())
                };
                values = values.into_iter().map(|v| v & all).collect();
                values.into_iter().collect()
            })
            .collect()
    }
}

/// Encode every combination of field values for a 32-bit form. Fixed bits of
/// the form's patterns override the offered values.
fn encodings(form: &InstructionForm, values: &[Vec<u128>]) -> Vec<u32> {
    let mut words = vec![0u32];
    let mut pos = 0;
    for (field, choices) in form.fields.iter().zip(values) {
        let width = field.pattern.len();
        let shift = 32 - pos - width;
        let (mut fixed_mask, mut fixed_value) = (0u32, 0u32);
        for (i, bit) in field.pattern.bits.iter().enumerate() {
            let flag = 1 << (width - 1 - i);
            match bit {
                Bit::High => (fixed_mask |= flag, fixed_value |= flag),
                Bit::Low => (fixed_mask |= flag, ()),
                _ => ((), ()),
            };
        }
        let parts: BTreeSet<u32> = choices
            .iter()
            .map(|&c| ((c as u32 & !fixed_mask) | fixed_value) << shift)
            .collect();
        words = words
            .iter()
            .flat_map(|w| parts.iter().map(move |p| w | p))
            .collect();
        pos += width;
    }
    words
}

/// Mutation masks: the opcode (every non-operand bit) first, then each
/// register or immediate field. They are disjoint and cover the word.
fn masks(form: &InstructionForm) -> Vec<u32> {
    let mut operands = vec![];
    let mut pos = 0;
    for field in &form.fields {
        let width = field.pattern.len();
        if field.name.is_some()
            && (field.is_register_read || field.is_register_write || field.is_immediate)
        {
            operands.push((((1u64 << width) - 1) as u32) << (32 - pos - width));
        }
        pos += width;
    }
    let opcode = !operands.iter().fold(0, |a, m| a | m);
    std::iter::once(opcode)
        .chain(operands)
        .filter(|&m| m != 0)
        .collect()
}

/// Counts for the report. A skipped form is too large to enumerate.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PoolStats {
    pub words: usize,
    pub skipped_forms: usize,
}

struct Generic<'a> {
    isa: &'a ISA,
    /// Error of each body against the current probes. Cleared whenever a
    /// probe is added; the walk revisits many bodies.
    memo: RefCell<HashMap<Vec<u32>, u64>>,
    source: Vec<u32>,
    binding: &'a Binding<'a>,
    pool: Vec<(u32, Vec<u32>)>,
    words: HashMap<u32, Rc<Word>>,
    /// Live-out registers compared by `error`, as a mask. The PC is excluded:
    /// bodies of different lengths fall through to different addresses.
    observed: u128,
    source_writes: u128,
    probes: Vec<(Regs, Regs)>,
    template: Regs,
}

impl Generic<'_> {
    fn run(&self, body: &[u32], input: &Regs) -> Option<Regs> {
        let mut state = input.clone();
        for w in body {
            self.binding
                .pc
                .step(&self.words.get(w)?.prepared, &mut state)
                .ok()?;
        }
        Some(state)
    }

    /// Hamming error over live outputs, summed over probes.
    fn score(&self, body: &[u32]) -> u64 {
        let writes = body
            .iter()
            .fold(self.source_writes, |m, w| m | self.words[w].writes);
        let compared = writes & self.observed;
        let mut error = 0u64;
        for (input, expected) in &self.probes {
            let Some(actual) = self.run(body, input) else {
                // The evaluator refused the body: never zero, never a proof.
                error += 1 << 32;
                continue;
            };
            let mut mask = compared;
            while mask != 0 {
                let r = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                let (Some(want), Some(got)) = (expected.0[r], actual.0[r]) else {
                    error += 1 << 16;
                    continue;
                };
                let mut diff = (want.value ^ got.value).count_ones();
                // STOKE Eq. 15: a correct value in the wrong register guides
                // the walk but still costs at least one.
                if diff > 1 {
                    for other in actual.0.iter().flatten() {
                        if other.width == want.width {
                            diff = diff.min(1 + (other.value ^ want.value).count_ones());
                        }
                    }
                }
                error += u64::from(diff);
            }
        }
        error
    }

    /// Add a test case. False if the source cannot run on it.
    fn add(&mut self, input: Regs) -> bool {
        let Some(output) = self.run(&self.source, &input) else {
            return false;
        };
        self.probes.push((input, output));
        self.memo.get_mut().clear();
        true
    }

    /// A state with every register set by `value`, PC at `BASE`.
    fn state(&self, mut value: impl FnMut(&ArchitecturalRegister) -> u128) -> Regs {
        let mut regs = self.template.clone();
        for r in &self.isa.registers {
            regs.0[r.identifier as usize] = Some(BitWord::new(value(r), r.width.into()));
        }
        let pc = self.isa.pc;
        regs.0[pc.identifier as usize] = Some(BitWord::new(BASE, pc.width.into()));
        regs
    }
}

impl Problem for Generic<'_> {
    fn vocabulary(&self) -> Vec<(u32, Vec<u32>)> {
        self.pool.clone()
    }

    fn masks(&self, word: u32) -> Option<Vec<u32>> {
        // Only pool words have prepared effects; anything else is refused.
        self.pool
            .iter()
            .find(|(w, _)| *w == word)
            .map(|(_, m)| m.clone())
    }

    fn error(&self, body: &[u32]) -> u64 {
        if let Some(&hit) = self.memo.borrow().get(body) {
            return hit;
        }
        let error = self.score(body);
        self.memo.borrow_mut().insert(body.to_vec(), error);
        error
    }

    fn cost(&self, body: &[u32]) -> u64 {
        (self.binding.cost)(body.len())
    }

    fn validate(&mut self, body: &[u32], until: Instant) -> Verdict {
        let Some(limit) = until.checked_duration_since(Instant::now()) else {
            return Verdict::Unknown;
        };
        let program = |ws: &[u32]| {
            Program::from_instructions(ws.iter().map(|w| self.words[w].decoded.clone()).collect())
        };
        let mut check = Z3EquivalenceManager::from_instructions_with_live_out_registers(
            &program(&self.source),
            &program(body),
            self.isa,
            self.binding.live_out.clone(),
        );
        match check.try_compare(limit) {
            Some(Equivalence::Equal) => Verdict::Proved,
            Some(Equivalence::Unequal(model)) => {
                let sample = self.state(|r| {
                    model
                        .registers
                        .get(&u128::from(r.identifier))
                        .map_or(0, |v| v.value)
                });
                // A model the evaluator rejects cannot refine the probes.
                if self.add(sample) {
                    Verdict::Refined
                } else {
                    Verdict::Unknown
                }
            }
            None => Verdict::Unknown,
        }
    }
}

/// Build the problem: decode the source, derive register roles and the pool.
fn problem<'a>(
    context: &'a Context,
    source: &[u32],
    binding: &'a Binding<'a>,
    seed: u64,
) -> Result<(Generic<'a>, PoolStats), Unsupported> {
    if source.is_empty() {
        return Err(Unsupported::Empty);
    }
    let isa = &context.isa;
    let index = isa.decode_index();
    let mut words = HashMap::new();
    let (mut reads, mut writes) = (0u128, 0u128);
    let mut source_fields: HashMap<String, BTreeSet<u128>> = HashMap::new();
    for &w in source {
        let word = context.admit(&index, w)?;
        reads |= word.reads;
        writes |= word.writes;
        for f in &word.decoded.fields {
            if let Some(name) = &f.name {
                source_fields
                    .entry(name.clone())
                    .or_default()
                    .insert(f.value.to_int());
            }
        }
        words.insert(w, word);
    }
    let live = binding
        .live_out
        .iter()
        .filter(|r| r.identifier < 128)
        .fold(0u128, |m, r| m | 1 << r.identifier);
    if writes & live == 0 {
        return Err(Unsupported::NoLiveOutput);
    }
    let pc = 1u128 << isa.pc.identifier;
    let sp = 1u128 << isa.sp.register.identifier;
    let has = |m: u128, r: &ArchitecturalRegister| r.identifier < 128 && m >> r.identifier & 1 != 0;
    // Temporaries: the highest dead registers that the source does not touch,
    // never the PC or stack pointer. Identifier 0 is left alone because many
    // ISAs hard-wire it.
    let scratch: Vec<ArchitecturalRegister> = isa
        .registers
        .iter()
        .rev()
        .filter(|r| r.identifier != 0 && !has(live | reads | writes | pc | sp, r))
        .take(binding.scratch)
        .copied()
        .collect();
    let scratch_mask = scratch.iter().fold(0u128, |m, r| m | 1 << r.identifier);
    let gpr = |m: u128| -> Vec<ArchitecturalRegister> {
        isa.registers
            .iter()
            .filter(|r| has(m, r) && !has(pc, r))
            .copied()
            .collect()
    };
    // Register 0 is offered as an operand because many ISAs hard-wire it to
    // zero. Words that really read it (per effect analysis) are dropped below
    // unless the source uses it, so an ordinary register 0 adds nothing.
    let zero = isa
        .registers
        .iter()
        .find(|r| r.identifier == 0)
        .map_or(0, |_| 1u128);
    let domains = Domains {
        reads: gpr(reads | writes | scratch_mask | zero),
        writes: gpr(writes | scratch_mask),
        source: source_fields,
    };
    let allowed_writes = writes | scratch_mask;
    let allowed_reads = reads | writes | scratch_mask;
    let mut stats = PoolStats::default();
    let mut candidates = BTreeSet::new();
    for instruction in &isa.instructions {
        for form in &instruction.forms {
            if form.width() != 32 {
                continue;
            }
            let mut fixed = HashMap::new();
            fixed_values(&form.when, &mut fixed);
            let values = domains.values(form, &fixed);
            let size = values
                .iter()
                .try_fold(1usize, |n, v| n.checked_mul(v.len()));
            if size.is_none_or(|n| n > FORM_LIMIT) {
                stats.skipped_forms += 1;
                continue;
            }
            candidates.extend(
                encodings(form, &values)
                    .into_iter()
                    .filter(|&w| (binding.legal)(w)),
            );
        }
    }
    context.prefetch(&index, &candidates);
    let mut pool = BTreeMap::new();
    for w in candidates {
        let Ok(word) = context.admit(&index, w) else {
            continue;
        };
        // Only the source's outputs and dead temporaries may change, and
        // only the source's registers and temporaries are inputs.
        if word.writes & !allowed_writes != 0 || word.reads & !allowed_reads != 0 {
            continue;
        }
        let Some(found) = index.find(&bits(w)) else {
            continue;
        };
        pool.insert(w, masks(found.form));
        words.entry(w).or_insert(word);
    }
    stats.words = pool.len();
    let width = isa
        .registers
        .iter()
        .map(|r| r.identifier)
        .chain([isa.pc.identifier])
        .max()
        .unwrap_or(0) as usize
        + 1;
    let mut generic = Generic {
        isa,
        memo: RefCell::default(),
        source: source.to_vec(),
        binding,
        pool: pool.into_iter().collect(),
        words,
        observed: live & !pc,
        source_writes: writes,
        probes: vec![],
        template: Regs(vec![None; width]),
    };
    // Corner values in every register, then seeded random states.
    let mut rng = StdRng::seed_from_u64(seed);
    for k in [0u128, 1, u128::MAX, 1 << 127] {
        let state = generic.state(|r| if k == 1 << 127 { 1 << (r.width - 1) } else { k });
        generic.add(state);
    }
    for _ in 0..8 {
        let state = generic.state(|_| rng.random::<u128>());
        generic.add(state);
    }
    Ok((generic, stats))
}

/// Search for a cheaper proved replacement of `source`.
///
/// `options.initial` is ignored; the walk starts at a random body. The
/// returned `best` is always proved by Z3 against the binding's live-out set.
pub fn solve(
    context: &Context,
    source: &[u32],
    binding: &Binding,
    options: &stoke::Options,
) -> Result<(stoke::Outcome, PoolStats), Unsupported> {
    let (mut generic, stats) = problem(context, source, binding, options.seed)?;
    let options = stoke::Options {
        initial: None,
        ..*options
    };
    let outcome = stoke::search_with(&mut generic, &options).expect("no initial body");
    Ok((outcome, stats))
}

/// Independently prove `body` equivalent to `source` on `live_out`.
/// Unsupported words, timeouts and counterexamples are all `false`.
pub fn equivalent(
    isa: &ISA,
    source: &[u32],
    body: &[u32],
    live_out: Vec<ArchitecturalRegister>,
    limit: Duration,
) -> bool {
    let index = isa.decode_index();
    let decode = |ws: &[u32]| {
        ws.iter()
            .map(|&w| admit(isa, &index, w).ok().map(|w| w.decoded))
            .collect::<Option<Vec<_>>>()
            .map(Program::from_instructions)
    };
    let (Some(left), Some(right)) = (decode(source), decode(body)) else {
        return false;
    };
    if source.is_empty() || body.is_empty() {
        return false;
    }
    let mut check = Z3EquivalenceManager::from_instructions_with_live_out_registers(
        &left, &right, isa, live_out,
    );
    matches!(check.try_compare(limit), Some(Equivalence::Equal))
}
