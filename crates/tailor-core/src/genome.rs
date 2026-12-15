//! Open-ended policy genome: field patterns and form toggles built from a
//! [`Definition`](crate::isa::Definition).
//!
//! A candidate's legal set is the OR over active forms of the form's encodings
//! AND one allowed pattern per field, minus any enabled preset rules. Fields
//! are shared between forms unless a (form, field) override replaces them.
//! Presets are ordinary genes, so every policy of the preset search stays
//! reachable. See `docs/design.md`.
use crate::{
    bdd::{Bdd, Id},
    isa::{Expr, Isa, Policy},
};
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Fields up to this width carry arbitrary value sets, stored as a 32-bit
/// bitmap. Wider fields carry one pattern of fixed and variable bits.
const SET_WIDTH: usize = 5;

/// Xorshift generator shared by both searches. Equal seeds replay equal streams.
pub(crate) struct Rng(pub(crate) u64);
impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    pub(crate) fn pick(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
    // Low xorshift bits are weak, so single decisions use high ones.
    fn one_in(&mut self, n: u64) -> bool {
        (self.next() >> 32).is_multiple_of(n)
    }
    fn bits(&mut self, width: usize) -> u32 {
        (self.next() >> 32) as u32 & ones(width)
    }
}

fn ones(bits: usize) -> u32 {
    ((1u64 << bits) - 1) as u32
}

/// The nonempty set of values one field may take, in field coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pattern {
    /// Bit `v` is set when value `v` is allowed.
    Values(u32),
    /// Bits under `mask` must equal `value`. The others vary.
    Bits { mask: u32, value: u32 },
}

impl Pattern {
    pub fn any(width: usize) -> Self {
        if width <= SET_WIDTH {
            Self::Values(ones(1 << width))
        } else {
            Self::Bits { mask: 0, value: 0 }
        }
    }
    pub fn only(width: usize, value: u32) -> Self {
        if width <= SET_WIDTH {
            Self::Values(1 << value)
        } else {
            Self::Bits {
                mask: ones(width),
                value,
            }
        }
    }
    pub fn admits(self, x: u32) -> bool {
        match self {
            Self::Values(set) => set >> x & 1 == 1,
            Self::Bits { mask, value } => x & mask == value,
        }
    }
    /// The smallest pattern of the same shape that also admits `x`.
    pub fn widened(self, x: u32) -> Self {
        match self {
            Self::Values(set) => Self::Values(set | 1 << x),
            Self::Bits { mask, value } => {
                let mask = mask & !(value ^ x);
                Self::Bits {
                    mask,
                    value: value & mask,
                }
            }
        }
    }
    /// Remove value `i`, or fix bit `i`, if `goal` does so.
    fn step(self, goal: Self, i: u32) -> Option<Self> {
        match (self, goal) {
            (Self::Values(from), Self::Values(to)) => {
                let drop = from & !to & 1 << i;
                (drop != 0 && from != drop).then_some(Self::Values(from & !drop))
            }
            (Self::Bits { mask, value }, Self::Bits { mask: m, value: v }) => {
                let fix = m & !mask & 1 << i;
                (fix != 0).then_some(Self::Bits {
                    mask: mask | fix,
                    value: value | v & fix,
                })
            }
            _ => None,
        }
    }
    fn random(width: usize, rng: &mut Rng) -> Self {
        if width <= SET_WIDTH {
            let set = rng.bits(1 << width);
            Self::Values(if set == 0 { 1 << rng.bits(width) } else { set })
        } else {
            let mask = rng.bits(width) & rng.bits(width);
            Self::Bits {
                mask,
                value: rng.bits(width) & mask,
            }
        }
    }
    fn mutated(self, width: usize, rng: &mut Rng) -> Self {
        if rng.one_in(8) {
            return Self::any(width);
        }
        match self {
            Self::Values(set) => {
                let next = match rng.pick(3) {
                    0 => set ^ 1 << rng.bits(width),
                    // Remove or add a whole aligned cube, which is what
                    // disconnects decode logic.
                    op => {
                        let mask = rng.bits(width).max(1);
                        let cube = members(width, mask, rng.bits(width) & mask);
                        if op == 1 { set & !cube } else { set | cube }
                    }
                };
                // An empty field would only duplicate the form toggle.
                Self::Values(if next == 0 {
                    1 << rng.bits(width)
                } else {
                    next
                })
            }
            Self::Bits { mask, value } => {
                let bit = 1 << rng.pick(width);
                if mask & bit == 0 {
                    Self::Bits {
                        mask: mask | bit,
                        value: if rng.one_in(2) { value | bit } else { value },
                    }
                } else if rng.one_in(2) {
                    Self::Bits {
                        mask: mask & !bit,
                        value: value & !bit,
                    }
                } else {
                    Self::Bits {
                        mask,
                        value: value ^ bit,
                    }
                }
            }
        }
    }
}

/// Bitmap of the `width`-bit values matching one cube.
fn members(width: usize, mask: u32, value: u32) -> u32 {
    (0..1 << width)
        .filter(|x| x & mask == value)
        .fold(0, |set, x| set | 1 << x)
}

/// Greedy cover of a value bitmap by `(mask, value)` cubes, widest first.
/// Any exact cover is sound. Short ones keep exported policies readable.
fn cover(width: usize, set: u32) -> Vec<(u32, u32)> {
    let mut cubes = vec![];
    for mask in 0..1u32 << width {
        for value in (0..1u32 << width).filter(|v| v & !mask == 0) {
            let cube = members(width, mask, value);
            if cube & !set == 0 {
                cubes.push((cube, mask, value))
            }
        }
    }
    let mut left = set;
    let mut out = vec![];
    while left != 0 {
        // Every single value is a cube, so the maximum always makes progress.
        let &(cube, mask, value) = cubes
            .iter()
            .max_by_key(|(cube, mask, value)| {
                (
                    (cube & left).count_ones(),
                    std::cmp::Reverse((mask.count_ones(), *mask, *value)),
                )
            })
            .expect("a nonempty set has a cover");
        left &= !cube;
        out.push((mask, value))
    }
    out
}

struct Form {
    name: String,
    id: Id,
    fields: Vec<usize>,
}
struct Field {
    name: String,
    bits: Vec<u8>,
}
impl Field {
    fn read(&self, word: u32) -> u32 {
        self.bits
            .iter()
            .enumerate()
            .fold(0, |x, (i, bit)| x | (word >> bit & 1) << i)
    }
}
struct Rule {
    expr: Expr,
    allowed: Id,
}

/// One point of the open-ended search. Indices refer to its [`Space`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Genome {
    forms: Vec<bool>,
    shared: Vec<Pattern>,
    overrides: BTreeMap<(usize, usize), Pattern>,
    rules: BTreeSet<usize>,
}

/// One move of [`Space::toward`]. The last part selects a value or bit, or
/// the whole pattern if absent.
#[derive(Clone, Copy)]
pub(crate) enum Step {
    Form(usize),
    Shared(usize, Option<u32>),
    Override(usize, usize, Option<u32>),
}

/// Genes available for one ISA, with memoized symbolic construction.
/// Roots belong to the `Isa` passed to [`Space::new`].
pub struct Space {
    forms: Vec<Form>,
    fields: Vec<Field>,
    rules: Vec<Rule>,
    anchor: BTreeSet<usize>,
    required: Vec<(usize, Vec<u32>)>,
    // Lookup only. Hash order never reaches a result.
    patterns: HashMap<(usize, Pattern), Id>,
    restricted: HashMap<(usize, Vec<(usize, Pattern)>), Id>,
    covers: HashMap<(usize, u32), Vec<(u32, u32)>>,
}

impl Space {
    /// Build genes for every form, field and preset. `fixed_fields` stay
    /// unrestricted except through presets. `required` words must be legal in
    /// the ISA. Presets that remove one are dropped.
    pub fn new(isa: &mut Isa, fixed_fields: &[&str], required: &[u32]) -> Result<Self> {
        for name in fixed_fields {
            isa.bits(name)?;
        }
        let mut fields: Vec<Field> = vec![];
        let mut forms: Vec<Form> = vec![];
        for i in 0..isa.forms.len() {
            let (name, id) = isa.forms[i].clone();
            // Policies address forms by name, with a trailing * as wildcard.
            ensure!(
                !name.ends_with('*') && forms.iter().all(|form| form.name != name),
                "form {name} cannot be selected by name"
            );
            let mut own = vec![];
            for field in isa.form_fields(i) {
                if fixed_fields.contains(&field) {
                    continue;
                }
                own.push(match fields.iter().position(|f| f.name == field) {
                    Some(index) => index,
                    None => {
                        fields.push(Field {
                            name: field.into(),
                            bits: isa.bits(field)?,
                        });
                        fields.len() - 1
                    }
                });
            }
            forms.push(Form {
                name,
                id,
                fields: own,
            })
        }
        let mut space = Self {
            forms,
            fields,
            rules: vec![],
            anchor: BTreeSet::new(),
            required: vec![],
            patterns: HashMap::new(),
            restricted: HashMap::new(),
            covers: HashMap::new(),
        };
        for &word in required {
            let entry = space
                .decode(&isa.b, word)
                .with_context(|| format!("required word {word:08x} is not in the ISA"))?;
            space.required.push(entry)
        }
        let anchor = isa.def.search.anchor.clone();
        let presets = crate::search::presets(isa)?;
        let first_anchor = presets.len();
        let mut seen: HashMap<Id, usize> = HashMap::new();
        for (i, expr) in presets.into_iter().chain(anchor.exclude).enumerate() {
            let set = isa.expr(&expr)?;
            let excluded = isa.b.and(set, isa.base);
            if excluded == 0 || required.iter().any(|&w| isa.b.test(excluded, w)) {
                continue;
            }
            let index = match seen.get(&excluded) {
                Some(&index) => index,
                None => {
                    space.rules.push(Rule {
                        expr,
                        allowed: isa.b.not(excluded),
                    });
                    seen.insert(excluded, space.rules.len() - 1);
                    space.rules.len() - 1
                }
            };
            if i >= first_anchor {
                space.anchor.insert(index);
            }
        }
        Ok(space)
    }

    /// The form containing `word` and its value for each of that form's fields.
    fn decode(&self, bdd: &Bdd, word: u32) -> Option<(usize, Vec<u32>)> {
        let form = self.forms.iter().position(|f| bdd.test(f.id, word))?;
        let values = self.forms[form]
            .fields
            .iter()
            .map(|&f| self.fields[f].read(word))
            .collect();
        Some((form, values))
    }
    fn any(&self, field: usize) -> Pattern {
        Pattern::any(self.fields[field].bits.len())
    }

    /// The unrestricted ISA.
    pub fn full(&self) -> Genome {
        Genome {
            forms: vec![true; self.forms.len()],
            shared: (0..self.fields.len()).map(|f| self.any(f)).collect(),
            overrides: BTreeMap::new(),
            rules: BTreeSet::new(),
        }
    }
    pub fn rule_count(&self) -> usize {
        self.rules.len()
    }
    /// The full ISA minus a set of preset rules.
    pub fn preset(&self, rules: impl IntoIterator<Item = usize>) -> Genome {
        Genome {
            rules: rules.into_iter().collect(),
            ..self.full()
        }
    }
    /// A genome with one more preset rule enabled.
    pub fn with_rule(&self, genome: &Genome, rule: usize) -> Genome {
        let mut genome = genome.clone();
        genome.rules.insert(rule);
        genome
    }
    /// Rules of the definition's calibration policy.
    pub fn anchor(&self) -> Genome {
        self.preset(self.anchor.iter().copied())
    }
    /// Presets that exclude a whole form or prefix family.
    pub fn form_rules(&self) -> Vec<usize> {
        (0..self.rules.len())
            .filter(|&i| matches!(self.rules[i].expr, Expr::Form { .. }))
            .collect()
    }
    /// Preset rules that exclude none of the program's legal words.
    pub fn unused_rules(&self, bdd: &Bdd, program: &[u32]) -> Vec<usize> {
        (0..self.rules.len())
            .filter(|&i| {
                program
                    .iter()
                    .all(|&w| bdd.test(self.rules[i].allowed, w) || self.decode(bdd, w).is_none())
            })
            .collect()
    }

    /// Forms and field values observed in `program`, plus required words.
    /// Returns the version with shared patterns, then the tighter one that
    /// observes each form separately. Words outside the ISA are ignored.
    /// Fields of unobserved forms stay open, since those forms are inactive.
    pub fn program_minimum(&self, bdd: &Bdd, program: &[u32]) -> (Genome, Genome) {
        let mut forms = vec![false; self.forms.len()];
        let mut shared: Vec<Option<Pattern>> = vec![None; self.fields.len()];
        let mut local: BTreeMap<(usize, usize), Pattern> = BTreeMap::new();
        let words = program.iter().filter_map(|&w| self.decode(bdd, w));
        for (form, values) in words.chain(self.required.iter().cloned()) {
            forms[form] = true;
            for (&field, value) in self.forms[form].fields.iter().zip(values) {
                let first = Pattern::only(self.fields[field].bits.len(), value);
                shared[field] = Some(shared[field].map_or(first, |p| p.widened(value)));
                local
                    .entry((form, field))
                    .and_modify(|p| *p = p.widened(value))
                    .or_insert(first);
            }
        }
        let common = Genome {
            forms,
            shared: shared
                .iter()
                .enumerate()
                .map(|(f, p)| p.unwrap_or_else(|| self.any(f)))
                .collect(),
            overrides: BTreeMap::new(),
            rules: BTreeSet::new(),
        };
        let mut scoped = common.clone();
        for ((form, field), pattern) in local {
            if pattern != common.shared[field] {
                scoped.overrides.insert((form, field), pattern);
            }
        }
        (common, scoped)
    }

    /// Every single-gene move toward a tighter goal, forms first, then shared
    /// fields, then overrides. A whole pattern precedes its individual bits.
    pub(crate) fn steps(&self) -> Vec<Step> {
        let parts = || std::iter::once(None).chain((0..32).map(Some));
        let mut steps: Vec<_> = (0..self.forms.len()).map(Step::Form).collect();
        for field in 0..self.fields.len() {
            steps.extend(parts().map(|part| Step::Shared(field, part)))
        }
        // A form kept only for viability can still take the goal's pattern
        // where the shared one had to stay wide for other forms.
        for (form, entry) in self.forms.iter().enumerate() {
            for &field in &entry.fields {
                steps.extend(parts().map(|part| Step::Override(form, field, part)))
            }
        }
        steps
    }
    /// `current` after one step toward `goal`, or `None` if it changes nothing.
    pub(crate) fn toward(&self, current: &Genome, goal: &Genome, step: Step) -> Option<Genome> {
        let tighten = |from: Pattern, to: Pattern, part: Option<u32>| match part {
            None => (from != to).then_some(to),
            Some(bit) => from.step(to, bit),
        };
        let mut next;
        match step {
            Step::Form(form) => {
                if goal.forms[form] || !current.forms[form] {
                    return None;
                }
                next = current.clone();
                next.forms[form] = false
            }
            Step::Shared(field, part) => {
                let pattern = tighten(current.shared[field], goal.shared[field], part)?;
                next = current.clone();
                next.shared[field] = pattern
            }
            Step::Override(form, field, part) => {
                if !current.forms[form] {
                    return None;
                }
                let target = goal.pattern(form, field);
                let pattern = tighten(current.pattern(form, field), target, part)?;
                next = current.clone();
                next.overrides.insert((form, field), pattern);
            }
        }
        Some(next)
    }

    pub(crate) fn random(&self, rng: &mut Rng) -> Genome {
        let mut genome = self.full();
        // Vary density. Uniform halves rarely leave a programmable machine.
        let density = 2 + rng.pick(7) as u64;
        for active in &mut genome.forms {
            *active = !rng.one_in(density)
        }
        for (field, pattern) in genome.shared.iter_mut().enumerate() {
            if rng.one_in(density) {
                *pattern = Pattern::random(self.fields[field].bits.len(), rng)
            }
        }
        genome
    }

    /// Change one to four genes of any kind.
    pub(crate) fn mutate(&self, genome: &mut Genome, rng: &mut Rng) {
        for _ in 0..=rng.pick(4) {
            let form = rng.pick(self.forms.len());
            match rng.pick(8) {
                0..3 if !self.rules.is_empty() => {
                    let rule = rng.pick(self.rules.len());
                    if !genome.rules.remove(&rule) {
                        genome.rules.insert(rule);
                    }
                }
                3..6 if !self.fields.is_empty() => {
                    let field = rng.pick(self.fields.len());
                    let width = self.fields[field].bits.len();
                    genome.shared[field] = genome.shared[field].mutated(width, rng);
                }
                6 if !self.forms[form].fields.is_empty() => {
                    let fields = &self.forms[form].fields;
                    let field = fields[rng.pick(fields.len())];
                    let width = self.fields[field].bits.len();
                    let next = genome.pattern(form, field).mutated(width, rng);
                    let dropped =
                        rng.one_in(4) && genome.overrides.remove(&(form, field)).is_some();
                    if !dropped {
                        genome.overrides.insert((form, field), next);
                    }
                }
                _ => genome.forms[form] ^= true,
            }
        }
    }

    /// Uniform crossover. Each gene comes from either parent.
    pub(crate) fn cross(&self, a: &Genome, b: &Genome, rng: &mut Rng) -> Genome {
        let mut child = a.clone();
        for (x, &y) in child.forms.iter_mut().zip(&b.forms) {
            if rng.one_in(2) {
                *x = y
            }
        }
        for (x, &y) in child.shared.iter_mut().zip(&b.shared) {
            if rng.one_in(2) {
                *x = y
            }
        }
        let keys: BTreeSet<_> = a.overrides.keys().chain(b.overrides.keys()).collect();
        for &key in keys {
            if a.overrides.get(&key) != b.overrides.get(&key) && rng.one_in(2) {
                match b.overrides.get(&key) {
                    Some(&pattern) => child.overrides.insert(key, pattern),
                    None => child.overrides.remove(&key),
                };
            }
        }
        for &rule in a.rules.symmetric_difference(&b.rules) {
            if rng.one_in(2) && !child.rules.remove(&rule) {
                child.rules.insert(rule);
            }
        }
        child
    }

    /// Minimally widen a genome until every required word is legal. Rules
    /// cannot exclude one because [`Space::new`] drops those that do.
    pub fn repair(&self, genome: &mut Genome) {
        for (form, values) in &self.required {
            genome.forms[*form] = true;
            for (&field, &value) in self.forms[*form].fields.iter().zip(values) {
                let pattern = genome
                    .overrides
                    .get_mut(&(*form, field))
                    .unwrap_or(&mut genome.shared[field]);
                *pattern = pattern.widened(value);
            }
        }
    }

    fn pattern_set(&mut self, bdd: &mut Bdd, field: usize, pattern: Pattern) -> Id {
        if let Some(&id) = self.patterns.get(&(field, pattern)) {
            return id;
        }
        let bits = &self.fields[field].bits;
        let spread = |x: u32| {
            bits.iter()
                .enumerate()
                .fold(0, |word, (i, bit)| word | (x >> i & 1) << bit)
        };
        let id = match pattern {
            Pattern::Bits { mask, value } => bdd.cube(spread(mask), spread(value)),
            Pattern::Values(set) => {
                let all = spread(ones(bits.len()));
                (0..1 << bits.len())
                    .filter(|x| set >> x & 1 == 1)
                    .fold(0, |id, x| {
                        let cube = bdd.cube(all, spread(x));
                        bdd.or(id, cube)
                    })
            }
        };
        self.patterns.insert((field, pattern), id);
        id
    }

    /// The candidate's legal set. May be empty.
    pub fn legal(&mut self, bdd: &mut Bdd, genome: &Genome) -> Id {
        let mut legal = 0;
        for form in (0..self.forms.len()).filter(|&f| genome.forms[f]) {
            let key: Vec<_> = self.forms[form]
                .fields
                .iter()
                .map(|&field| (field, genome.pattern(form, field)))
                .filter(|&(field, pattern)| pattern != self.any(field))
                .collect();
            let key = (form, key);
            let set = match self.restricted.get(&key) {
                Some(&set) => set,
                None => {
                    // Forms are already limited to isa.base.
                    let mut set = self.forms[form].id;
                    for &(field, pattern) in &key.1 {
                        let allowed = self.pattern_set(bdd, field, pattern);
                        set = bdd.and(set, allowed)
                    }
                    self.restricted.insert(key, set);
                    set
                }
            };
            legal = bdd.or(legal, set)
        }
        for &rule in &genome.rules {
            legal = bdd.and(legal, self.rules[rule].allowed)
        }
        legal
    }

    /// Comparisons matching every value that `pattern` forbids.
    fn excluded(&mut self, field: usize, pattern: Pattern) -> Vec<Expr> {
        let Field { name, bits } = &self.fields[field];
        let full = ones(bits.len());
        let cubes = match pattern {
            Pattern::Values(set) => {
                let outside = ones(1 << bits.len()) & !set;
                self.covers
                    .entry((bits.len(), outside))
                    .or_insert_with(|| cover(bits.len(), outside))
                    .clone()
            }
            Pattern::Bits { mask, value } => (0..bits.len())
                .map(|i| 1 << i)
                .filter(|bit| mask & bit != 0)
                .map(|bit| (bit, !value & bit))
                .collect(),
        };
        cubes
            .into_iter()
            .map(|(mask, eq)| Expr::Eq {
                field: name.clone(),
                mask: (mask != full).then_some(mask),
                eq,
            })
            .collect()
    }

    /// Express a genome as exclusions, omitting any without effect. Checks that
    /// [`Isa::restrict`] reproduces `legal`, which must be nonempty.
    pub fn policy(&mut self, isa: &mut Isa, genome: &Genome, legal: Id) -> Result<Policy> {
        let mut rules: Vec<Expr> = vec![];
        for (form, active) in self.forms.iter().zip(&genome.forms) {
            if !active {
                rules.push(Expr::Form {
                    form: form.name.clone(),
                })
            }
        }
        for field in 0..self.fields.len() {
            if genome.shared[field] == self.any(field) {
                continue;
            }
            // An override replaces the shared pattern within its form.
            let any: Vec<_> = genome
                .overrides
                .keys()
                .filter(|(form, f)| *f == field && genome.forms[*form])
                .map(|(form, _)| Expr::Form {
                    form: self.forms[*form].name.clone(),
                })
                .collect();
            for rule in self.excluded(field, genome.shared[field]) {
                rules.push(if any.is_empty() {
                    rule
                } else {
                    Expr::All {
                        all: vec![
                            rule,
                            Expr::Not {
                                not: Box::new(Expr::Any { any: any.clone() }),
                            },
                        ],
                    }
                })
            }
        }
        for (&(form, field), &pattern) in &genome.overrides {
            if !genome.forms[form] {
                continue;
            }
            let scope = Expr::Form {
                form: self.forms[form].name.clone(),
            };
            for rule in self.excluded(field, pattern) {
                rules.push(Expr::All {
                    all: vec![scope.clone(), rule],
                })
            }
        }
        rules.extend(genome.rules.iter().map(|&i| self.rules[i].expr.clone()));
        let mut left = isa.base;
        let mut exclude = vec![];
        for rule in rules {
            let set = isa.expr(&rule)?;
            let keep = isa.b.not(set);
            let next = isa.b.and(left, keep);
            if next != left {
                left = next;
                exclude.push(rule)
            }
        }
        let policy = Policy {
            exclude,
            basis_only: false,
        };
        ensure!(
            left == legal && isa.restrict(&policy)? == legal,
            "genome and exported policy disagree"
        );
        Ok(policy)
    }

    /// Whether the genome only removes whole forms.
    pub fn forms_only(&self, genome: &Genome) -> bool {
        genome.overrides.is_empty()
            && genome
                .shared
                .iter()
                .enumerate()
                .all(|(f, p)| *p == self.any(f))
            && genome
                .rules
                .iter()
                .all(|&i| matches!(self.rules[i].expr, Expr::Form { .. }))
    }
    /// Number of genes that differ from the full ISA.
    pub fn complexity(&self, genome: &Genome) -> u32 {
        let fields = genome
            .shared
            .iter()
            .enumerate()
            .filter(|(f, p)| **p != self.any(*f))
            .count();
        let forms = genome.forms.iter().filter(|x| !**x).count();
        (forms + fields + genome.overrides.len() + genome.rules.len()) as u32
    }
}

impl Genome {
    /// The pattern in force for one field of one form.
    fn pattern(&self, form: usize, field: usize) -> Pattern {
        *self
            .overrides
            .get(&(form, field))
            .unwrap_or(&self.shared[field])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        isa::Definition,
        search::{self, Feedback, Options, Stop},
    };
    use std::time::{Duration, Instant};

    // Four forms selected by bits 7:4, a global `cond`, and presets of every
    // kind: whole forms, field values, single bits and a scoped rule.
    const TOY: &str = r#"{
        "backend": "toy",
        "fields": {"cond": "31:30", "rd": "27:24", "rs": "23:20",
                   "imm": "19:8", "f": "3:0"},
        "forms": [["alu", "000000f0", "00000000", "rd rs f"],
                  ["addi", "000000f0", "00000010", "rd rs imm"],
                  ["load", "000000f0", "00000020", "rd rs imm"],
                  ["mul", "000000f0", "00000030", "rd rs"]],
        "global_fields": ["cond"],
        "exclude": [],
        "search": {"forms": ["mul", "load"],
                   "values": [["f", [1, 2, 3]], ["cond", [3]]],
                   "bits": ["imm"],
                   "scoped_forms": ["addi"],
                   "scoped_rules": [{"field": "rd", "eq": 0}],
                   "anchor": {"exclude": [{"form": "mul"}]}}
    }"#;

    fn toy() -> Isa {
        let def: Definition = serde_json::from_str(TOY).unwrap();
        Isa::from_definition(def, "toy", |_| 0).unwrap()
    }
    fn word(cond: u32, rd: u32, rs: u32, imm: u32, form: u32, f: u32) -> u32 {
        cond << 30 | rd << 24 | rs << 20 | imm << 8 | form << 4 | f
    }
    // alu r1, r2 (f=0); addi r3, r1, 5; mul r1, r2
    fn program() -> Vec<u32> {
        vec![
            word(0, 1, 2, 0, 0, 0),
            word(0, 3, 1, 5, 1, 0),
            word(0, 1, 2, 0, 3, 0),
        ]
    }
    fn genomes(space: &Space, n: usize) -> Vec<Genome> {
        let mut rng = Rng(7);
        (0..n)
            .map(|_| {
                let mut g = space.random(&mut rng);
                space.mutate(&mut g, &mut rng);
                g
            })
            .collect()
    }

    #[test]
    fn presets_are_a_subset_of_the_space() {
        let mut isa = toy();
        let mut space = Space::new(&mut isa, &[], &[]).unwrap();
        let full = space.full();
        assert_eq!(space.legal(&mut isa.b, &full), isa.base);
        let exprs: Vec<_> = space.rules.iter().map(|r| r.expr.clone()).collect();
        assert!(exprs.len() >= 18);
        let mut rng = Rng(3);
        for _ in 0..64 {
            let rules: Vec<_> = (0..exprs.len()).filter(|_| rng.one_in(3)).collect();
            let policy = Policy {
                exclude: rules.iter().map(|&i| exprs[i].clone()).collect(),
                basis_only: false,
            };
            let Ok(expected) = isa.restrict(&policy) else {
                continue;
            };
            let genome = space.preset(rules);
            assert_eq!(space.legal(&mut isa.b, &genome), expected);
        }
    }

    #[test]
    fn policy_round_trips_exactly() {
        let mut isa = toy();
        let mut space = Space::new(&mut isa, &[], &[]).unwrap();
        let mut exported = 0;
        for genome in genomes(&space, 300) {
            let legal = space.legal(&mut isa.b, &genome);
            if legal == 0 {
                continue;
            }
            let policy = space.policy(&mut isa, &genome, legal).unwrap();
            let json = serde_json::to_string(&policy).unwrap();
            let back: Policy = serde_json::from_str(&json).unwrap();
            assert_eq!(isa.restrict(&back).unwrap(), legal, "{json}");
            exported += 1;
        }
        assert!(exported > 200);
    }

    #[test]
    fn repair_keeps_required_words() {
        let mut isa = toy();
        let required = program();
        let mut space = Space::new(&mut isa, &[], &required).unwrap();
        for mut genome in genomes(&space, 200) {
            space.repair(&mut genome);
            let legal = space.legal(&mut isa.b, &genome);
            assert!(required.iter().all(|&w| isa.b.test(legal, w)));
        }
        // A preset that removes a required word is not offered as a gene.
        assert!(space.rules.iter().all(|r| !matches!(
            &r.expr, Expr::Form { form } if form == "mul")));
    }

    #[test]
    fn program_minimum_covers_the_program() {
        let mut isa = toy();
        let mut space = Space::new(&mut isa, &[], &[]).unwrap();
        // The last word lies outside every form and must be ignored.
        let mut words = program();
        words.push(word(0, 0, 0, 0, 4, 0));
        let (shared, scoped) = space.program_minimum(&isa.b, &words);
        let shared = space.legal(&mut isa.b, &shared);
        let scoped = space.legal(&mut isa.b, &scoped);
        for &w in &words[..3] {
            assert!(isa.b.test(scoped, w));
        }
        assert!(isa.b.subset(scoped, shared) && scoped != shared);
        // Values beyond those observed are gone: rd only takes 1 or 3.
        assert!(!isa.b.test(shared, word(0, 2, 2, 0, 0, 0)));
        assert!(!isa.b.test(shared, word(0, 1, 2, 0, 2, 0)));
    }

    // Area is the number of legal words. The program needs its own words.
    struct Count(Vec<u32>);
    impl Feedback for Count {
        fn estimate(&self, bdd: &Bdd, legal: Id) -> (u64, usize) {
            if self.0.iter().all(|&w| bdd.test(legal, w)) {
                (100, self.0.len())
            } else {
                (u64::MAX, 0)
            }
        }
    }
    fn explore(isa: &mut Isa, seed: u64, node_limit: usize) -> search::Search {
        let program = program();
        let mut viable = |_: &mut Bdd, _: Id| Ok(true);
        let mut options = Options::new(&mut viable, Instant::now() + Duration::from_secs(600));
        options.program_words = &program;
        options.required_words = &program[..1];
        options.seed = seed;
        options.node_limit = node_limit;
        options.max_generations = 12;
        options.population = 16;
        options.children = 24;
        search::explore(
            isa,
            options,
            |bdd, legal| bdd.count(legal) as f64,
            &mut Count(program.clone()),
        )
        .unwrap()
    }
    fn summary(search: &search::Search) -> Vec<String> {
        search
            .front
            .iter()
            .map(|c| {
                let policy = serde_json::to_string(&c.policy).unwrap();
                format!(
                    "{} {} {} {policy}",
                    c.legal, c.estimated_area, c.estimated_cycles
                )
            })
            .collect()
    }

    #[test]
    fn explore_is_deterministic_and_filters_infeasible() {
        // Roots are only meaningful in the BDD that built them.
        let mut isa = toy();
        let first = explore(&mut isa, 9, search::NODE_LIMIT);
        let again = explore(&mut toy(), 9, search::NODE_LIMIT);
        assert_eq!(summary(&first), summary(&again));
        assert_eq!(first.evaluated, again.evaluated);
        assert!(!first.front.is_empty() && first.infeasible > 0);
        for c in &first.front {
            assert!(c.feasible());
            assert_eq!(isa.restrict(&c.policy).unwrap(), c.legal);
            assert!(program().iter().all(|&w| isa.b.test(c.legal, w)));
        }
    }

    #[test]
    fn explore_finds_restrictions_presets_cannot_express() {
        let mut isa = toy();
        let result = explore(&mut isa, 5, search::NODE_LIMIT);
        let best = &result.front[0];
        // Every preset keeps alu with rd = 5 and f = 0, because presets never
        // restrict alu destinations. The program never writes r5.
        let planted = word(0, 5, 2, 0, 0, 0);
        let mut space = Space::new(&mut isa, &[], &[]).unwrap();
        let all = space.preset(0..space.rule_count());
        let presets = space.legal(&mut isa.b, &all);
        assert!(isa.b.test(presets, planted));
        assert!(!isa.b.test(best.legal, planted));
        // The exact program minimum is reachable and cheapest.
        let (_, scoped) = space.program_minimum(&isa.b, &program());
        assert_eq!(best.legal, space.legal(&mut isa.b, &scoped));
    }

    #[test]
    fn explore_respects_the_node_limit() {
        let mut isa = toy();
        let limit = isa.b.nodes.len() + 50;
        let result = explore(&mut isa, 1, limit);
        assert_eq!(result.stop, Stop::Nodes);
        assert_eq!(result.generations, 1);
        assert!(result.evaluated >= 1);
    }

    #[test]
    fn rejected_candidates_never_reach_the_front() {
        let mut isa = toy();
        let program = program();
        // Refuse any set that drops a load encoding.
        let load = isa
            .expr(&Expr::Form {
                form: "load".into(),
            })
            .unwrap();
        let mut viable = |bdd: &mut Bdd, legal: Id| Ok(bdd.subset(load, legal));
        let mut options = Options::new(&mut viable, Instant::now() + Duration::from_secs(600));
        options.program_words = &program;
        options.max_generations = 8;
        let result = search::explore(
            &mut isa,
            options,
            |bdd, legal| bdd.count(legal) as f64,
            &mut Count(program.clone()),
        )
        .unwrap();
        assert!(result.rejected > 0 && !result.front.is_empty());
        for c in &result.front {
            assert!(isa.b.subset(load, c.legal));
        }
    }

    // Throughput of genome lowering and export on a real definition.
    // Run with `cargo test -p tailor-core --release -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn measure_arm_throughput() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../isa/arm.json");
        let def: Definition = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let mut isa = Isa::with_implicit_fields(def, "arm7tdmi-arm", &["cond"], |_| 0).unwrap();
        let start = isa.b.nodes.len();
        let mut space = Space::new(&mut isa, &[], &[]).unwrap();
        let (n, clock) = (2000, Instant::now());
        let all = genomes(&space, n);
        let legal: Vec<_> = all.iter().map(|g| space.legal(&mut isa.b, g)).collect();
        let (lowered, lowering) = (isa.b.nodes.len(), clock.elapsed().as_secs_f64());
        let mut exported = 0;
        for (genome, &legal) in all.iter().zip(&legal) {
            if legal != 0 {
                space.policy(&mut isa, genome, legal).unwrap();
                exported += 1;
            }
        }
        let seconds = clock.elapsed().as_secs_f64();
        println!(
            "arm: {} forms, {} fields, {} rules; {n} genomes lowered in {lowering:.2}s \
             ({:.0}/s), {exported} exported, {seconds:.2}s total ({:.0}/s); \
             nodes {start} -> {lowered} after lowering -> {} after export",
            space.forms.len(),
            space.fields.len(),
            space.rule_count(),
            n as f64 / lowering,
            n as f64 / seconds,
            isa.b.nodes.len()
        );
    }
    // Candidate throughput of `explore` with a trivial cost model.
    fn measure_explore(name: &str, isa: &mut Isa) {
        use crate::search;
        struct Flat;
        impl search::Feedback for Flat {
            fn estimate(&self, _: &Bdd, _: Id) -> (u64, usize) {
                (100, 1)
            }
        }
        let start = isa.b.nodes.len();
        let clock = std::time::Instant::now();
        let mut viable = |_: &mut Bdd, _: Id| Ok(true);
        let mut options =
            search::Options::new(&mut viable, clock + std::time::Duration::from_secs(120));
        options.max_generations = 20;
        options.patience = 20;
        let result = search::explore(
            isa,
            options,
            |bdd, legal| bdd.count(legal) as f64,
            &mut Flat,
        )
        .unwrap();
        let seconds = clock.elapsed().as_secs_f64();
        println!(
            "{name} explore: {} candidates in {} generations, {seconds:.2}s ({:.0}/s), \
             stop {:?}, nodes {start} -> {}, front {}",
            result.evaluated,
            result.generations,
            result.evaluated as f64 / seconds,
            result.stop,
            isa.b.nodes.len(),
            result.front.len()
        );
    }

    #[test]
    #[ignore]
    fn measure_arm_explore() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../isa/arm.json");
        let def: Definition = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let mut isa = Isa::with_implicit_fields(def, "arm7tdmi-arm", &["cond"], |_| 0).unwrap();
        measure_explore("arm", &mut isa);
    }
}
