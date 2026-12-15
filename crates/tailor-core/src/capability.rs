//! Derives whether a legal encoding set supports general-purpose lowering.
//!
//! A target lists the abilities its lowering needs and [`Rule`]s that provide
//! them. [`RuleSet::solve`] returns the rules a legal set supports, or explains
//! what is missing. Any combination of rules may provide the required abilities,
//! so no encoding is mandatory unless every alternative uses it.
//!
//! # Soundness
//!
//! The solver proves that every chosen rule's encodings are legal and that its
//! prerequisites were derived first. It knows nothing about instruction
//! semantics. A derivation justifies lowering only if all of these hold:
//!
//! - Every rule describes an emitter path that exists, and the emitter follows
//!   the rule the derivation chose.
//! - A rule's encoding sets contain every word that path can emit itself: all
//!   registers it may allocate and all immediates, not a sample word. Words
//!   emitted through another capability belong to that capability's rules.
//! - `needs` lists every other capability the path uses, including those used
//!   only to spill registers or materialize an offset.
//! - A path that expands a capability uses no more scratch registers than its
//!   callers leave available. The solver does not model register pressure.
//!
//! A static legality check of the emitted program is still required.

use crate::bdd::{Bdd, Id, Node};
use serde::Serialize;
use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
    fmt,
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize)]
pub enum Width {
    Byte,
    Half,
    Word,
}

/// Something the emitter can do with any register it may allocate.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize)]
pub enum Capability {
    /// Put any word in a register.
    Constant,
    Move,
    Add,
    Subtract,
    Not,
    And,
    Or,
    Xor,
    ShiftLeft,
    ShiftRightLogical,
    ShiftRightArithmetic,
    /// Zero-extending load from an address held in a register.
    LoadComputed(Width),
    /// Sign-extending load from an address held in a register.
    LoadComputedSigned(Width),
    /// Store to an address held in a register.
    StoreComputed(Width),
    /// Load from an address fixed by the instruction, such as a PC-relative
    /// literal. This can supply constants but cannot follow a pointer.
    LoadFixed(Width),
    /// Store to an address fixed by the instruction. This cannot follow a
    /// pointer, so it must never stand in for [`Capability::StoreComputed`].
    StoreFixed(Width),
    /// Branch depending on whether a register is zero.
    BranchIfZero,
    /// Jump to a destination known when the code is emitted.
    Jump,
    /// Jump to an address held in a register.
    JumpComputed,
    /// An ability specific to one target, such as a flag test or trap.
    Target(&'static str),
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Target(name) => f.write_str(name),
            other => write!(f, "{other:?}"),
        }
    }
}

/// Encodings a rule may emit. All of them must be legal.
#[derive(Clone, Debug)]
pub struct Encodings {
    pub name: String,
    pub set: Id,
}

/// One emitter path that provides `yields`.
#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    pub yields: Capability,
    /// Cost of the words this path emits itself. It must be positive.
    pub cost: u32,
    /// Other capabilities the path uses. Each entry adds that capability's
    /// cost, so repeat an entry to charge for repeated use.
    pub needs: Vec<Capability>,
    pub encodings: Vec<Encodings>,
}

impl Rule {
    pub fn new(name: impl Into<String>, yields: Capability, cost: u32) -> Self {
        Self {
            name: name.into(),
            yields,
            cost,
            needs: vec![],
            encodings: vec![],
        }
    }

    pub fn needs(mut self, needs: impl IntoIterator<Item = Capability>) -> Self {
        self.needs.extend(needs);
        self
    }

    /// Require every word in `set`.
    pub fn emits(mut self, name: impl Into<String>, set: Id) -> Self {
        self.encodings.push(Encodings {
            name: name.into(),
            set,
        });
        self
    }
}

/// A rule set that would make the check meaningless.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum RuleError {
    #[error("no required capabilities, so every machine would be accepted")]
    NothingRequired,
    #[error("rule {0} has zero cost")]
    ZeroCost(String),
    #[error("rule {0} has neither encodings nor needs, so it holds on every machine")]
    Unconditional(String),
    #[error("rule {rule} has an empty encoding set {encodings}, which any machine contains")]
    EmptyEncodings { rule: String, encodings: String },
}

/// The chosen way to provide one capability.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Step {
    pub capability: Capability,
    /// Index into [`RuleSet::rules`].
    pub rule: usize,
    /// The rule's cost plus the cost of everything it needs.
    pub total_cost: u64,
}

/// Every derivable capability, required or not. Each step needs only
/// capabilities from earlier steps, so expansion always terminates.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Derivation {
    pub steps: Vec<Step>,
}

impl Derivation {
    pub fn get(&self, capability: Capability) -> Option<&Step> {
        self.steps.iter().find(|s| s.capability == capability)
    }
}

/// Why one rule could not be used.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Blocked {
    pub rule: String,
    pub needs: Vec<Capability>,
    /// Encoding sets that are not fully legal, each with its lowest
    /// forbidden word.
    pub encodings: Vec<(String, u32)>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Missing {
    pub capability: Capability,
    /// False for a prerequisite listed only to explain another entry.
    pub required: bool,
    /// One entry per rule that yields this capability.
    pub blocked: Vec<Blocked>,
}

/// Missing required capabilities in their declared order, followed by the
/// missing prerequisites that block them.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Incomplete {
    pub missing: Vec<Missing>,
}

impl fmt::Display for Incomplete {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "the legal encodings do not support general lowering")?;
        for m in &self.missing {
            let kind = if m.required { "missing" } else { "unavailable" };
            write!(f, "\n{kind} {}", m.capability)?;
            if m.blocked.is_empty() {
                write!(f, ": no rule provides it")?;
            }
            for b in &m.blocked {
                write!(f, "\n  {}:", b.rule)?;
                let needs = b.needs.iter().map(|c| format!("needs {c}"));
                let words = b
                    .encodings
                    .iter()
                    .map(|(name, word)| format!("{name} forbids {word:#010x}"));
                for (i, reason) in needs.chain(words).enumerate() {
                    write!(f, "{} {reason}", if i == 0 { "" } else { "," })?;
                }
            }
        }
        Ok(())
    }
}

impl std::error::Error for Incomplete {}

/// Finds words outside one legal set without modifying the BDD. Pairs already
/// proved to be subsets are remembered across queries, which keeps each walk
/// polynomial and lets rules with similar encodings share work.
struct Coverage<'a> {
    b: &'a Bdd,
    legal: Id,
    proved: HashSet<(Id, Id)>,
}

impl<'a> Coverage<'a> {
    fn new(b: &'a Bdd, legal: Id) -> Self {
        Self {
            b,
            legal,
            proved: HashSet::new(),
        }
    }

    /// The lowest word in `set` that is not legal.
    fn outside(&mut self, set: Id) -> Option<u32> {
        self.walk(set, self.legal)
    }

    fn walk(&mut self, set: Id, legal: Id) -> Option<u32> {
        if set == 0 || legal == 1 || set == legal {
            return None;
        }
        // Both are terminals. Any skipped bits are free, so leave them zero.
        if set == 1 && legal == 0 {
            return Some(0);
        }
        if self.proved.contains(&(set, legal)) {
            return None;
        }
        let Node(i, set_lo, set_hi) = self.b.nodes[set as usize];
        let Node(j, legal_lo, legal_hi) = self.b.nodes[legal as usize];
        // Split on the higher bit. A diagram that skips it is unchanged.
        let top = i.max(j);
        let (set_lo, set_hi) = if i == top {
            (set_lo, set_hi)
        } else {
            (set, set)
        };
        let (legal_lo, legal_hi) = if j == top {
            (legal_lo, legal_hi)
        } else {
            (legal, legal)
        };
        if let Some(word) = self.walk(set_lo, legal_lo) {
            return Some(word);
        }
        if let Some(word) = self.walk(set_hi, legal_hi) {
            return Some(word | 1 << (top - 1));
        }
        self.proved.insert((set, legal));
        None
    }
}

/// Whether every word in `set` is also in `legal`.
pub fn is_subset(b: &Bdd, set: Id, legal: Id) -> bool {
    Coverage::new(b, legal).outside(set).is_none()
}

/// Validated rules, indexed once and shared by all candidates.
#[derive(Clone, Debug)]
pub struct RuleSet {
    rules: Vec<Rule>,
    capabilities: Vec<Capability>,
    required: Vec<usize>,
    /// Capability yielded and needed by each rule.
    yields: Vec<usize>,
    needs: Vec<Vec<usize>>,
    /// Rules that need each capability, once per use.
    users: Vec<Vec<usize>>,
}

impl RuleSet {
    pub fn new(
        required: impl IntoIterator<Item = Capability>,
        rules: Vec<Rule>,
    ) -> Result<Self, RuleError> {
        let mut capabilities = Vec::new();
        let mut known = HashMap::new();
        let mut index = |c: Capability| {
            *known.entry(c).or_insert_with(|| {
                capabilities.push(c);
                capabilities.len() - 1
            })
        };
        // Registering these first keeps them in declared order.
        let mut required: Vec<_> = required.into_iter().map(&mut index).collect();
        let mut listed = HashSet::new();
        required.retain(|&c| listed.insert(c));
        if required.is_empty() {
            return Err(RuleError::NothingRequired);
        }
        let mut yields = Vec::new();
        let mut needs = Vec::new();
        for rule in &rules {
            if rule.cost == 0 {
                return Err(RuleError::ZeroCost(rule.name.clone()));
            }
            if rule.needs.is_empty() && rule.encodings.is_empty() {
                return Err(RuleError::Unconditional(rule.name.clone()));
            }
            if let Some(e) = rule.encodings.iter().find(|e| e.set == 0) {
                return Err(RuleError::EmptyEncodings {
                    rule: rule.name.clone(),
                    encodings: e.name.clone(),
                });
            }
            yields.push(index(rule.yields));
            needs.push(rule.needs.iter().map(|&c| index(c)).collect::<Vec<_>>());
        }
        let mut users = vec![Vec::new(); capabilities.len()];
        for (rule, needs) in needs.iter().enumerate() {
            for &c in needs {
                users[c].push(rule);
            }
        }
        Ok(Self {
            rules,
            capabilities,
            required,
            yields,
            needs,
            users,
        })
    }

    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }

    /// Derive all capabilities available under `legal`.
    ///
    /// The encoding sets and `legal` must come from `b` or from the BDD that
    /// `b` was cloned from. IDs are append-only, so they stay valid in clones.
    ///
    /// Each capability gets the rule with the lowest total cost. Declaration
    /// order breaks ties. Capabilities settle in increasing total cost, as in
    /// Dijkstra's algorithm, and a rule becomes usable only when everything it
    /// needs has settled. Cyclic rules therefore cannot justify each other.
    /// A larger legal set enables a superset of the rules, so it never loses a
    /// capability, although it can change which rule is cheapest.
    pub fn solve(&self, b: &Bdd, legal: Id) -> Result<Derivation, Incomplete> {
        let mut coverage = Coverage::new(b, legal);
        let mut total: Vec<Option<u64>> = vec![None; self.capabilities.len()];
        let mut waiting: Vec<usize> = self.needs.iter().map(Vec::len).collect();
        let mut ready = BinaryHeap::new();
        let mut steps = Vec::new();

        let mut enable = |rule: usize, total: &[Option<u64>], ready: &mut BinaryHeap<_>| {
            let r = &self.rules[rule];
            // A settled capability already has its cheapest rule.
            if total[self.yields[rule]].is_none()
                && r.encodings
                    .iter()
                    .all(|e| coverage.outside(e.set).is_none())
            {
                let cost = self.needs[rule]
                    .iter()
                    .filter_map(|&c| total[c])
                    .fold(u64::from(r.cost), u64::saturating_add);
                ready.push(Reverse((cost, rule)));
            }
        };
        for rule in 0..self.rules.len() {
            if waiting[rule] == 0 {
                enable(rule, &total, &mut ready);
            }
        }
        // Costs are positive, so every rule that ties for a capability is in
        // the queue before the first of them is taken. The rule index then
        // decides the tie. Saturated totals can break that order but not the
        // dependency order.
        while let Some(Reverse((cost, rule))) = ready.pop() {
            let c = self.yields[rule];
            if total[c].is_some() {
                continue;
            }
            total[c] = Some(cost);
            steps.push(Step {
                capability: self.capabilities[c],
                rule,
                total_cost: cost,
            });
            for &user in &self.users[c] {
                waiting[user] -= 1;
                if waiting[user] == 0 {
                    enable(user, &total, &mut ready);
                }
            }
        }
        if self.required.iter().all(|&c| total[c].is_some()) {
            return Ok(Derivation { steps });
        }
        Err(self.explain(&mut coverage, &total))
    }

    fn explain(&self, coverage: &mut Coverage, total: &[Option<u64>]) -> Incomplete {
        let mut queue: Vec<usize> = self
            .required
            .iter()
            .copied()
            .filter(|&c| total[c].is_none())
            .collect();
        let required = queue.len();
        let mut listed: HashSet<usize> = queue.iter().copied().collect();
        let mut missing = Vec::new();
        while let Some(&c) = queue.get(missing.len()) {
            let mut blocked = Vec::new();
            for (i, rule) in self.rules.iter().enumerate() {
                if self.yields[i] != c {
                    continue;
                }
                let mut needs = Vec::new();
                for &need in &self.needs[i] {
                    let name = self.capabilities[need];
                    if total[need].is_none() && !needs.contains(&name) {
                        needs.push(name);
                        if listed.insert(need) {
                            queue.push(need);
                        }
                    }
                }
                let encodings = rule
                    .encodings
                    .iter()
                    .filter_map(|e| Some((e.name.clone(), coverage.outside(e.set)?)))
                    .collect();
                blocked.push(Blocked {
                    rule: rule.name.clone(),
                    needs,
                    encodings,
                });
            }
            missing.push(Missing {
                capability: self.capabilities[c],
                required: missing.len() < required,
                blocked,
            });
        }
        Incomplete { missing }
    }
}

#[cfg(test)]
mod tests {
    use super::{Capability::*, Width::*, *};
    use rand::{RngExt, SeedableRng, rngs::StdRng};

    fn union(b: &mut Bdd, sets: &[Id]) -> Id {
        sets.iter().fold(0, |all, &s| b.or(all, s))
    }

    /// A cube whose named register fields are limited to `0..=last`.
    fn regs(b: &mut Bdd, mask: u32, value: u32, fields: &[(u8, u8)], last: u32) -> Id {
        let mut set = b.cube(mask, value);
        for &(shift, width) in fields {
            let field = (1 << width) - 1;
            let mut allowed = 0;
            for r in 0..=last {
                let r = b.cube(field << shift, r << shift);
                allowed = b.or(allowed, r);
            }
            set = b.and(set, allowed);
        }
        set
    }

    fn chosen<'a>(rules: &'a RuleSet, d: &Derivation, c: Capability) -> &'a str {
        &rules.rules()[d.get(c).unwrap().rule].name
    }

    /// Each step must use only legal words and earlier steps.
    fn check(rules: &RuleSet, b: &Bdd, legal: Id, d: &Derivation) {
        let mut earlier = HashMap::new();
        for step in &d.steps {
            let rule = &rules.rules()[step.rule];
            assert_eq!(rule.yields, step.capability);
            let cost = rule.needs.iter().map(|c| earlier[c]).sum::<u64>();
            assert_eq!(step.total_cost, cost + u64::from(rule.cost));
            for e in &rule.encodings {
                assert!(is_subset(b, e.set, legal), "{}", e.name);
            }
            assert!(earlier.insert(step.capability, step.total_cost).is_none());
        }
    }

    // Whole ARM forms, with condition AL. The toy emitter allocates r0-r12.
    const ARM_STR_PC: (u32, u32) = (0xff7f0000, 0xe50f0000);
    const ARM_STR_IMM: (u32, u32) = (0xff700000, 0xe5000000);
    const ARM_STR_REG: (u32, u32) = (0xff700010, 0xe7000000);
    const ARM_OTHER: &[(u32, u32)] = &[
        (0xfff00000, 0xe3a00000), // mov rd,#imm
        (0xfff00000, 0xe3800000), // orr rd,rn,#imm
        (0xfff00010, 0xe0800000), // add rd,rn,rm
        (0xfff00010, 0xe0000000), // and rd,rn,rm
        (0xfff00010, 0xe1e00000), // mvn rd,rm
        (0xfff00000, 0xe5900000), // ldr rd,[rn,#imm]
        (0xfff00000, 0xe3500000), // cmp rn,#imm
        (0xff000000, 0x0a000000), // beq
        (0xff000000, 0xea000000), // b
        (0xfffffff0, 0xe1a0f000), // mov pc,rm
    ];

    fn arm(b: &mut Bdd) -> RuleSet {
        const RD: (u8, u8) = (12, 4);
        const RN: (u8, u8) = (16, 4);
        const RM: (u8, u8) = (0, 4);
        let mut form = |mask, value, fields: &[(u8, u8)]| regs(b, mask, value, fields, 12);
        let mov = form(0xffff0f00, 0xe3a00000, &[RD]);
        // Bytes 1-3 of a constant use rotations 12, 8 and 4.
        let parts = [0xc00, 0x800, 0x400].map(|r| form(0xfff00f00, 0xe3800000 | r, &[RD, RN]));
        let add = form(0xfff00ff0, 0xe0800000, &[RD, RN, RM]);
        let sub = form(0xfff00ff0, 0xe0400000, &[RD, RN, RM]);
        let and = form(0xfff00ff0, 0xe0000000, &[RD, RN, RM]);
        let mvn = form(0xffff0ff0, 0xe1e00000, &[RD, RM]);
        let ldr = form(0xfff00fff, 0xe5900000, &[RD, RN]);
        let str_imm = form(0xfff00fff, 0xe5800000, &[RD, RN]);
        let str_reg = form(0xfff00ff0, 0xe7800000, &[RD, RN, RM]);
        let str_pc = form(0xffff0000, 0xe58f0000, &[RD]);
        let cmp = form(0xfff0ffff, 0xe3500000, &[RN]);
        let beq = form(0xff000000, 0x0a000000, &[]);
        let jump = form(0xff000000, 0xea000000, &[]);
        let mov_pc = form(0xfffffff0, 0xe1a0f000, &[RM]);
        let mut constant = Rule::new("mov/orr bytes", Constant, 4).emits("mov", mov);
        for part in parts {
            constant = constant.emits("orr", part);
        }
        RuleSet::new(
            [
                Constant,
                Add,
                And,
                Not,
                LoadComputed(Word),
                StoreComputed(Word),
                BranchIfZero,
                Jump,
                JumpComputed,
            ],
            vec![
                constant,
                Rule::new("add", Add, 1).emits("add", add),
                // Two temporaries: -1 - rm, then rn - that - 1.
                Rule::new("add from sub", Add, 2)
                    .needs([Constant, Constant])
                    .emits("sub", sub),
                Rule::new("and", And, 1).emits("and", and),
                Rule::new("mvn", Not, 1).emits("mvn", mvn),
                Rule::new("ldr [rn,#0]", LoadComputed(Word), 1).emits("ldr", ldr),
                Rule::new("str [pc,#imm]", StoreFixed(Word), 1).emits("str pc", str_pc),
                Rule::new("str [rn,#0]", StoreComputed(Word), 1).emits("str imm", str_imm),
                Rule::new("str [rn,rm]", StoreComputed(Word), 1)
                    .needs([Constant])
                    .emits("str reg", str_reg),
                Rule::new("cmp/beq", BranchIfZero, 2)
                    .emits("cmp", cmp)
                    .emits("beq", beq),
                Rule::new("b", Jump, 1).emits("b", jump),
                Rule::new("mov pc", JumpComputed, 1).emits("mov pc", mov_pc),
            ],
        )
        .unwrap()
    }

    fn arm_legal(b: &mut Bdd, stores: &[(u32, u32)]) -> Id {
        let sets: Vec<_> = ARM_OTHER
            .iter()
            .chain(stores)
            .map(|&(m, v)| b.cube(m, v))
            .collect();
        union(b, &sets)
    }

    /// An earlier completeness check accepted any surviving store. A machine
    /// that can store only near the PC cannot write through a pointer.
    #[test]
    fn pc_relative_store_is_not_a_computed_store() {
        let mut b = Bdd::new();
        let rules = arm(&mut b);
        let legal = arm_legal(&mut b, &[ARM_STR_PC]);
        assert!(b.test(legal, 0xe58f0004));
        let error = rules.solve(&b, legal).unwrap_err();
        assert_eq!(
            error.missing,
            [Missing {
                capability: StoreComputed(Word),
                required: true,
                blocked: vec![
                    Blocked {
                        rule: "str [rn,#0]".into(),
                        needs: vec![],
                        encodings: vec![("str imm".into(), 0xe5800000)],
                    },
                    Blocked {
                        rule: "str [rn,rm]".into(),
                        needs: vec![],
                        encodings: vec![("str reg".into(), 0xe7800000)],
                    },
                ],
            }]
        );
        for (stores, rule) in [
            (&[ARM_STR_PC, ARM_STR_IMM][..], "str [rn,#0]"),
            (&[ARM_STR_IMM], "str [rn,#0]"),
            (&[ARM_STR_PC, ARM_STR_REG], "str [rn,rm]"),
            (&[ARM_STR_REG], "str [rn,rm]"),
        ] {
            let legal = arm_legal(&mut b, stores);
            let d = rules.solve(&b, legal).unwrap();
            check(&rules, &b, legal, &d);
            assert_eq!(chosen(&rules, &d, StoreComputed(Word)), rule);
        }
    }

    #[test]
    fn every_emitted_register_must_be_legal() {
        let mut b = Bdd::new();
        let rules = arm(&mut b);
        // Every store except those with base r7 or data r3.
        for (mask, value, word) in [
            (0xf0000, 0x70000, 0xe5870000),
            (0x0f000, 0x03000, 0xe5803000),
        ] {
            let legal = arm_legal(&mut b, &[ARM_STR_IMM]);
            let hole = b.cube(mask | 0x0e000000, value | 0x04000000);
            // Keep the hole out of LDR, which has the L bit set.
            let store = b.cube(1 << 20, 0);
            let hole = b.and(hole, store);
            let keep = b.not(hole);
            let legal = b.and(legal, keep);
            let error = rules.solve(&b, legal).unwrap_err();
            assert_eq!(error.missing.len(), 1);
            assert_eq!(
                error.missing[0].blocked[0].encodings,
                [("str imm".into(), word)]
            );
        }
        // Encodings the emitter never uses do not matter: here, single data
        // transfers with base and data both PC. The class bits keep the hole
        // out of branches, whose offsets use the same bit positions.
        let legal = arm_legal(&mut b, &[ARM_STR_IMM]);
        let pc = b.cube(0x0c0ff000, 0x040ff000);
        let keep = b.not(pc);
        let legal = b.and(legal, keep);
        assert!(rules.solve(&b, legal).is_ok());
    }

    /// RV32 forms as (mask, value). `None` drops a form from the machine.
    #[test]
    fn riscv_like_rules_accept_different_machines() {
        let mut b = Bdd::new();
        let f = |funct3: u32, opcode: u32| (0x707f, funct3 << 12 | opcode);
        let r = |funct7: u32, funct3: u32| (0xfe00707f, funct7 << 25 | funct3 << 12 | 0x33);
        let forms = [
            ("lui", (0x7f, 0x37)),
            ("addi", f(0, 0x13)),
            ("xori", f(4, 0x13)),
            ("add", r(0, 0)),
            ("sub", r(0x20, 0)),
            ("and", r(0, 7)),
            ("or", r(0, 6)),
            ("lbu", f(4, 0x03)),
            ("lhu", f(5, 0x03)),
            ("lw", f(2, 0x03)),
            ("sb", f(0, 0x23)),
            ("sh", f(1, 0x23)),
            ("sw", f(2, 0x23)),
            ("beq", f(0, 0x63)),
            ("jal", (0x7f, 0x6f)),
            ("jalr", f(0, 0x67)),
        ];
        let sets: HashMap<_, _> = forms
            .iter()
            .map(|&(name, (m, v))| (name, b.cube(m, v)))
            .collect();
        let not = b.cube(0xfff0707f, 0xfff04013); // xori rd,rs,-1
        let always = b.cube(0x01fff07f, 0x63); // beq x0,x0
        let rule = |name: &str, yields, cost, needs: &[Capability], form: &str| {
            Rule::new(name, yields, cost)
                .needs(needs.iter().copied())
                .emits(form, sets[form])
        };
        let mut list = vec![
            rule("lui/addi", Constant, 2, &[], "lui").emits("addi", sets["addi"]),
            // Build the word from immediates and doublings.
            rule("addi chain", Constant, 3, &[ShiftLeft, ShiftLeft], "addi"),
            rule("doubling", ShiftLeft, 31, &[Add], "add"),
            rule("add", Add, 1, &[], "add"),
            rule("add from sub", Add, 2, &[], "sub"),
            Rule::new("xori -1", Not, 1).emits("xori -1", not),
            rule("not from sub", Not, 2, &[Constant], "sub"),
            rule("and", And, 1, &[], "and"),
            rule("and from or", And, 1, &[Not, Not, Not], "or"),
            rule("or", Or, 1, &[], "or"),
            rule("or from and", Or, 1, &[Not, Not, Not], "and"),
            rule("beq", BranchIfZero, 1, &[], "beq"),
            rule("jal", Jump, 1, &[], "jal"),
            Rule::new("beq x0,x0", Jump, 1).emits("beq x0,x0", always),
            rule("jalr", JumpComputed, 1, &[], "jalr"),
        ];
        let mut required = vec![
            Constant,
            Add,
            Not,
            And,
            Or,
            BranchIfZero,
            Jump,
            JumpComputed,
        ];
        for (width, load, store) in [(Byte, "lbu", "sb"), (Half, "lhu", "sh"), (Word, "lw", "sw")] {
            list.push(rule(load, LoadComputed(width), 1, &[], load));
            list.push(rule(store, StoreComputed(width), 1, &[], store));
            required.extend([LoadComputed(width), StoreComputed(width)]);
        }
        let rules = RuleSet::new(required, list).unwrap();
        let mut without = |names: &[&str]| {
            let kept: Vec<_> = forms
                .iter()
                .filter(|(n, _)| !names.contains(n))
                .map(|(n, _)| sets[n])
                .collect();
            let legal = union(&mut b, &kept);
            let result = rules.solve(&b, legal);
            if let Ok(d) = &result {
                check(&rules, &b, legal, d);
            }
            result
        };

        let d = without(&[]).unwrap();
        assert_eq!(chosen(&rules, &d, Constant), "lui/addi");
        assert_eq!(chosen(&rules, &d, Or), "or");
        assert_eq!(chosen(&rules, &d, Jump), "jal");
        // No single encoding family below is mandatory.
        let d = without(&["lui", "or", "jal", "xori"]).unwrap();
        assert_eq!(chosen(&rules, &d, Constant), "addi chain");
        assert_eq!(chosen(&rules, &d, Not), "not from sub");
        assert_eq!(chosen(&rules, &d, Or), "or from and");
        assert_eq!(chosen(&rules, &d, Jump), "beq x0,x0");
        let d = without(&["and", "add"]).unwrap();
        assert_eq!(chosen(&rules, &d, And), "and from or");
        assert_eq!(chosen(&rules, &d, Add), "add from sub");
        // Each width needs its own access.
        for (form, lost) in [
            ("sb", StoreComputed(Byte)),
            ("sh", StoreComputed(Half)),
            ("lw", LoadComputed(Word)),
        ] {
            let missing = without(&[form]).unwrap_err().missing;
            assert_eq!(missing.len(), 1);
            assert_eq!(missing[0].capability, lost);
        }
        // AND and OR can each come from the other, but not from nothing.
        let missing = without(&["and", "or"]).unwrap_err().missing;
        let lost: Vec<_> = missing.iter().map(|m| m.capability).collect();
        assert_eq!(lost, [And, Or]);
    }

    #[test]
    fn cyclic_rules_do_not_justify_each_other() {
        let mut b = Bdd::new();
        let [add, not, sub] = [1, 2, 3].map(|v| b.cube(0xf, v));
        let rules = RuleSet::new(
            [Subtract, Not],
            vec![
                Rule::new("add", Add, 1).emits("add", add),
                Rule::new("not from sub", Not, 1).needs([Subtract]),
                Rule::new("sub from not", Subtract, 1).needs([Not, Add]),
                Rule::new("not", Not, 9).emits("not", not),
                Rule::new("sub", Subtract, 9).emits("sub", sub),
                Rule::new("itself", Xor, 1).needs([Xor]),
            ],
        )
        .unwrap();
        let error = rules.solve(&b, add).unwrap_err();
        assert_eq!(
            error.to_string(),
            "the legal encodings do not support general lowering\n\
             missing Subtract\n  sub from not: needs Not\n  sub: sub forbids 0x00000003\n\
             missing Not\n  not from sub: needs Subtract\n  not: not forbids 0x00000002"
        );
        // Either native instruction breaks the cycle.
        let with_not = b.or(add, not);
        let d = rules.solve(&b, with_not).unwrap();
        check(&rules, &b, with_not, &d);
        assert_eq!(chosen(&rules, &d, Not), "not");
        assert_eq!(chosen(&rules, &d, Subtract), "sub from not");
        let with_sub = b.or(add, sub);
        let d = rules.solve(&b, with_sub).unwrap();
        check(&rules, &b, with_sub, &d);
        assert_eq!(chosen(&rules, &d, Subtract), "sub");
        assert_eq!(chosen(&rules, &d, Not), "not from sub");
        assert!(d.get(Xor).is_none());
    }

    #[test]
    fn prefers_low_total_cost_then_declaration_order() {
        let mut b = Bdd::new();
        let all = b.bit(0);
        let rules = RuleSet::new(
            [Add, Or],
            vec![
                Rule::new("expensive", Add, 3).emits("x", all),
                Rule::new("first", Add, 2).emits("x", all),
                Rule::new("second", Add, 2).emits("x", all),
                // Same total as the native rule below, but declared earlier.
                Rule::new("derived", Or, 1).needs([Add]),
                Rule::new("native", Or, 3).emits("x", all),
                Rule::new("charged twice", And, 1).needs([Add, Add]),
                Rule::new("native and", And, 4).emits("x", all),
            ],
        )
        .unwrap();
        let d = rules.solve(&b, all).unwrap();
        assert_eq!(chosen(&rules, &d, Add), "first");
        assert_eq!(chosen(&rules, &d, Or), "derived");
        assert_eq!(chosen(&rules, &d, And), "native and");
        assert_eq!(d.get(Or).unwrap().total_cost, 3);
    }

    #[test]
    fn explains_missing_prerequisites() {
        let mut b = Bdd::new();
        let x = b.bit(0);
        let rules = RuleSet::new(
            [Or, Or],
            vec![Rule::new("or", Or, 1).needs([Not, Not, And]).emits("x", x)],
        )
        .unwrap();
        assert_eq!(
            rules.solve(&b, 0).unwrap_err().to_string(),
            "the legal encodings do not support general lowering\n\
             missing Or\n  or: needs Not, needs And, x forbids 0x00000001\n\
             unavailable Not: no rule provides it\n\
             unavailable And: no rule provides it"
        );
    }

    #[test]
    fn rejects_rules_that_hold_vacuously() {
        let error = |required: &[Capability], rule| {
            RuleSet::new(required.iter().copied(), vec![rule]).unwrap_err()
        };
        assert_eq!(
            error(&[], Rule::new("r", Add, 1).emits("x", 1)),
            RuleError::NothingRequired
        );
        assert_eq!(
            error(&[Add], Rule::new("r", Add, 0).emits("x", 1)),
            RuleError::ZeroCost("r".into())
        );
        assert_eq!(
            error(&[Add], Rule::new("r", Add, 1)),
            RuleError::Unconditional("r".into())
        );
        assert!(matches!(
            error(&[Add], Rule::new("r", Add, 1).emits("x", 0)),
            RuleError::EmptyEncodings { .. }
        ));
    }

    /// Compare random sets with the mutable complement construction.
    #[test]
    fn subset_test_matches_boolean_algebra() {
        let mut rng = StdRng::seed_from_u64(4);
        let mut b = Bdd::new();
        let (mut inside, mut outside) = (0, 0);
        for _ in 0..500 {
            let mut random = |b: &mut Bdd, cubes| {
                (0..cubes).fold(0, |all, _| {
                    // Few fixed bits, spread over the word, so sets overlap.
                    let mask = rng.random::<u32>() & rng.random::<u32>() & 0x88442211;
                    let cube = b.cube(mask, rng.random());
                    b.or(all, cube)
                })
            };
            let (set, legal) = (random(&mut b, 1), random(&mut b, 5));
            let illegal = b.not(legal);
            let word = Coverage::new(&b, legal).outside(set);
            assert_eq!(word.is_some(), b.intersects(set, illegal));
            assert_eq!(word.is_none(), is_subset(&b, set, legal));
            match word {
                None => inside += 1,
                Some(word) => {
                    outside += 1;
                    assert!(b.test(set, word) && !b.test(legal, word));
                    // No lower word qualifies.
                    let bad = b.and(set, illegal);
                    for bit in (0..32).filter(|bit| word >> bit & 1 != 0) {
                        let high = u32::MAX << bit;
                        let lower = b.cube(high, word & high ^ 1 << bit);
                        assert!(!b.intersects(bad, lower));
                    }
                }
            }
        }
        assert!(inside > 50 && outside > 50, "{inside} {outside}");
        assert!(is_subset(&b, 0, 0) && is_subset(&b, 1, 1) && !is_subset(&b, 1, 0));
    }

    /// Check random, often cyclic rules against repeated relaxation.
    #[test]
    fn random_rules_are_optimal_monotone_and_deterministic() {
        let names = [Add, Not, And, Or, Xor, Move, Constant, Subtract];
        let mut rng = StdRng::seed_from_u64(7);
        let mut b = Bdd::new();
        // Sixteen disjoint encoding groups make a legal set a 16-bit mask.
        let groups: Vec<_> = (0..16)
            .map(|v| {
                b.cube(
                    0x80010081,
                    (v & 1) | (v & 2) << 6 | (v & 4) << 14 | (v & 8) << 28,
                )
            })
            .collect();
        let mut set = |b: &mut Bdd, mask: u16| {
            let sets: Vec<_> = (0..16)
                .filter(|i| mask >> i & 1 != 0)
                .map(|i| groups[i])
                .collect();
            union(b, &sets)
        };
        let mut accepted = 0;
        for _ in 0..200 {
            let mut masks = Vec::new();
            let rules: Vec<_> = (0..20)
                .map(|i| {
                    let mask = 1u16 << rng.random_range(0..16) | 1 << rng.random_range(0..16);
                    masks.push(mask);
                    let needs: Vec<_> = (0..rng.random_range(0..3))
                        .map(|_| names[rng.random_range(0..8)])
                        .collect();
                    Rule::new(
                        format!("r{i}"),
                        names[rng.random_range(0..8)],
                        rng.random_range(1..5),
                    )
                    .needs(needs)
                    .emits("x", set(&mut b, mask))
                })
                .collect();
            let solver = RuleSet::new([names[0]], rules.clone()).unwrap();
            // Grow one legal set to the full machine.
            let mut legal_mask = 0u16;
            let mut before = HashSet::new();
            let mut order: Vec<u16> = (0..16).collect();
            for i in (1..16).rev() {
                order.swap(i, rng.random_range(0..=i));
            }
            for group in order {
                legal_mask |= 1 << group;
                let legal = set(&mut b, legal_mask);
                let mut best: HashMap<Capability, u64> = HashMap::new();
                loop {
                    let mut changed = false;
                    for (rule, mask) in rules.iter().zip(&masks) {
                        let needs: Option<u64> = rule.needs.iter().map(|c| best.get(c)).sum();
                        if let (Some(cost), 0) = (needs, mask & !legal_mask) {
                            let cost = cost + u64::from(rule.cost);
                            if best.get(&rule.yields).is_none_or(|&old| cost < old) {
                                best.insert(rule.yields, cost);
                                changed = true;
                            }
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                let result = solver.solve(&b, legal);
                assert_eq!(result, solver.solve(&b.clone(), legal));
                assert_eq!(result.is_ok(), best.contains_key(&names[0]));
                let now: HashSet<_> = best.keys().copied().collect();
                assert!(now.is_superset(&before));
                before = now;
                let Ok(d) = result else { continue };
                accepted += 1;
                check(&solver, &b, legal, &d);
                let totals: HashMap<_, _> = d
                    .steps
                    .iter()
                    .map(|s| (s.capability, s.total_cost))
                    .collect();
                assert_eq!(totals, best);
                // The first declared rule with the best total wins.
                for step in &d.steps {
                    let first = (0..rules.len()).find(|&i| {
                        let needs: Option<u64> = rules[i].needs.iter().map(|c| best.get(c)).sum();
                        rules[i].yields == step.capability
                            && masks[i] & !legal_mask == 0
                            && needs
                                .is_some_and(|n| n + u64::from(rules[i].cost) == step.total_cost)
                    });
                    assert_eq!(first, Some(step.rule));
                }
            }
        }
        assert!(accepted > 100, "{accepted}");
    }

    #[test]
    fn candidates_can_be_checked_in_parallel() {
        use rayon::prelude::*;
        let mut b = Bdd::new();
        let rules = arm(&mut b);
        let good = arm_legal(&mut b, &[ARM_STR_IMM]);
        let bad = arm_legal(&mut b, &[ARM_STR_PC]);
        let accepted = (0..64)
            .into_par_iter()
            .filter(|i| rules.solve(&b, if i % 2 == 0 { good } else { bad }).is_ok())
            .count();
        assert_eq!(accepted, 32);
    }
}
