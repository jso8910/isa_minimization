//! Instruction legality is a BDD over a single 32-bit word. Field comparisons
//! are implicitly scoped to the forms declaring that field.
use crate::bdd::*;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, path::Path};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum Expr {
    All {
        all: Vec<Expr>,
    },
    Any {
        any: Vec<Expr>,
    },
    Not {
        not: Box<Expr>,
    },
    Form {
        form: String,
    },
    Eq {
        field: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        mask: Option<u32>,
        eq: u32,
    },
    Range {
        field: String,
        range: [u32; 2],
    },
    Same {
        field: String,
        same: String,
    },
}
#[derive(Clone, Debug, Serialize, Deserialize, Default)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub exclude: Vec<Expr>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub basis_only: bool,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SearchSpace {
    pub forms: Vec<String>,
    pub values: Vec<(String, Vec<u32>)>,
    pub bits: Vec<String>,
    pub scoped_forms: Vec<String>,
    pub scoped_rules: Vec<Expr>,
    pub anchor: Policy,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Definition {
    pub backend: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hardware: Option<Binding>,
    pub search: SearchSpace,
    pub fields: BTreeMap<String, String>,
    pub forms: Vec<(String, String, String, String)>,
    #[serde(default)]
    pub exceptions: BTreeMap<String, Vec<(String, String)>>,
    pub exclude: Vec<Expr>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub global_fields: Vec<String>,
}
pub struct Isa {
    pub b: Bdd,
    pub base: Id,
    pub forms: Vec<(String, Id)>,
    pub def: Definition,
    pub basis: Id,
    implicit_fields: Vec<String>,
}
impl Isa {
    pub fn load(path: &Path, backend: &str, basis: impl FnOnce(&mut Bdd) -> Id) -> Result<Self> {
        let def = serde_json::from_str(&fs::read_to_string(path)?)?;
        Self::from_definition(def, backend, basis)
    }

    pub fn from_definition(
        def: Definition,
        backend: &str,
        basis: impl FnOnce(&mut Bdd) -> Id,
    ) -> Result<Self> {
        Self::with_implicit_fields(def, backend, &[], basis)
    }

    pub fn with_implicit_fields(
        def: Definition,
        backend: &str,
        implicit: &[&str],
        basis: impl FnOnce(&mut Bdd) -> Id,
    ) -> Result<Self> {
        // An encoding description alone cannot supply another ISA's semantics.
        ensure!(
            def.backend == backend,
            "unsupported software backend {}",
            def.backend
        );
        if let Some(hardware) = &def.hardware {
            hardware.check()?;
        }
        let mut b = Bdd::new();
        let mut forms = vec![];
        let mut base = 0;
        for (name, m, v, _) in &def.forms {
            let mask = u32::from_str_radix(m, 16)?;
            let val = u32::from_str_radix(v, 16)?;
            ensure!(val & !mask == 0, "bad mask for {name}");
            // Resolve encoding overlaps before applying field-scoped rules.
            // Otherwise a PSR exclusion can accidentally remove BX, for example.
            let mut id = b.cube(mask, val);
            for (prefix, exceptions) in &def.exceptions {
                if !name.starts_with(prefix) {
                    continue;
                }
                for (m, v) in exceptions {
                    let mask = u32::from_str_radix(m, 16)?;
                    let bits = u32::from_str_radix(v, 16)?;
                    ensure!(bits & !mask == 0, "bad exception for {name}");
                    let reserved = b.cube(mask, bits);
                    let keep = b.not(reserved);
                    id = b.and(id, keep);
                }
            }
            forms.push((name.clone(), id));
            base = b.or(base, id);
        }
        let basis = basis(&mut b);
        let mut isa = Self {
            b,
            basis,
            implicit_fields: implicit.iter().map(|name| (*name).to_owned()).collect(),
            base,
            forms,
            def,
        };
        let p = Policy {
            exclude: isa.def.exclude.clone(),
            basis_only: false,
        };
        isa.base = isa.restrict(&p)?;
        for (_, id) in &mut isa.forms {
            *id = isa.b.and(*id, isa.base)
        }
        for (i, (name, id)) in isa.forms.iter().enumerate() {
            ensure!(
                *id != 0 && isa.forms[..i].iter().all(|x| !isa.b.intersects(x.1, *id)),
                "empty or overlapping form {name}"
            )
        }
        Ok(isa)
    }
    pub fn bits(&self, field: &str) -> Result<Vec<u8>> {
        let mut bits = vec![];
        for span in self
            .def
            .fields
            .get(field)
            .with_context(|| format!("unknown field {field}"))?
            .split(',')
            .rev()
        {
            let (h, l) = span.split_once(':').unwrap_or((span, span));
            let (h, l) = (h.parse::<u8>()?, l.parse::<u8>()?);
            ensure!(h < 32 && l <= h, "invalid bit range");
            bits.extend(l..=h)
        }
        ensure!(bits.len() <= 32);
        Ok(bits)
    }
    /// Fields that constrain one form: its declared operands, then fields that
    /// apply to every form, such as ARM `cond`. The `word` pseudo-field names
    /// the whole encoding and is omitted.
    pub fn form_fields(&self, form: usize) -> Vec<&str> {
        let mut fields: Vec<&str> = vec![];
        for field in self.def.forms[form]
            .3
            .split_whitespace()
            .chain(self.def.global_fields.iter().map(String::as_str))
            .chain(self.implicit_fields.iter().map(String::as_str))
        {
            if field != "word" && !fields.contains(&field) {
                fields.push(field);
            }
        }
        fields
    }
    fn field_set(&mut self, f: &str) -> Result<Id> {
        if f == "word"
            || self
                .def
                .global_fields
                .iter()
                .chain(&self.implicit_fields)
                .any(|field| field == f)
        {
            return Ok(self.base);
        }
        let mut r = 0;
        for (i, (_, _, _, fields)) in self.def.forms.iter().enumerate() {
            if fields.split_whitespace().any(|x| x == f) {
                r = self.b.or(r, self.forms[i].1)
            }
        }
        ensure!(r != 0, "unused field {f}");
        Ok(r)
    }
    pub fn expr(&mut self, e: &Expr) -> Result<Id> {
        match e {
            Expr::Any { any } => {
                let mut r = 0;
                for x in any {
                    let a = self.expr(x)?;
                    r = self.b.or(r, a)
                }
                Ok(r)
            }
            Expr::All { all } => {
                let mut r = 1;
                for x in all {
                    let a = self.expr(x)?;
                    r = self.b.and(r, a)
                }
                Ok(r)
            }
            Expr::Not { not } => {
                let a = self.expr(not)?;
                Ok(self.b.not(a))
            }
            Expr::Form { form } => {
                let mut r = 0;
                for (name, id) in &self.forms {
                    if form
                        .strip_suffix('*')
                        .map_or(form == name, |p| name.starts_with(p))
                    {
                        r = self.b.or(r, *id)
                    }
                }
                ensure!(r != 0, "unknown form {form}");
                Ok(r)
            }
            Expr::Eq { field, .. } | Expr::Range { field, .. } | Expr::Same { field, .. } => {
                let bits = self.bits(field)?;
                let mut r = self.field_set(field)?;
                let max = (1u64 << bits.len()) - 1;
                match e {
                    Expr::Eq { mask, eq, .. } => {
                        let m = mask.unwrap_or(max as u32);
                        ensure!(
                            m as u64 <= max && eq & !m == 0,
                            "invalid mask/value for {field}"
                        );
                        for (i, k) in bits.iter().enumerate() {
                            if m >> i & 1 != 0 {
                                let x = self.b.cube(1 << k, ((eq >> i) & 1) << k);
                                r = self.b.and(r, x)
                            }
                        }
                    }
                    Expr::Range {
                        range: [lo, hi], ..
                    } => {
                        ensure!(lo <= hi && *hi as u64 <= max);
                        for (limit, invert) in [(*lo as u64, true), (*hi as u64 + 1, false)] {
                            if limit > max {
                                continue;
                            }
                            let mut less = 0;
                            for (i, &k) in bits.iter().enumerate() {
                                let bit = self.b.bit(k);
                                let zero = self.b.not(bit);
                                less = if limit >> i & 1 == 1 {
                                    self.b.or(zero, less)
                                } else {
                                    self.b.and(zero, less)
                                }
                            }
                            if invert {
                                less = self.b.not(less)
                            }
                            r = self.b.and(r, less)
                        }
                    }
                    Expr::Same { same, .. } => {
                        let other = self.bits(same)?;
                        ensure!(bits.len() == other.len());
                        let f = self.field_set(same)?;
                        r = self.b.and(r, f);
                        for (&i, j) in bits.iter().zip(other) {
                            let a = self.b.bit(i);
                            let b = self.b.bit(j);
                            let x = self.b.xor(a, b);
                            let y = self.b.not(x);
                            r = self.b.and(r, y)
                        }
                    }
                    _ => unreachable!(),
                };
                Ok(r)
            }
        }
    }
    pub fn restrict(&mut self, p: &Policy) -> Result<Id> {
        let mut r = self.base;
        if p.basis_only {
            r = self.b.and(r, self.basis)
        }
        for e in &p.exclude {
            let a = self.expr(e)?;
            let a = self.b.not(a);
            r = self.b.and(r, a)
        }
        if r == 0 {
            bail!("empty ISA")
        }
        Ok(r)
    }
}

/// The port contract is independent of the software backend. Validate names
/// before interpolating them into Yosys scripts.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub module: String,
    pub instruction: String,
    pub state_outputs: BTreeMap<String, Vec<String>>,
}
impl Binding {
    pub fn check(&self) -> Result<()> {
        let identifier = regex::Regex::new(r"^[a-zA-Z_][a-zA-Z_0-9]*$")?;
        ensure!(
            identifier.is_match(&self.module) && identifier.is_match(&self.instruction),
            "invalid core port or module name"
        );
        for (cell, pins) in &self.state_outputs {
            ensure!(
                identifier.is_match(cell)
                    && !pins.is_empty()
                    && pins.iter().all(|p| identifier.is_match(p)),
                "invalid state cell {cell}"
            );
        }
        Ok(())
    }
}

/// One row of [`Definition::forms`] generated from one instruction of an
/// [`ISA`](crate::isa_specification::ISA) specification by [`spec_forms`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecForm {
    /// The instruction's name, which policies select with `{"form": ...}`.
    pub name: String,
    pub width: usize,
    /// Bits fixed by unnamed constant fields. Bit 0 is the least
    /// significant (last) bit of the encoding.
    pub mask: u64,
    pub bits: u64,
    /// Policy fields of the form, in vocabulary order.
    pub fields: Vec<String>,
}

impl SpecForm {
    /// The `(name, mask, match, fields)` row of [`Definition::forms`].
    pub fn row(&self) -> (String, String, String, String) {
        let digits = self.width.div_ceil(4);
        (
            self.name.clone(),
            format!("{:0digits$x}", self.mask),
            format!("{:0digits$x}", self.bits),
            self.fields.join(" "),
        )
    }
}

/// Generates policy forms and the policy field map from specification
/// instructions, so decode and policy share one source of truth.
///
/// Each instruction becomes one policy form. Unnamed constant fields fix the
/// form's mask and match bits. Named fields, including named constants such
/// as a per-CSR `csr` number, are policy fields: a policy constrains them,
/// so they stay free in the form. Every form of one instruction must give
/// the same mask, match bits and field positions; the policy form is then
/// the union of its forms, whatever constants the named fields hold.
///
/// `vocabulary` lists each policy field with the specification fields it
/// concatenates, most significant value bit first (for example a branch
/// offset split over several encoding fields). A policy field applies to a
/// form that has all of its parts, and each named field of a form must be
/// covered by exactly one applicable policy field. Form fields are listed
/// in vocabulary order; field bit ranges come from the encoding positions.
/// `when` predicates are not supported and are rejected.
pub fn spec_forms(
    instructions: &[crate::isa_specification::Instruction],
    vocabulary: &[(&str, &[&str])],
) -> Result<(Vec<SpecForm>, BTreeMap<String, String>)> {
    let mut fields = BTreeMap::<String, String>::new();
    let mut forms = vec![];
    for instruction in instructions {
        let mut generated: Option<(SpecForm, Vec<String>)> = None;
        ensure!(
            !instruction.forms.is_empty(),
            "{} has no forms",
            instruction.name
        );
        for form in &instruction.forms {
            let context = || format!("{}.{}", instruction.name, form.name);
            let (mask, bits, named) = spec_layout(form, instruction.width).with_context(context)?;
            let mut covered = BTreeMap::<&str, usize>::new();
            let mut names = vec![];
            let mut ranges = vec![];
            for (field, parts) in vocabulary {
                if !parts.iter().all(|p| named.contains_key(*p)) {
                    continue;
                }
                let positions: Vec<usize> = parts
                    .iter()
                    .flat_map(|p| named[*p].iter().copied())
                    .collect();
                for part in *parts {
                    *covered.entry(part).or_default() += 1;
                }
                let range = bit_ranges(&positions);
                if let Some(old) = fields.get(*field) {
                    ensure!(
                        *old == range,
                        "{}: field {field} at {range}, elsewhere at {old}",
                        context()
                    );
                }
                fields.insert((*field).into(), range.clone());
                names.push((*field).to_owned());
                ranges.push(range);
            }
            for name in named.keys() {
                ensure!(
                    covered.get(name.as_str()) == Some(&1),
                    "{}: field {name} must belong to exactly one policy field",
                    context()
                );
            }
            let next = SpecForm {
                name: instruction.name.clone(),
                width: instruction.width,
                mask,
                bits,
                fields: names,
            };
            match &generated {
                None => generated = Some((next, ranges)),
                Some(first) => ensure!(
                    *first == (next, ranges),
                    "{}: forms of one instruction differ in fixed bits or fields",
                    context()
                ),
            }
        }
        forms.push(generated.expect("forms are not empty").0);
    }
    Ok((forms, fields))
}

/// Fixed bits and named field positions (most significant first) of `form`.
type Layout = (u64, u64, BTreeMap<String, Vec<usize>>);

fn spec_layout(form: &crate::isa_specification::InstructionForm, width: usize) -> Result<Layout> {
    use crate::bit::Bit;
    use crate::isa_specification::Predicate;
    ensure!(
        matches!(form.when, Predicate::Always),
        "conditional forms are not supported"
    );
    ensure!(
        width <= 64,
        "encodings wider than 64 bits are not supported"
    );
    let (mut mask, mut bits, mut named) = (0u64, 0u64, BTreeMap::<String, Vec<usize>>::new());
    let mut next = width;
    for field in &form.fields {
        for bit in &field.pattern.bits {
            ensure!(next > 0, "fields are wider than the instruction");
            next -= 1;
            match (&field.name, bit) {
                (Some(name), _) => named.entry(name.clone()).or_default().push(next),
                (None, Bit::High) => (mask, bits) = (mask | 1 << next, bits | 1 << next),
                (None, Bit::Low) => mask |= 1 << next,
                (None, other) => bail!("unnamed bit {next} is {other:?}, not a constant"),
            }
        }
    }
    ensure!(next == 0, "fields are narrower than the instruction");
    Ok((mask, bits, named))
}

/// Positions, most significant value bit first, as `hi:lo` runs.
fn bit_ranges(positions: &[usize]) -> String {
    let mut runs: Vec<(usize, usize)> = vec![];
    for &p in positions {
        match runs.last_mut() {
            Some((_, lo)) if *lo == p + 1 => *lo = p,
            _ => runs.push((p, p)),
        }
    }
    runs.iter()
        .map(|&(hi, lo)| {
            if hi == lo {
                hi.to_string()
            } else {
                format!("{hi}:{lo}")
            }
        })
        .collect::<Vec<_>>()
        .join(",")
}

#[cfg(test)]
mod spec_form_tests {
    use super::*;
    use crate::core_definition::named_constant;
    use crate::isa_specification::{Instruction, InstructionField, InstructionForm, c};

    #[test]
    fn named_fields_are_policy_fields() -> Result<()> {
        // A split offset, a named constant and an unnamed opcode.
        let form = |sel: &str| {
            InstructionForm::new(sel).fields([
                named_constant("sel", sel),
                InstructionField::variable("hi", 2),
                c("01"),
                InstructionField::variable("lo", 2),
            ])
        };
        let op = Instruction::new("op", 8).form(form("00")).form(form("11"));
        let vocabulary: &[(&str, &[&str])] = &[("sel", &["sel"]), ("off", &["lo", "hi"])];
        let (forms, fields) = spec_forms(&[op], vocabulary)?;
        assert_eq!(
            forms[0].row(),
            ("op".into(), "0c".into(), "04".into(), "sel off".into())
        );
        assert_eq!(fields["off"], "1:0,5:4");
        assert_eq!(fields["sel"], "7:6");

        // An uncovered field and differing forms are errors.
        let op = Instruction::new("op", 8).form(form("00"));
        assert!(spec_forms(&[op], &[("sel", &["sel"])]).is_err());
        let other = InstructionForm::new("b").fields([c("11111111")]);
        let op = Instruction::new("op", 8).form(form("00")).form(other);
        assert!(spec_forms(&[op], vocabulary).is_err());
        Ok(())
    }
}
