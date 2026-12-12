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
#[derive(Clone, Serialize, Deserialize, Default)]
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
    backend: String,
    pub hardware: crate::hardware::Binding,
    pub search: SearchSpace,
    fields: BTreeMap<String, String>,
    forms: Vec<(String, String, String, String)>,
    #[serde(default)]
    exceptions: BTreeMap<String, Vec<(String, String)>>,
    exclude: Vec<Expr>,
}
pub struct Isa {
    pub b: Bdd,
    pub base: Id,
    pub forms: Vec<(String, Id)>,
    pub def: Definition,
}
impl Isa {
    pub fn load(path: &Path) -> Result<Self> {
        let def: Definition = serde_json::from_str(&fs::read_to_string(path)?)?;
        // An encoding description alone cannot supply another ISA's semantics.
        ensure!(
            def.backend == "arm7tdmi-arm",
            "unsupported software backend {}",
            def.backend
        );
        def.hardware.check()?;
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
        let mut isa = Self {
            b,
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
    fn field_set(&mut self, f: &str) -> Result<Id> {
        if f == "cond" || f == "word" {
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
            let basis = crate::lower::basis(&mut self.b);
            r = self.b.and(r, basis)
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
