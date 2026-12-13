//! Candidate ties derived from the instruction-word predicate. An electrical
//! edge, rather than its driver, is the edit unit so shared control logic can
//! continue seeing the original value.
use super::{
    Binding,
    netlist::{Bit, Cell, Design, Tie},
};
use crate::bdd::{Bdd, Id};
use anyhow::Result;
use std::collections::HashMap;

pub struct Fields {
    ties: Vec<(Tie, Id)>,
}

fn exact(bdd: &mut Bdd, c: &Cell, known: &HashMap<Bit, Id>) -> Vec<Option<Id>> {
    let value = |b: Bit| known.get(&b).copied();
    let pin = |name: &str| c.pins.get(name).map_or(&[][..], Vec::as_slice);
    let at = |name: &str, i: usize| {
        let bits = pin(name);
        if let Some(&bit) = bits.get(i) {
            value(bit)
        } else if c
            .parameters
            .get(&format!("{name}_SIGNED"))
            .is_some_and(|v| v.ends_with('1'))
        {
            bits.last().copied().and_then(value)
        } else {
            Some(0)
        }
    };
    let mut reduce = |name: &str, identity: Id, op: fn(&mut Bdd, Id, Id) -> Id| {
        pin(name)
            .iter()
            .try_fold(identity, |r, &bit| Some(op(bdd, r, value(bit)?)))
    };
    let scalar = match c.kind.as_str() {
        "$logic_not" => reduce("A", 0, Bdd::or).map(|v| bdd.not(v)),
        "$reduce_bool" | "$reduce_or" => reduce("A", 0, Bdd::or),
        "$reduce_and" => reduce("A", 1, Bdd::and),
        "$reduce_xor" => reduce("A", 0, Bdd::xor),
        "$logic_and" | "$logic_or" => {
            let a = reduce("A", 0, Bdd::or);
            let b = reduce("B", 0, Bdd::or);
            a.zip(b).map(|(a, b)| {
                if c.kind == "$logic_and" {
                    bdd.and(a, b)
                } else {
                    bdd.or(a, b)
                }
            })
        }
        "$eq" | "$eqx" | "$ne" | "$nex" => {
            let diff = (0..pin("A").len().max(pin("B").len())).try_fold(0, |r, i| {
                let x = bdd.xor(at("A", i)?, at("B", i)?);
                Some(bdd.or(r, x))
            });
            diff.map(|v| {
                if matches!(c.kind.as_str(), "$eq" | "$eqx") {
                    bdd.not(v)
                } else {
                    v
                }
            })
        }
        _ => None,
    };
    if let Some(v) = scalar {
        return vec![Some(v)];
    }
    let n = pin("Y").len();
    (0..n)
        .map(|i| match c.kind.as_str() {
            "$not" => at("A", i).map(|x| bdd.not(x)),
            "$and" | "$or" | "$xor" | "$xnor" => {
                let a = at("A", i)?;
                let b = at("B", i)?;
                Some(match c.kind.as_str() {
                    "$and" => bdd.and(a, b),
                    "$or" => bdd.or(a, b),
                    "$xor" => bdd.xor(a, b),
                    _ => {
                        let x = bdd.xor(a, b);
                        bdd.not(x)
                    }
                })
            }
            "$mux" | "$pmux" => {
                let mut result = 0;
                let mut other = 1;
                for (j, &select) in pin("S").iter().enumerate() {
                    let s = value(select)?;
                    if s != 0 {
                        let v = at("B", j * n + i)?;
                        let x = bdd.and(s, v);
                        result = bdd.or(result, x);
                    }
                    let skip = bdd.not(s);
                    other = bdd.and(other, skip);
                }
                if other != 0 {
                    let v = at("A", i)?;
                    let x = bdd.and(other, v);
                    result = bdd.or(result, x);
                }
                Some(result)
            }
            _ => None,
        })
        .collect()
}

impl Fields {
    pub fn discover(design: &Design, binding: &Binding, bdd: &mut Bdd, base: Id) -> Result<Self> {
        let mut known = HashMap::from([(Bit::Zero, 0), (Bit::One, 1)]);
        for (i, bit) in design.net(&binding.decode_word)?.into_iter().enumerate() {
            known.insert(bit, bdd.bit(i as u8));
        }
        // Keep the reset word in the discovery domain. The sequential
        // proof still checks all actual invalid and stalled states.
        let reset = bdd.cube(u32::MAX, 0);
        let baseline = bdd.or(base, reset);
        loop {
            let before = known.len();
            for c in design.cells.values().filter(|c| !c.state()) {
                if bdd.nodes.len() > 350_000 {
                    break;
                }
                if c.outputs.iter().all(|out| known.contains_key(out)) {
                    continue;
                }
                let values = exact(bdd, c, &known);
                for (&out, v) in c.outputs.iter().zip(values) {
                    if let (Bit::Net(_), Some(v)) = (out, v) {
                        known.entry(out).or_insert(v);
                    }
                }
            }
            if before == known.len() {
                break;
            }
        }
        let mut ties = vec![];
        for (name, c) in design
            .cells
            .iter()
            .filter(|(n, c)| !c.state() && !design.protected(n))
        {
            let guards = if matches!(c.kind.as_str(), "$mux" | "$pmux") {
                c.pin("S")
                    .iter()
                    .map(|b| known.get(b).copied())
                    .collect::<Option<Vec<_>>>()
            } else {
                None
            };
            let idle = guards.as_ref().map(|g| {
                let any = g.iter().fold(0, |r, &v| bdd.or(r, v));
                bdd.not(any)
            });
            for (pin, bits) in c.pins.iter().filter(|(p, _)| c.input_pins.contains(*p)) {
                for (index, b) in bits.iter().enumerate() {
                    let Some(&value) = known.get(b) else {
                        continue;
                    };
                    if value < 2 {
                        continue;
                    }
                    let guard = match pin.as_str() {
                        "A" => idle.unwrap_or(1),
                        "B" => guards
                            .as_ref()
                            .and_then(|g| g.get(index / c.outputs.len()))
                            .copied()
                            .unwrap_or(1),
                        _ => 1,
                    };
                    // A tie is useful only when it removes possibilities
                    // allowed by the unreduced ISA. The remaining predicate
                    // can be an arbitrary union of scoped field restrictions.
                    let low = bdd.not(value);
                    for (fixed, bad) in [(false, value), (true, low)] {
                        let blocked = bdd.and(guard, bad);
                        if blocked != 0
                            && !bdd.test(blocked, 0)
                            && bdd.intersects(blocked, baseline)
                        {
                            ties.push((
                                Tie {
                                    cell: name.clone(),
                                    pin: pin.clone(),
                                    index,
                                    value: fixed,
                                    unconditional_taint: false,
                                },
                                blocked,
                            ));
                        }
                    }
                }
            }
        }
        Ok(Self { ties })
    }

    pub fn count(&self, bdd: &Bdd, legal: Id) -> usize {
        self.ties
            .iter()
            .filter(|(_, blocked)| !bdd.intersects(*blocked, legal))
            .count()
    }

    pub fn for_policy(&self, bdd: &Bdd, legal: Id) -> Vec<Tie> {
        let mut result = vec![];
        for (t, blocked) in &self.ties {
            if !bdd.intersects(*blocked, legal)
                && result
                    .last()
                    .is_none_or(|p: &Tie| p.cell != t.cell || p.pin != t.pin || p.index != t.index)
            {
                result.push(t.clone());
            }
        }
        result
    }
}
