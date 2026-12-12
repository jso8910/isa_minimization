//! Combinational analysis between sequential boundaries of the flat Nangate netlist.
use crate::bdd::*;
use anyhow::{Context, Result, bail, ensure};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
#[path = "probe.rs"]
mod probe;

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
        let identifier = Regex::new(r"^[a-zA-Z_][a-zA-Z_0-9]*$")?;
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

use std::{
    collections::{HashMap, HashSet},
    fmt::Write,
    fs,
    path::Path,
};
type Net = usize;
struct Cell {
    area: f64,
    functions: HashMap<String, String>,
    state: bool,
}
fn library(path: &Path) -> Result<HashMap<String, Cell>> {
    let lib = fs::read_to_string(path)?;
    let mut cells = HashMap::new();
    for block in lib.split("\n  cell (").skip(1) {
        let name = block.split(')').next().unwrap();
        let area = block
            .split_once("area")
            .context("area")?
            .1
            .split_once(':')
            .unwrap()
            .1
            .split(';')
            .next()
            .unwrap()
            .trim()
            .parse()?;
        let mut functions = HashMap::new();
        for pin in block.split("\n\tpin (").skip(1) {
            if let Some(f) = pin
                .lines()
                .map(str::trim)
                .find(|s| s.starts_with("function"))
            {
                functions.insert(
                    pin.split(')').next().unwrap().to_owned(),
                    f.split('"').nth(1).context("function")?.to_owned(),
                );
            }
        }
        cells.insert(
            name.to_owned(),
            Cell {
                area,
                functions,
                state: block.contains("ff (")
                    || block.contains("latch (")
                    || name.starts_with("DLH")
                    || name.starts_with("DFF")
                    || name.starts_with("SDFF"),
            },
        );
    }
    Ok(cells)
}
// The supplied Liberty uses fully parenthesized Boolean expressions.
fn truth(s: &mut &str, pins: &[&str]) -> Result<u64> {
    *s = s.trim_start();
    if let Some(t) = s.strip_prefix('!') {
        *s = t;
        return Ok(!truth(s, pins)?);
    }
    if let Some(t) = s.strip_prefix('(') {
        *s = t;
        let a = truth(s, pins)?;
        *s = s.trim_start();
        if let Some(t) = s.strip_prefix(')') {
            *s = t;
            return Ok(a);
        }
        let op = s.as_bytes()[0];
        *s = &s[1..];
        let b = truth(s, pins)?;
        *s = s
            .trim_start()
            .strip_prefix(')')
            .context("Liberty parentheses")?;
        return Ok(match op {
            b'&' => a & b,
            b'|' => a | b,
            b'^' => a ^ b,
            _ => bail!("unexpected operator"),
        });
    }
    let n = s.find(|c: char| !c.is_alphanumeric()).unwrap_or(s.len());
    let key = &s[..n];
    *s = &s[n..];
    let j = pins
        .iter()
        .position(|&p| p == key)
        .with_context(|| format!("missing pin {key} in {pins:?}"))?;
    Ok((0..64).fold(0u64, |t, i| t | (((i >> j) & 1) << i)))
}
struct Gate {
    raw: String,
    area: f64,
    inputs: Vec<Net>,
    outputs: Vec<(Net, u64)>,
    state: bool,
}
struct Absorption {
    gate: usize,
    guard: Id,  // unsafe if any legal word intersects this set
    tie: usize, // input positions tied high when implication holds
    replacement: String,
}

/// Find two OR groups whose conjunction (possibly inverted) is the cell's
/// truth function. Check every row so arbitrary pin order and cell names work.
/// At most six inputs. Cache the partitions by table at netlist load time.
fn partitions(width: usize, table: u64) -> Vec<usize> {
    let all = (1usize << width) - 1;
    let inverted = table & 1 != 0;
    (1..all)
        .filter(|&a| {
            (0..=all).all(|v| {
                let result = (v & a != 0) && (v & (all ^ a) != 0);
                (result ^ inverted) == (table >> v & 1 != 0)
            })
        })
        .collect()
}

pub struct Core {
    header: String,
    gates: Vec<Gate>,
    names: Vec<String>,
    instruction: [Net; 32],
    order: Vec<usize>,
    roots: Vec<Net>,
    pub area: f64,
    pub count: usize,
    // For each wire and Boolean value, which instructions can observe it?
    observable: Vec<[Id; 2]>,
    absorption: Vec<Absorption>,
    direct: Vec<[Id; 2]>,
}
pub struct Trim {
    pub adders: usize,
    pub area: f64,
    pub kept: usize,
    live: Vec<bool>,
    fixed: Vec<Option<bool>>,
    absorb: bool,
}

fn nets(re: &Regex, header: &str) -> Vec<String> {
    let mut v = vec![];
    for c in re.captures_iter(header) {
        for n in c[2].split(',').map(str::trim) {
            if let Some(x) = c.get(1) {
                for i in 0..=x.as_str().parse::<u32>().unwrap() {
                    v.push(format!("{n}[{i}]"))
                }
            } else {
                v.push(n.into())
            }
        }
    }
    v
}
impl Core {
    pub fn load(v: &Path, lib: &Path, binding: &Binding, b: &mut Bdd) -> Result<Self> {
        let cells = library(lib)?;
        let file = fs::read_to_string(v)?;
        let top = Regex::new(&format!(r"\bmodule\s+{}\s*\(", binding.module))?;
        ensure!(top.is_match(&file), "expected module {}", binding.module);
        let start = Regex::new(r"(?m)^[ \t]*(?:assign\s+|[a-zA-Z_]\w*\s+[^\s;(]+\s*\(\s*\.)")?
            .find(&file)
            .context("expected flat netlist with named pins")?
            .start();
        let header = file[..start].to_owned();
        let mut names = vec![];
        let mut ids = HashMap::new();
        let mut intern = |s: &str| -> usize {
            *ids.entry(s.to_owned()).or_insert_with(|| {
                names.push(s.to_owned());
                names.len() - 1
            })
        };
        intern("1'b0");
        intern("1'b1");
        let mut roots: Vec<_> = nets(
            &Regex::new(r"\boutput\s+(?:\[(\d+):0\]\s+)?([^;]+);")?,
            &header,
        )
        .iter()
        .map(|s| intern(s))
        .collect();
        // Never allow an unrecognized declaration dialect to produce a
        // vacuous proof with no observable outputs.
        ensure!(
            !roots.is_empty(),
            "no outputs found, expected flat non-ANSI Verilog"
        );
        let mut ready = HashSet::from([0, 1]);
        for s in nets(
            &Regex::new(r"\binput\s+(?:\[(\d+):0\]\s+)?([^;]+);")?,
            &header,
        ) {
            ready.insert(intern(&s));
        }
        let mut instruction = [0; 32];
        for (bit, n) in instruction.iter_mut().enumerate() {
            let key = format!("{}[{bit}]", binding.instruction);
            *n = intern(&key);
            ensure!(ready.contains(n), "missing instruction input {key}");
        }
        let pins = Regex::new(r"\.(\w+)\s*\(\s*([^\s)]+)\s*\)")?;
        let mut gates = vec![];
        for statement in file[start..].split(';') {
            let raw = statement.trim().to_string();
            if raw == "endmodule" || raw.is_empty() {
                continue;
            }
            if let Some(a) = raw.strip_prefix("assign ") {
                let (dst, src) = a.split_once('=').context("assign")?;
                gates.push(Gate {
                    inputs: vec![intern(src.trim())],
                    outputs: vec![(intern(dst.trim()), 2)],
                    raw,
                    area: 0.,
                    state: false,
                });
                continue;
            }
            let typ = raw.split_whitespace().next().unwrap();
            let cell = cells
                .get(typ)
                .with_context(|| format!("unknown cell {typ}"))?;
            let mut inputs = vec![];
            let mut outs = vec![];
            let mut ipins = vec![];
            for c in pins.captures_iter(&raw) {
                let name = c.get(1).unwrap().as_str();
                let wire = intern(&c[2]);
                if let Some(expr) = cell.functions.get(name) {
                    outs.push((wire, expr.as_str()))
                } else {
                    ipins.push(name);
                    inputs.push(wire)
                }
            }
            ensure!(
                !outs.is_empty()
                    && inputs.len() <= 6
                    && outs.len() + inputs.len() == raw.matches('.').count(),
                "unparsed pins {raw}"
            );
            let mut outputs = vec![];
            for (wire, mut f) in outs {
                let t = if cell.state {
                    ready.insert(wire);
                    0
                } else {
                    let t = truth(&mut f, &ipins)?;
                    ensure!(f.trim().is_empty());
                    t
                };
                outputs.push((wire, t))
            }
            ensure!(
                cell.state == binding.state_outputs.contains_key(typ),
                "state classification disagrees for {typ}"
            );
            if cell.state {
                let pins = &binding.state_outputs[typ];
                ensure!(
                    pins.iter().all(|p| cell.functions.contains_key(p))
                        && cell.functions.keys().all(|p| pins.contains(p)),
                    "state output mismatch for {typ}"
                );
                roots.extend_from_slice(&inputs)
            }
            gates.push(Gate {
                raw,
                area: cell.area,
                inputs,
                outputs,
                state: cell.state,
            })
        }
        let mut order = vec![];
        let mut todo: Vec<_> = (0..gates.len()).filter(|&i| !gates[i].state).collect();
        while !todo.is_empty() {
            let n = todo.len();
            todo.retain(|&i| {
                let g = &gates[i];
                if g.inputs.iter().all(|x| ready.contains(x)) {
                    order.push(i);
                    ready.extend(g.outputs.iter().map(|x| x.0));
                    false
                } else {
                    true
                }
            });
            ensure!(
                n != todo.len(),
                "loop or missing driver in {}",
                gates[todo[0]].raw
            )
        }
        for &n in &roots {
            ensure!(
                ready.contains(&n),
                "undriven output or state input {}",
                names[n]
            );
        }
        let mut may = vec![[1, 1]; names.len()];
        may[0] = [1, 0];
        may[1] = [0, 1];
        for i in 0..32 {
            let k = b.bit(i);
            may[instruction[i as usize]] = [b.not(k), k]
        }
        // Widening to unknown is safe. Correlated operands are never assumed independent
        // for proof purposes: the Cartesian product overapproximates possible values.
        for &i in &order {
            let g = &gates[i];
            if b.nodes.len() > 180_000 {
                continue;
            }
            let mut cases = [0; 64];
            cases[0] = 1;
            for (j, &n) in g.inputs.iter().enumerate() {
                for k in 0..1 << j {
                    cases[k + (1 << j)] = b.and(cases[k], may[n][1]);
                    cases[k] = b.and(cases[k], may[n][0]);
                }
            }
            for &(n, t) in &g.outputs {
                let mut pair = [0; 2];
                for (j, &p) in cases.iter().enumerate().take(1 << g.inputs.len()) {
                    let y = (t >> j & 1) as usize;
                    pair[y] = b.or(pair[y], p)
                }
                may[n] = pair
            }
        }
        // Discover B => A from shared OR terms. Every unmatched term of
        // B must be provably low. Keeping a single activation set allows two
        // precomputed care passes, independent of GA population size.
        let mut ors: HashMap<Net, HashSet<Net>> = HashMap::new();
        let mut tables = HashMap::new();
        let mut proposals = Vec::new();
        for &i in &order {
            let g = &gates[i];
            if g.outputs.len() != 1 || g.inputs.len() < 2 {
                continue;
            }
            let (out, table) = g.outputs[0];
            let width = g.inputs.len();
            let mask = u64::MAX >> (64 - (1 << width));
            if table & mask == mask - 1 {
                let mut terms = HashSet::new();
                for &pin in &g.inputs {
                    terms.insert(pin);
                    if let Some(inputs) = ors.get(&pin) {
                        terms.extend(inputs)
                    }
                }
                ors.insert(out, terms);
                continue;
            }
            let mut best = None;
            for &tie in tables
                .entry((width, table))
                .or_insert_with(|| partitions(width, table))
                .iter()
            {
                let mut terms = HashSet::new();
                for (j, &n) in g.inputs.iter().enumerate() {
                    if tie >> j & 1 == 0 {
                        continue;
                    }
                    terms.insert(n);
                    if let Some(xs) = ors.get(&n) {
                        terms.extend(xs)
                    }
                }
                let mut guard = 0;
                let mut shared = false;
                for (j, &n) in g.inputs.iter().enumerate() {
                    if tie >> j & 1 != 0 {
                        continue;
                    }
                    if terms.contains(&n) {
                        shared = true
                    } else {
                        guard = b.or(guard, may[n][1])
                    }
                }
                if !shared || guard == 1 {
                    continue;
                }
                // Prefer a larger redundant cone over a smaller alternative
                // on the same gate. The final area counts shared cells once.
                if best.is_none_or(|(score, _, _)| terms.len() > score) {
                    best = Some((terms.len(), guard, tie))
                }
            }
            if let Some((score, guard, tie)) = best {
                let mut j = 0;
                let replacement = pins
                    .replace_all(&g.raw, |c: &regex::Captures| {
                        if names[out] == c[2] {
                            return c[0].to_owned();
                        }
                        let replace = tie >> j & 1 == 1;
                        j += 1;
                        if replace {
                            format!(".{}(1'b1)", &c[1])
                        } else {
                            c[0].to_owned()
                        }
                    })
                    .into_owned();
                ensure!(j == width, "pin mismatch in absorption");
                proposals.push((
                    score,
                    Absorption {
                        gate: i,
                        guard,
                        tie,
                        replacement,
                    },
                ));
            }
        }
        let key = proposals.iter().max_by_key(|p| p.0).map(|p| p.1.guard);
        let absorption: Vec<_> = proposals
            .into_iter()
            .map(|p| p.1)
            .filter(|p| Some(p.guard) == key || p.guard == 0)
            .collect();
        let mut analyze = |absorb: bool| {
            let mut care = vec![0; names.len()];
            for &n in &roots {
                care[n] = 1
            }
            // Ordered substitution. Earlier pins may already have changed, so only use
            // original values of later pins to prove a controlling value masks a change.
            for &i in order.iter().rev() {
                let g = &gates[i];
                if absorb && let Some(a) = absorption.iter().find(|a| a.gate == i) {
                    for (j, &n) in g.inputs.iter().enumerate() {
                        if a.tie >> j & 1 == 0 {
                            care[n] = 1
                        }
                    }
                    continue;
                }
                let mut pins: Vec<_> = (0..g.inputs.len()).collect();
                pins.sort_by_key(|&j| {
                    let [x, y] = may[g.inputs[j]];
                    if [x, y] == [1, 1] {
                        0
                    } else if b.and(x, y) == 0 {
                        2
                    } else {
                        1
                    }
                });
                for (k, &j) in pins.iter().enumerate() {
                    let n = g.inputs[j];
                    if care[n] == 1 {
                        continue;
                    }
                    if b.nodes.len() > 350_000 {
                        care[n] = 1;
                        continue;
                    }
                    let mut active = 0;
                    for &(dst, t) in &g.outputs {
                        if care[dst] == 0 {
                            continue;
                        }
                        let mut sens = 0;
                        for v in 0..1usize << pins.len() {
                            if v >> j & 1 == 1 || ((t >> v) ^ (t >> (v | (1 << j)))) & 1 == 0 {
                                continue;
                            }
                            let mut possible = 1;
                            for &q in &pins[k + 1..] {
                                possible = b.and(possible, may[g.inputs[q]][v >> q & 1])
                            }
                            sens = b.or(sens, possible);
                            if sens == 1 {
                                break;
                            }
                        }
                        let p = b.and(sens, care[dst]);
                        active = b.or(active, p);
                    }
                    care[n] = b.or(care[n], active)
                }
            }
            may.iter()
                .zip(care)
                .map(|(m, c)| [b.and(m[0], c), b.and(m[1], c)])
                .collect()
        };
        let direct = analyze(false);
        let observable = analyze(true);
        let area = gates.iter().map(|g| g.area).sum();
        let count = gates.iter().filter(|g| g.area > 0.).count();
        Ok(Self {
            header,
            gates,
            names,
            instruction,
            order,
            roots,
            area,
            count,
            observable,
            absorption,
            direct,
        })
    }
    pub fn trim(&self, b: &Bdd, legal: Id) -> Trim {
        let absorb = self
            .absorption
            .iter()
            .all(|a| !b.intersects(legal, a.guard));
        let facts = if absorb {
            &self.observable
        } else {
            &self.direct
        };
        let mut needed = vec![false; self.names.len()];
        let mut fixed = vec![None; needed.len()];
        let mut live: Vec<_> = self.gates.iter().map(|g| g.state).collect();
        for &n in &self.roots {
            needed[n] = true
        }
        let mut cache = HashMap::new();
        for &i in self.order.iter().rev() {
            let g = &self.gates[i];
            for &(n, _) in &g.outputs {
                if !needed[n] {
                    continue;
                }
                let p = facts[n];
                fixed[n] = *cache.entry(p).or_insert_with(|| {
                    if !b.intersects(p[1], legal) {
                        Some(false)
                    } else if !b.intersects(p[0], legal) {
                        Some(true)
                    } else {
                        None
                    }
                });
                live[i] |= fixed[n].is_none()
            }
            if live[i] {
                for &(n, _) in &g.outputs {
                    fixed[n] = None
                }
                let tie = if absorb {
                    self.absorption
                        .iter()
                        .find(|a| a.gate == i)
                        .map_or(0, |a| a.tie)
                } else {
                    0
                };
                for (j, &n) in g.inputs.iter().enumerate() {
                    if tie >> j & 1 == 0 {
                        needed[n] = true
                    }
                }
            }
        }
        let mut area = 0.;
        let mut kept = 0;
        let mut adders = 0;
        for (g, &on) in self.gates.iter().zip(&live) {
            if on && g.area > 0. {
                area += g.area;
                kept += 1;
                adders += g.raw.starts_with("FA_") as usize
            }
        }
        Trim {
            adders,
            area,
            kept,
            live,
            fixed,
            absorb,
        }
    }
    pub fn emit(&self, t: &Trim) -> String {
        let mut s = self.header.clone();
        s.push('\n');
        for (i, g) in self.gates.iter().enumerate() {
            if t.live[i]
                && t.absorb
                && let Some(alt) = self.absorption.iter().find(|a| a.gate == i)
            {
                writeln!(s, "  /* absorbed: {}; */\n  {};", g.raw, alt.replacement).unwrap();
                continue;
            }
            if t.live[i] {
                writeln!(s, "  {};", g.raw).unwrap()
            } else {
                writeln!(s, "  /* isaopt removed: {}; */", g.raw).unwrap();
                for &(n, _) in &g.outputs {
                    if let Some(v) = t.fixed[n] {
                        writeln!(s, "  assign {} = 1'b{};", self.names[n], v as u8).unwrap()
                    }
                }
            }
        }
        s.push_str("endmodule\n");
        s
    }
}

// A second, forward-only proof checks the result of backward pruning. Each
// element of a relation is an instruction set for an (original, new) pair.
// At input/state boundaries both sides receive exactly the same arbitrary
// value. Dropping correlations between different nets can only add behaviors.
impl Core {
    pub fn prove_pairs(&self, b: &Bdd, legal: Id, src: &str) -> Result<String> {
        let t = self.trim(b, legal);
        ensure!(
            self.emit(&t) == src,
            "Verilog differs from the proposed transformation"
        );
        let mut b = b.clone();
        let mut rel = vec![[1, 0, 0, 1]; self.names.len()];
        rel[0] = [1, 0, 0, 0];
        rel[1] = [0, 0, 0, 1];
        for (bit, &n) in self.instruction.iter().enumerate() {
            let id = b.bit(bit as u8);
            rel[n] = [b.not(id), 0, 0, id];
        }
        let mut log = String::new();
        for &i in &self.order {
            let g = &self.gates[i];
            let mut inputs = g.inputs.clone();
            if t.absorb
                && let Some(alt) = self.absorption.iter().find(|a| a.gate == i)
            {
                // With the unmatched selector low, B implies A by OR containment,
                // so !(A & B) == !B on the original side as well.
                ensure!(!b.intersects(legal, alt.guard));
                for (j, n) in inputs.iter_mut().enumerate() {
                    if alt.tie >> j & 1 == 1 {
                        *n = 1
                    }
                }
                writeln!(log, "Proved OR absorption at gate {i}")?;
            }
            // Enumerate feasible pairs of pin vectors. Equal signals only branch
            // twice. The input truth table has at most six columns.
            let mut cases = vec![(0usize, 0usize, 1)];
            for (j, &n) in inputs.iter().enumerate() {
                let mut next = vec![];
                for (x, y, c) in cases {
                    for (v, &a) in rel[n].iter().enumerate() {
                        let q = b.and(c, a);
                        if q != 0 {
                            next.push((x | ((v >> 1) << j), y | ((v & 1) << j), q))
                        }
                    }
                }
                cases = next
            }
            for &(n, table) in &g.outputs {
                let mut pair = [0; 4];
                for &(x, y, c) in &cases {
                    let a = (table >> x & 1) as usize;
                    let z = if t.live[i] {
                        (table >> y & 1) as usize
                    } else {
                        t.fixed[n].unwrap_or(false) as usize
                    };
                    pair[2 * a + z] = b.or(pair[2 * a + z], c);
                }
                rel[n] = pair
            }
            ensure!(b.nodes.len() < 3_000_000, "pair diagram too large");
        }
        for &n in &self.roots {
            ensure!(
                !b.intersects(legal, rel[n][1]) && !b.intersects(legal, rel[n][2]),
                "inconclusive relation for {}",
                self.names[n]
            );
        }
        writeln!(
            log,
            "SUCCESS! No differing pair is reachable on {} output/state pins for any legal input.",
            self.roots.len()
        )?;
        Ok(log)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn implication_uses_truth_rows_and_pin_positions() {
        assert_eq!(partitions(2, 0b0111), vec![1, 2]);
        // (A | C) & B, with B in the middle of the pin list.
        assert_eq!(partitions(3, 0b11001000), vec![2, 5]);
        assert!(partitions(3, 0b11001001).is_empty());
        assert_eq!(partitions(6, 0x01010101010101ff), vec![7, 56]);
    }
}
