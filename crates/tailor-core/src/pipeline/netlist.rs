//! The JSON port bit IDs are canonical across wire aliases. Keep the original
//! document for Yosys emission and use typed views for analysis.
use super::Binding;
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fs,
    path::Path,
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Bit {
    Net(u32),
    Zero,
    One,
    Undef,
}

fn bit(value: &Value) -> Result<Bit> {
    match value {
        Value::Number(n) => Ok(Bit::Net(n.as_u64().context("invalid wire ID")?.try_into()?)),
        Value::String(s) => match s.as_str() {
            "0" => Ok(Bit::Zero),
            "1" => Ok(Bit::One),
            "x" => Ok(Bit::Undef),
            _ => bail!("unsupported wire value {s}"),
        },
        _ => bail!("invalid wire in Yosys JSON"),
    }
}

fn bits(values: &[Value]) -> Result<Vec<Bit>> {
    values.iter().map(bit).collect()
}

pub fn identifier(name: &str) -> bool {
    let mut cs = name.bytes();
    cs.next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && cs.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

#[derive(Deserialize)]
struct CellJson {
    #[serde(rename = "type")]
    kind: String,
    port_directions: BTreeMap<String, String>,
    connections: BTreeMap<String, Vec<Value>>,
    #[serde(default)]
    parameters: BTreeMap<String, String>,
}

pub struct Cell {
    pub kind: String,
    pub pins: BTreeMap<String, Vec<Bit>>,
    pub inputs: Vec<Bit>,
    pub input_pins: BTreeSet<String>,
    pub outputs: Vec<Bit>,
    pub parameters: BTreeMap<String, String>,
}

impl Cell {
    pub fn state(&self) -> bool {
        matches!(self.kind.as_str(), "$dff" | "$adff")
    }
    pub fn pin(&self, p: &str) -> &[Bit] {
        &self.pins[p]
    }
}

/// A tie changes one consumer pin, leaving its driver and other uses intact.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tie {
    pub cell: String,
    pub pin: String,
    pub index: usize,
    pub value: bool,
    /// Prove the edge unobservable even if its value always differs.
    #[serde(default, skip_serializing_if = "is_false")]
    pub unconditional_taint: bool,
}
fn is_false(value: &bool) -> bool {
    !value
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Edit {
    Remove(String),
    Tie(Tie),
}
impl Edit {
    pub fn removed(&self) -> Option<&str> {
        if let Self::Remove(name) = self {
            Some(name)
        } else {
            None
        }
    }
    pub fn description(&self) -> String {
        match self {
            Self::Remove(n) => format!("Removed: {n}"),
            Self::Tie(t) => format!(
                "Tied {}.{}[{}] to {}",
                t.cell, t.pin, t.index, t.value as u8
            ),
        }
    }
}

#[derive(Deserialize)]
struct Wire {
    bits: Vec<Value>,
}

pub struct Design {
    pub module: String,
    pub raw: Value,
    pub cells: BTreeMap<String, Cell>,
    pub ports: Vec<(String, usize)>,
    pub input_ports: Vec<(String, usize)>,
    names: BTreeMap<String, Wire>,
    protected: BTreeSet<String>,
}

impl Design {
    pub fn load(path: &Path, binding: &Binding) -> Result<Self> {
        let mut raw: Value = serde_json::from_slice(&fs::read(path)?)?;
        let mut top = raw["modules"]
            .as_object_mut()
            .context("missing Yosys modules")?
            .remove(&binding.module)
            .context("missing pipeline module")?;
        ensure!(
            top["memories"].as_object().is_none_or(|m| m.is_empty()),
            "elaborate memories with memory_map"
        );
        let names = serde_json::from_value(top["netnames"].clone())?;
        let raw_cells = top["cells"]
            .as_object_mut()
            .context("missing Yosys cells")?;
        raw_cells.retain(|_, c| c["type"] != "$scopeinfo");
        let mut cells = BTreeMap::new();
        for (name, c) in raw_cells.iter_mut() {
            // One fixed completion for explicit synthesis don't-cares is used
            // by both the proof and the mapper.
            for pin in c["connections"]
                .as_object_mut()
                .context("missing cell connections")?
                .values_mut()
            {
                for b in pin.as_array_mut().context("invalid connection")? {
                    if b == "x" {
                        *b = json!("0");
                    }
                }
            }
            let j: CellJson = serde_json::from_value(c.clone())?;
            ensure!(
                matches!(
                    j.kind.as_str(),
                    "$dff"
                        | "$adff"
                        | "$mux"
                        | "$pmux"
                        | "$add"
                        | "$sub"
                        | "$mul"
                        | "$div"
                        | "$mod"
                        | "$pow"
                        | "$eq"
                        | "$eqx"
                        | "$ne"
                        | "$nex"
                        | "$lt"
                        | "$le"
                        | "$gt"
                        | "$ge"
                        | "$and"
                        | "$or"
                        | "$xor"
                        | "$xnor"
                        | "$not"
                        | "$neg"
                        | "$pos"
                        | "$logic_and"
                        | "$logic_or"
                        | "$logic_not"
                        | "$reduce_and"
                        | "$reduce_or"
                        | "$reduce_xor"
                        | "$reduce_xnor"
                        | "$reduce_bool"
                        | "$shl"
                        | "$shr"
                        | "$sshl"
                        | "$sshr"
                        | "$shift"
                        | "$shiftx"
                        | "$slice"
                        | "$concat"
                ),
                "unsupported word-level pipeline cell {}",
                j.kind
            );
            let pins = j
                .connections
                .iter()
                .map(|(n, v)| Ok((n.clone(), bits(v)?)))
                .collect::<Result<BTreeMap<_, _>>>()?;
            let by_dir = |dir| {
                pins.iter()
                    .filter(|(n, _)| j.port_directions[*n] == dir)
                    .flat_map(|(_, v)| v.iter().copied())
                    .collect()
            };
            let inputs = by_dir("input");
            let outputs = by_dir("output");
            cells.insert(
                name.clone(),
                Cell {
                    kind: j.kind,
                    pins,
                    inputs,
                    input_pins: j
                        .port_directions
                        .iter()
                        .filter(|(_, dir)| *dir == "input")
                        .map(|(pin, _)| pin.clone())
                        .collect(),
                    outputs,
                    parameters: j.parameters,
                },
            );
        }
        let mut ports = Vec::new();
        let mut input_ports = Vec::new();
        for (name, p) in top["ports"].as_object().context("missing ports")? {
            ensure!(identifier(name), "unsupported port name {name}");
            let width = p["bits"].as_array().context("missing port bits")?.len();
            let expect = if [&binding.clock, &binding.reset].contains(&name) {
                ("input", 1)
            } else if [&binding.instruction, &binding.memory.read_data].contains(&name) {
                ("input", 32)
            } else if [
                &binding.memory.fetch_address,
                &binding.memory.data_address,
                &binding.memory.write_data,
            ]
            .contains(&name)
            {
                ("output", 32)
            } else if name == &binding.memory.mode {
                (
                    "output",
                    binding
                        .handshake
                        .as_ref()
                        .map_or(3, |h| h.byte_enables.into()),
                )
            } else if binding
                .handshake
                .as_ref()
                .is_some_and(|h| h.inputs().contains(&name))
            {
                ("input", 1)
            } else if [&binding.memory.read_enable, &binding.memory.write_enable].contains(&name)
                || binding
                    .handshake
                    .as_ref()
                    .is_some_and(|h| &h.fetch_request == name)
            {
                ("output", 1)
            } else {
                bail!("unbound pipeline port {name}");
            };
            ensure!(
                p["direction"] == expect.0 && width == expect.1,
                "bad direction or width of {name}"
            );
            ports.push((name.clone(), width));
            if expect.0 == "input" {
                input_ports.push((name.clone(), width));
            }
        }
        ensure!(
            ports.len() == 10 + if binding.handshake.is_some() { 7 } else { 0 },
            "missing or duplicate pipeline ports"
        );
        let raw = json!({"modules": {binding.module.clone(): top}});
        let mut this = Self {
            module: binding.module.clone(),
            raw,
            cells,
            ports,
            input_ports,
            names,
            protected: BTreeSet::new(),
        };
        ensure!(
            this.net(&binding.decode_word)?.len() == 32
                && this.net(&binding.decode_valid)?.len() == 1,
            "bad decode tap widths"
        );
        if let Some(pc) = binding
            .handshake
            .as_ref()
            .and_then(|h| h.word_aligned_decode_pc.as_ref())
        {
            ensure!(this.net(pc)?.len() == 32, "bad fixed-width decode PC");
        }
        for range in &binding.architectural_state {
            this.range(range)?;
        }
        let flops: HashSet<_> = this
            .cells
            .values()
            .filter(|c| c.state())
            .flat_map(|c| c.pin("Q").iter().copied())
            .collect();
        for name in binding.architectural_state.iter().chain(
            [&binding.decode_word, &binding.decode_valid]
                .into_iter()
                .filter(|_| binding.handshake.is_none()),
        ) {
            ensure!(
                this.range(name)?.iter().all(|b| flops.contains(b)
                    || (binding.handshake.is_some() && matches!(b, Bit::Zero | Bit::One))),
                "pipeline state alias {name} must name registers"
            );
        }
        let clk = this.net(&binding.clock)?;
        let reset = this.net(&binding.reset)?;
        for (name, c) in &this.cells {
            if c.state() {
                ensure!(
                    c.pin("CLK") == clk && c.parameters["CLK_POLARITY"].ends_with('1'),
                    "pipeline state {name} uses a different clock"
                );
                if c.kind == "$adff" {
                    ensure!(
                        c.pin("ARST") == reset
                            && c.parameters["ARST_POLARITY"].ends_with('0')
                            && c.parameters["ARST_VALUE"]
                                .bytes()
                                .all(|b| b == b'0' || b == b'1'),
                        "pipeline state {name} uses unsupported asynchronous reset"
                    );
                }
            }
        }
        let mut driver = HashMap::new();
        for (n, c) in &this.cells {
            for &b in &c.outputs {
                if let Bit::Net(_) = b {
                    ensure!(driver.insert(b, n).is_none(), "multiple drivers on {b:?}");
                }
            }
        }
        let mut todo = Vec::new();
        for n in &binding.protected_controls {
            todo.extend(this.range(n)?);
        }
        let mut seen = HashSet::new();
        while let Some(b) = todo.pop() {
            if !seen.insert(b) {
                continue;
            }
            if let Some(n) = driver.get(&b) {
                let c = &this.cells[*n];
                if !c.state() && this.protected.insert((*n).clone()) {
                    todo.extend(&c.inputs);
                }
            }
        }
        // Synthesis maps this same combinational partition independently of
        // the edited datapath. Raw aliases preserve its external boundaries.
        for name in &this.protected {
            this.raw["modules"][&this.module]["cells"][name]["attributes"]["submod"] =
                json!("tailor_protected");
        }
        Ok(this)
    }

    pub fn net(&self, n: &str) -> Result<Vec<Bit>> {
        bits(
            &self
                .names
                .get(n)
                .with_context(|| format!("missing pipeline alias {n}"))?
                .bits,
        )
    }

    pub fn range(&self, n: &str) -> Result<Vec<Bit>> {
        if let Some((p, s)) = n.strip_suffix(']').and_then(|s| s.rsplit_once('[')) {
            if let Some((lo, hi)) = s.split_once("..") {
                let lo: u8 = lo.parse()?;
                let hi: u8 = hi.parse()?;
                ensure!(lo <= hi, "invalid alias range {n}");
                return (lo..=hi)
                    .map(|i| self.net(&format!("{p}[{i}]")))
                    .collect::<Result<Vec<_>>>()
                    .map(|items| items.into_iter().flatten().collect());
            }
        }
        self.net(n)
    }

    pub fn protected_count(&self) -> usize {
        self.protected.len()
    }

    pub fn resources(&self) -> Vec<String> {
        self.cells
            .iter()
            .filter(|(n, c)| {
                matches!(c.kind.as_str(), "$mul" | "$div" | "$mod" | "$pow")
                    && !self.protected.contains(*n)
            })
            .map(|(n, _)| n.clone())
            .collect()
    }

    /// Structural support across sequential boundaries. Conditional
    /// sensitivity is recovered in the proof, never assumed by this walk.
    pub fn reachable(
        &self,
        mut bits: HashSet<Bit>,
        cut: &HashSet<Bit>,
        stop_at_controls: bool,
    ) -> HashSet<Bit> {
        loop {
            let prior = bits.len();
            for (name, cell) in &self.cells {
                if stop_at_controls && self.protected.contains(name) {
                    continue;
                }
                let reaches = |b: &Bit| bits.contains(b);
                let outputs: Vec<_> = match cell.kind.as_str() {
                    "$dff" | "$adff" => cell
                        .pin("Q")
                        .iter()
                        .zip(cell.pin("D"))
                        .filter_map(|(&q, d)| (reaches(d) && !cut.contains(&q)).then_some(q))
                        .collect(),
                    "$mux" if !reaches(&cell.pin("S")[0]) => cell
                        .pin("Y")
                        .iter()
                        .zip(cell.pin("A").iter().zip(cell.pin("B")))
                        .filter_map(|(&y, (a, b))| (reaches(a) || reaches(b)).then_some(y))
                        .collect(),
                    "$add" | "$sub" | "$mul" => {
                        let first = ["A", "B"]
                            .into_iter()
                            .filter_map(|pin| cell.pin(pin).iter().position(reaches))
                            .min()
                            .unwrap_or(cell.outputs.len());
                        cell.outputs.iter().skip(first).copied().collect()
                    }
                    _ if cell.inputs.iter().any(reaches) => cell.outputs.clone(),
                    _ => vec![],
                };
                bits.extend(outputs.into_iter().filter(|b| matches!(b, Bit::Net(_))));
            }
            if bits.len() == prior {
                return bits;
            }
        }
    }

    pub fn proposals(&self) -> Result<Vec<Vec<String>>> {
        let resources = self.resources();
        if resources.is_empty() {
            return Ok(vec![]);
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for name in &resources {
            groups
                .entry(&self.cells[name].kind)
                .or_default()
                .push(name.clone());
        }
        let mut groups = groups.into_values().collect::<Vec<_>>();
        groups.sort_by_key(|group| std::cmp::Reverse(group.len()));
        let mut proposals = vec![];
        // Keep independent resource types eligible even when another type
        // is still live. Try the union first to capture combined savings.
        for roots in std::iter::once(resources).chain(groups) {
            let reachable = self.reachable(
                self.seeds(roots.iter().map(String::as_str))?,
                &HashSet::new(),
                true,
            );
            let mut expanded = roots.clone();
            expanded.extend(
                self.cells
                    .iter()
                    .filter(|(name, c)| {
                        !self.protected.contains(*name)
                            && matches!(c.kind.as_str(), "$add" | "$sub")
                            && c.inputs.iter().any(|b| reachable.contains(b))
                    })
                    .map(|(n, _)| n.clone()),
            );
            for group in [expanded, roots] {
                if !proposals.contains(&group) {
                    proposals.push(group);
                }
            }
        }
        Ok(proposals)
    }

    /// Bits feeding high positions of an arithmetic consumer may be dead
    /// even when its producer is live. Try natural word boundaries and the
    /// following bit, which can carry into a separately observed flag.
    pub fn precision_proposals(&self, edits: &[Edit]) -> Vec<Vec<Tie>> {
        let removed: HashSet<_> = edits.iter().filter_map(Edit::removed).collect();
        let tied: HashSet<_> = edits
            .iter()
            .filter_map(|edit| match edit {
                Edit::Tie(t) => Some((t.cell.as_str(), t.pin.as_str(), t.index)),
                _ => None,
            })
            .collect();
        let mut products: HashSet<_> = self
            .resources()
            .into_iter()
            .filter(|name| !removed.contains(name.as_str()))
            .flat_map(|name| self.cells[&name].outputs.iter().copied())
            .filter(|b| matches!(b, Bit::Net(_)))
            .collect();
        let mut proposals = vec![];
        for _ in 0..2 {
            // Follow the payload through registers, hold muxes and the
            // bitwise portion of a carry-save adder. Measuring a later
            // arithmetic consumer first keeps the proof's changed cone small.
            loop {
                let before = products.len();
                for (name, cell) in &self.cells {
                    if self.protected(name) || removed.contains(name.as_str()) {
                        continue;
                    }
                    for (index, &out) in cell.outputs.iter().enumerate() {
                        if !matches!(out, Bit::Net(_)) || products.contains(&out) {
                            continue;
                        }
                        let from_product = |pin: &str, i: usize| {
                            !tied.contains(&(name.as_str(), pin, i))
                                && cell.pin(pin).get(i).is_some_and(|b| products.contains(b))
                        };
                        let carries_product = match cell.kind.as_str() {
                            "$dff" | "$adff" => from_product("D", index),
                            "$mux" | "$pmux" => {
                                from_product("A", index)
                                    || (index..cell.pin("B").len())
                                        .step_by(cell.outputs.len())
                                        .any(|i| from_product("B", i))
                            }
                            "$and" | "$or" | "$xor" | "$xnor" => {
                                from_product("A", index) || from_product("B", index)
                            }
                            "$not" => from_product("A", index),
                            _ => false,
                        };
                        if carries_product {
                            products.insert(out);
                        }
                    }
                }
                if products.len() == before {
                    break;
                }
            }
            let mut edges = vec![];
            let mut next = HashSet::new();
            for (name, cell) in &self.cells {
                if !matches!(cell.kind.as_str(), "$add" | "$sub")
                    || self.protected(name)
                    || removed.contains(name.as_str())
                {
                    continue;
                }
                let start = edges.len();
                for pin in &cell.input_pins {
                    for (index, bit) in cell.pin(pin).iter().enumerate() {
                        if products.contains(bit)
                            && !tied.contains(&(name.as_str(), pin.as_str(), index))
                        {
                            edges.push(Tie {
                                cell: name.clone(),
                                pin: pin.clone(),
                                index,
                                value: false,
                                unconditional_taint: true,
                            });
                        }
                    }
                }
                if start != edges.len() {
                    next.extend(
                        cell.outputs
                            .iter()
                            .copied()
                            .filter(|b| matches!(b, Bit::Net(_))),
                    );
                }
            }
            let max = edges.iter().map(|t| t.index).max().unwrap_or(0);
            let mut width = (max + 1).next_power_of_two() / 2;
            let mut round = vec![];
            while width >= 8 {
                for keep in [width, width + 1] {
                    let group: Vec<_> = edges.iter().filter(|t| t.index >= keep).cloned().collect();
                    if !group.is_empty() && !round.contains(&group) && !proposals.contains(&group) {
                        round.push(group);
                    }
                }
                width /= 2;
            }
            round.extend(proposals);
            proposals = round;
            products = next;
        }
        proposals
    }

    pub fn seeds<'a>(&self, names: impl IntoIterator<Item = &'a str>) -> Result<HashSet<Bit>> {
        let mut seeds = HashSet::new();
        for n in names {
            let cell = self
                .cells
                .get(n)
                .with_context(|| format!("unknown edit {n}"))?;
            ensure!(
                matches!(
                    cell.kind.as_str(),
                    "$mul" | "$div" | "$mod" | "$pow" | "$add" | "$sub"
                ) && !self.protected.contains(n),
                "unsupported or protected edit {n}"
            );
            for &b in &cell.outputs {
                if let Bit::Net(_) = b {
                    seeds.insert(b);
                }
            }
        }
        Ok(seeds)
    }

    pub fn protected(&self, name: &str) -> bool {
        self.protected.contains(name)
    }

    pub fn can_tie(&self, name: &str, cell: &Cell, pin: &str) -> bool {
        !self.protected(name) && (!cell.state() || pin == "D") && cell.input_pins.contains(pin)
    }

    /// Collect pin substitutions whose input value follows directly from
    /// the global instruction-bus contract, without pipeline reachability.
    pub fn input_constants(
        &self,
        binding: &Binding,
        bdd: &crate::bdd::Bdd,
        legal: crate::bdd::Id,
    ) -> Result<Vec<Edit>> {
        if legal == 0
            || !binding
                .handshake
                .as_ref()
                .is_some_and(|h| h.legal_bus_values)
        {
            return Ok(vec![]);
        }
        let words = self.net(&binding.instruction)?;
        let constants: HashMap<_, _> = words
            .iter()
            .enumerate()
            .filter_map(|(index, &b)| bdd.constant_bit(legal, index as u8).map(|value| (b, value)))
            .collect();
        let mut edits = vec![];
        for (name, cell) in &self.cells {
            for pin in cell
                .input_pins
                .iter()
                .filter(|pin| self.can_tie(name, cell, pin))
            {
                for (index, bit) in cell.pin(pin).iter().enumerate() {
                    if let Some(&value) = constants.get(bit) {
                        edits.push(Edit::Tie(Tie {
                            cell: name.clone(),
                            pin: pin.clone(),
                            index,
                            value,
                            unconditional_taint: false,
                        }));
                    }
                }
            }
        }
        Ok(edits)
    }

    pub fn validate_edits(&self, edits: &[Edit]) -> Result<()> {
        self.seeds(edits.iter().filter_map(Edit::removed))?;
        let mut positions = HashSet::new();
        for e in edits {
            let Edit::Tie(t) = e else {
                continue;
            };
            let cell = self
                .cells
                .get(&t.cell)
                .with_context(|| format!("unknown edited cell {}", t.cell))?;
            ensure!(
                self.can_tie(&t.cell, cell, &t.pin),
                "tie on protected logic, a non-input pin, or a state control of {}",
                t.cell
            );
            cell.pins
                .get(&t.pin)
                .and_then(|bits| bits.get(t.index))
                .context("invalid tie location")?;
            ensure!(
                positions.insert((&t.cell, &t.pin, t.index)),
                "multiple ties on the same input"
            );
        }
        Ok(())
    }

    pub fn abstracted(&self, edits: &[Edit]) -> Result<Value> {
        self.validate_edits(edits)?;
        let mut raw = self.raw.clone();
        substitute(&mut raw, &self.module, edits, false)?;
        Ok(raw)
    }

    /// Make already-observed architectural state arbitrary between edges.
    /// The witness still checks every cut flop's D, so induction establishes
    /// equality even though the reference values no longer follow their D.
    pub fn cut_reference_state(&self, raw: &mut Value, cut: &HashSet<Bit>) -> Result<usize> {
        let top = &mut raw["modules"][&self.module];
        let mut ports = top["ports"]["tailor_free"]["bits"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        let before = ports.len();
        let next = top["netnames"]
            .as_object()
            .context("missing nets")?
            .values()
            .flat_map(|n| n["bits"].as_array().into_iter().flatten())
            .filter_map(Value::as_u64)
            .max()
            .unwrap_or(1)
            + 1;
        for (name, cell) in self.cells.iter().filter(|(_, c)| c.state()) {
            for (index, bit) in cell.pin("Q").iter().enumerate() {
                if cut.contains(bit)
                    && let Bit::Net(n) = bit
                {
                    let id = next + (ports.len() - before) as u64;
                    top["cells"][name]["connections"]["Q"][index] = json!(id);
                    ports.push(json!(n));
                }
            }
        }
        let width = ports.len() - before;
        if width != 0 {
            top["ports"]["tailor_free"] = json!({"direction":"input","bits":ports});
            top["netnames"]["tailor_free"] = json!({"hide_name":0,"bits":ports,"attributes":{}});
        }
        Ok(width)
    }

    /// Model all expensive resource results as arbitrary for the witness.
    /// Unedited resources still propagate taint from their inputs. Abstracting
    /// their clean values only widens the possible control histories.
    pub fn abstract_reference(&self, edits: &[Edit]) -> Result<(Value, usize)> {
        self.validate_edits(edits)?;
        let mut raw = self.raw.clone();
        let mut resources = self
            .cells
            .iter()
            .filter(|(_, c)| expensive(c))
            .map(|(n, _)| Edit::Remove(n.clone()))
            .collect::<Vec<_>>();
        for edit in edits.iter().filter(|e| e.removed().is_some()) {
            if !resources.contains(edit) {
                resources.push(edit.clone());
            }
        }
        let count = substitute(&mut raw, &self.module, &resources, true)?;
        Ok((raw, count))
    }
}

fn expensive(cell: &Cell) -> bool {
    matches!(cell.kind.as_str(), "$mul" | "$div" | "$mod" | "$pow")
}

/// Apply edits to either export of the same elaborated design. Yosys can
/// renumber wires when it extracts the protected partition.
pub fn substitute(raw: &mut Value, module: &str, edits: &[Edit], symbolic: bool) -> Result<usize> {
    let top = &mut raw["modules"][module];
    let cells = top["cells"].as_object_mut().context("missing cells")?;
    let mut seeds = HashSet::new();
    for n in edits.iter().filter_map(Edit::removed) {
        let cell = cells
            .remove(n)
            .with_context(|| format!("missing or protected edit cell {n}"))?;
        for (name, p) in cell["connections"]
            .as_object()
            .context("bad edit connections")?
        {
            if cell["port_directions"][name] == "output" {
                seeds.extend(
                    p.as_array()
                        .context("bad edit output")?
                        .iter()
                        .filter_map(Value::as_u64),
                );
            }
        }
    }
    let count = seeds.len();
    if symbolic {
        let mut s = seeds.into_iter().collect::<Vec<_>>();
        s.sort_unstable();
        if !s.is_empty() {
            top["ports"]["tailor_free"] = json!({"direction":"input","bits":s});
            top["netnames"]["tailor_free"] = json!({"hide_name":0,"bits":s,"attributes":{}});
        }
    } else {
        for e in edits {
            let Edit::Tie(t) = e else {
                continue;
            };
            let cell = cells
                .get_mut(&t.cell)
                .context("tie targets a removed or protected cell")?;
            ensure!(
                cell["port_directions"][&t.pin] == "input",
                "tie must target an input"
            );
            let pin = cell["connections"][&t.pin]
                .as_array_mut()
                .and_then(|p| p.get_mut(t.index))
                .context("missing tie location")?;
            *pin = constant(t.value);
        }
        let replace = |wire: &mut Value| {
            if wire.as_u64().is_some_and(|b| seeds.contains(&b)) {
                *wire = constant(false);
            }
        };
        for c in cells.values_mut() {
            for pin in c["connections"].as_object_mut().unwrap().values_mut() {
                pin.as_array_mut().unwrap().iter_mut().for_each(replace);
            }
        }
        for key in ["ports", "netnames"] {
            for wire in top[key].as_object_mut().unwrap().values_mut() {
                wire["bits"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .for_each(replace);
            }
        }
    }
    Ok(count)
}
fn constant(v: bool) -> Value {
    json!(if v { "1" } else { "0" })
}
