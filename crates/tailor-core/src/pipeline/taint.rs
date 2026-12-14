//! A sequential noninterference certificate. A taint bit overapproximates
//! whether replacing a resource can change that bit in any cycle. Control
//! values are read from the original model with arbitrary resource results.
//! The actual original behavior is a subset of this nondeterministic model.
use super::{
    Binding, formal_aig, legality,
    netlist::{Bit, Cell, Design, Edit, Tie},
    run,
};
use crate::bdd::{Bdd, Id};
use anyhow::{Result, ensure};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    fmt::Write,
    fs,
    path::Path,
    time::Instant,
};

pub fn certify(
    design: &Design,
    binding: &Binding,
    edits: &[Edit],
    bdd: &Bdd,
    legal: Id,
    dir: &Path,
    end: Instant,
) -> Result<()> {
    ensure!(legal != 0, "pipeline proof requires a nonempty policy");
    fs::create_dir_all(dir)?;
    let mut witness = Witness::new(design, binding, edits)?;
    let (mut model, mut free_width) = design.abstract_reference(edits)?;
    if binding
        .handshake
        .as_ref()
        .is_some_and(|h| h.legal_at_decode)
    {
        let mut architecture = HashSet::new();
        for alias in &binding.architectural_state {
            architecture.extend(design.range(alias)?);
        }
        free_width += design.cut_reference_state(&mut model, &architecture)?;
    }
    let hdl = witness.emit(bdd, legal, free_width)?;
    let top = &mut model["modules"][&design.module];
    if !witness.values.is_empty() {
        let vals =
            json!({"direction":"output","bits":witness.values.keys().copied().collect::<Vec<_>>()});
        top["ports"]["tailor_values"] = vals;
        top["netnames"]["tailor_values"] =
            json!({"hide_name":0,"bits":top["ports"]["tailor_values"]["bits"],"attributes":{}});
    }
    crate::write(&dir.join("induction-model.json"), &model)?;
    fs::write(dir.join("induction.sv"), hdl)?;
    formal_aig(
        dir,
        "read_json induction-model.json\nread_verilog -formal -sv induction.sv",
        "tailor_induction",
        end,
    )?;
    // ABC refines the abstraction against the same sequential witness.
    // Large handshake controllers benefit from reasoning over fewer flops.
    let tactic = if binding.handshake.is_some() {
        "pdr -t"
    } else {
        "pdr"
    };
    let command = format!("read_aiger sequential.aig; fold; {tactic}");
    let report = run(dir, "abc", &["-c", &command], "proof.log", end)?;
    ensure!(
        report.contains("Property proved.") && !report.contains("was asserted"),
        "pipeline proof did not certify the proposed edits, see {}/proof.log",
        dir.display()
    );
    Ok(())
}

struct Witness<'a> {
    design: &'a Design,
    binding: &'a Binding,
    affected: HashSet<Bit>,
    seeds: HashSet<Bit>,
    cut: HashSet<Bit>,
    ties: BTreeMap<(&'a str, &'a str, usize), &'a Tie>,
    // The index is assigned at first use. The exported port is sorted by it.
    values: BTreeMap<u32, usize>,
}

impl<'a> Witness<'a> {
    fn new(design: &'a Design, binding: &'a Binding, edits: &'a [Edit]) -> Result<Self> {
        let mut cut = HashSet::new();
        for alias in &binding.architectural_state {
            cut.extend(design.range(alias)?);
        }
        design.validate_edits(edits)?;
        let seeds = design.seeds(edits.iter().filter_map(Edit::removed))?;
        let mut affected = seeds.clone();
        let mut ties = BTreeMap::new();
        for e in edits {
            if let Edit::Tie(t) = e {
                ties.insert((t.cell.as_str(), t.pin.as_str(), t.index), t);
                let cell = &design.cells[&t.cell];
                if cell.state() {
                    let q = cell.pin("Q")[t.index];
                    if matches!(q, Bit::Net(_)) && !cut.contains(&q) {
                        affected.insert(q);
                    }
                } else {
                    let first = if matches!(cell.kind.as_str(), "$add" | "$sub" | "$mul") {
                        t.index
                    } else {
                        0
                    };
                    affected.extend(
                        cell.outputs
                            .iter()
                            .skip(first)
                            .copied()
                            .filter(|b| matches!(b, Bit::Net(_))),
                    );
                }
            }
        }
        if binding
            .handshake
            .as_ref()
            .is_some_and(|h| h.legal_at_decode)
        {
            // Share small control registers across the two machines and
            // prove their next values equal. This makes control equality
            // an inductive invariant instead of rediscovering it after
            // taint has traversed queues and feedback paths.
            for cell in design
                .cells
                .values()
                .filter(|c| c.state() && c.pin("Q").len() <= 4)
            {
                cut.extend(cell.pin("Q").iter().copied());
            }
        }
        let affected = design.reachable(affected, &cut, false);
        Ok(Self {
            design,
            binding,
            affected,
            seeds,
            cut,
            ties,
            values: BTreeMap::new(),
        })
    }

    fn tag(&self, bit: Bit) -> String {
        match bit {
            Bit::Net(n) if self.affected.contains(&bit) => format!("t{n}"),
            _ => "1'b0".into(),
        }
    }

    fn any(&self, bits: impl IntoIterator<Item = Bit>) -> String {
        Self::tags_or(bits.into_iter().map(|b| self.tag(b)))
    }

    fn value(&mut self, bit: Bit) -> String {
        match bit {
            Bit::Net(n) => {
                let index = self.values.len();
                format!("actual[{}]", self.values.entry(n).or_insert(index))
            }
            Bit::One => "1'b1".into(),
            _ => "1'b0".into(),
        }
    }

    fn vector(&mut self, bits: &[Bit]) -> String {
        format!(
            "{{{}}}",
            bits.iter()
                .rev()
                .map(|&b| self.value(b))
                .collect::<Vec<_>>()
                .join(", ")
        )
    }

    fn pin_tag(&mut self, name: &str, c: &Cell, pin: &str, index: usize) -> String {
        let bit = c.pin(pin)[index];
        let from_source = self.tag(bit);
        if let Some(tie) = self.ties.get(&(name, pin, index)).copied() {
            // Width cuts are proposed only where the value looks unused.
            // Avoid pulling the upstream arithmetic into this witness.
            if tie.unconditional_taint {
                return "1'b1".into();
            }
            let original = self.value(bit);
            // Even if its upstream driver is changed, the original value
            // and the fixed value determine this edge's disagreement.
            format!("({original} ^ 1'b{})", tie.value as u8)
        } else {
            from_source
        }
    }

    fn tags_or(tags: impl IntoIterator<Item = String>) -> String {
        let tags = tags
            .into_iter()
            .filter(|s| s != "1'b0")
            .collect::<BTreeSet<_>>();
        if tags.is_empty() {
            "1'b0".into()
        } else {
            format!("({})", tags.into_iter().collect::<Vec<_>>().join(" | "))
        }
    }

    // A controlling operand masks a difference only when its own value
    // cannot also change. Binary taint can otherwise flow through both inputs.
    fn gate_tag(&mut self, name: &str, c: &Cell, index: usize) -> Option<String> {
        let kind = c.kind.as_str();
        if !matches!(kind, "$and" | "$or" | "$xor" | "$xnor" | "$not") {
            return None;
        }
        let a = *c.pin("A").get(index)?;
        let ta = self.pin_tag(name, c, "A", index);
        if kind == "$not" {
            return Some(ta);
        }
        let b = *c.pin("B").get(index)?;
        let tb = self.pin_tag(name, c, "B", index);
        if matches!(kind, "$xor" | "$xnor") || (ta == "1'b0" && tb == "1'b0") {
            return Some(Self::tags_or([ta, tb]));
        }
        let mask = if kind == "$and" { "" } else { "!" };
        let mut terms = vec![];
        if ta != "1'b0" {
            terms.push(format!("({ta} & ({mask}{} | {tb}))", self.value(b)));
        }
        if tb != "1'b0" {
            terms.push(format!("({tb} & ({mask}{} | {ta}))", self.value(a)));
        }
        Some(Self::tags_or(terms))
    }

    fn cell(
        &mut self,
        name: &str,
        c: &Cell,
        state: usize,
        lines: &mut String,
        observations: &mut Vec<String>,
        during_reset: &mut Vec<String>,
    ) {
        if c.outputs.iter().all(|b| self.seeds.contains(b)) {
            return;
        }
        if c.state() {
            let mut state_bits = vec![];
            for (i, &q) in c.pin("Q").iter().enumerate() {
                let d = self.pin_tag(name, c, "D", i);
                if self.cut.contains(&q) && d != "1'b0" {
                    // A synchronous flop still samples D while reset is
                    // asserted. Only an asynchronous reset masks this cut.
                    if c.kind == "$adff" {
                        observations.push(d);
                    } else {
                        during_reset.push(d);
                    }
                } else if self.affected.contains(&q) {
                    state_bits.push((self.tag(q), d));
                }
            }
            if !state_bits.is_empty() {
                let width = state_bits.len();
                let q = state_bits
                    .iter()
                    .map(|(q, _)| q.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                let d = state_bits
                    .iter()
                    .map(|(_, d)| d.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                // Shared initial state is sufficient. The physical reset
                // kills disagreement in asynchronously reset state too.
                writeln!(lines, "reg [{}:0] s{state} = 0;", width - 1).unwrap();
                writeln!(lines, "assign {{{q}}} = s{state};").unwrap();
                let clk = &self.binding.clock;
                let rst = &self.binding.reset;
                if c.kind == "$adff" {
                    writeln!(lines,"always @(posedge {clk} or negedge {rst}) if (!{rst}) s{state} <= 0; else s{state} <= {{{d}}};").unwrap();
                } else {
                    writeln!(lines, "always @(posedge {clk}) s{state} <= {{{d}}};").unwrap();
                }
            }
        } else if matches!(c.kind.as_str(), "$mux" | "$pmux") {
            let s = c.pin("S");
            let outputs = c.pin("Y");
            let select_taint = Self::tags_or((0..s.len()).map(|i| self.pin_tag(name, c, "S", i)));
            for (i, &y) in outputs.iter().enumerate() {
                if !self.affected.contains(&y) {
                    continue;
                }
                let ay = self.pin_tag(name, c, "A", i);
                let mut cases = vec![];
                for (j, &s) in s.iter().enumerate() {
                    let input = self.pin_tag(name, c, "B", i + j * outputs.len());
                    if input != "1'b0" {
                        cases.push(format!("({} & {input})", self.value(s)));
                    }
                }
                if ay != "1'b0" {
                    let active = s
                        .iter()
                        .map(|&s| self.value(s))
                        .collect::<Vec<_>>()
                        .join(" | ");
                    cases.push(format!("(!({active}) & {ay})"));
                }
                cases.push(select_taint.clone());
                writeln!(lines, "assign {} = {};", self.tag(y), cases.join(" | ")).unwrap();
            }
        } else if matches!(c.kind.as_str(), "$add" | "$sub" | "$mul") {
            // Modular arithmetic only carries from low bits to high bits.
            // Sign extension reuses a lower input bit, already in the prefix.
            let mut prefix = "1'b0".to_string();
            for (index, &out) in c.outputs.iter().enumerate() {
                let tags = ["A", "B"].into_iter().filter_map(|pin| {
                    (index < c.pin(pin).len()).then(|| self.pin_tag(name, c, pin, index))
                });
                let tag = Self::tags_or(std::iter::once(prefix.clone()).chain(tags));
                if tag != prefix {
                    let next = format!("prefix_{state}_{index}");
                    writeln!(lines, "wire {next} = {tag};").unwrap();
                    prefix = next;
                }
                if self.affected.contains(&out) {
                    writeln!(lines, "assign {} = {prefix};", self.tag(out)).unwrap();
                }
            }
        } else {
            // Any unmodeled combinational dependency can propagate
            // disagreement, including carry chains and reconvergence.
            let source = Self::tags_or(
                c.input_pins
                    .iter()
                    .flat_map(|pin| (0..c.pin(pin).len()).map(move |i| (pin, i)))
                    .map(|(p, i)| self.pin_tag(name, c, p, i)),
            );
            for (index, &out) in c.outputs.iter().enumerate() {
                if self.affected.contains(&out) {
                    let tag = self.gate_tag(name, c, index);
                    let expression = tag.as_deref().unwrap_or(&source);
                    writeln!(lines, "assign {} = {expression};", self.tag(out)).unwrap();
                }
            }
        }
    }

    fn emit(&mut self, bdd: &Bdd, legal: Id, free_width: usize) -> Result<String> {
        let mut body = String::new();
        let mut observations = vec![];
        let mut during_reset = vec![];
        for (i, (name, c)) in self.design.cells.iter().enumerate() {
            self.cell(name, c, i, &mut body, &mut observations, &mut during_reset);
        }
        let a = self.binding;
        for n in a.protected_controls.iter().chain([
            &a.memory.fetch_address,
            &a.memory.read_enable,
            &a.memory.write_enable,
        ]) {
            observations.push(self.any(self.design.range(n)?));
        }
        let addr = self.any(
            self.design
                .net(&a.memory.data_address)?
                .into_iter()
                .chain(self.design.net(&a.memory.mode)?),
        );
        let store = self.any(self.design.net(&a.memory.write_data)?);
        let rd = self.value(self.design.net(&a.memory.read_enable)?[0]);
        let wr = self.value(self.design.net(&a.memory.write_enable)?[0]);
        let decode = self.design.net(&a.decode_word)?;
        let decode_taint = self.any(decode.iter().copied());
        let word = self.vector(&decode);
        let valid_bits = self.design.net(&a.decode_valid)?;
        let valid = self.value(valid_bits[0]);
        observations.push(self.any(valid_bits));
        let fetch = if let Some(h) = &a.handshake {
            let bits = self.design.net(&h.fetch_request)?;
            observations.push(self.any(bits.iter().copied()));
            self.value(bits[0])
        } else {
            "1'b1".into()
        };
        let (queue, mut assumptions) = a.assumptions(&fetch, &format!("{rd} || {wr}"));
        if let Some(pc) = a
            .handshake
            .as_ref()
            .and_then(|h| h.word_aligned_decode_pc.as_ref())
        {
            let pc = self.design.net(pc)?;
            observations.push(self.any(pc.iter().copied()));
            writeln!(
                assumptions,
                "if ({} && {valid}) assume ({} == 2'b00);",
                a.reset,
                self.vector(&pc[..2])
            )
            .unwrap();
        }
        let assume_decode = a.handshake.as_ref().is_some_and(|h| h.legal_at_decode);
        let decode_check = if assume_decode {
            format!("if ({} && {valid}) assume (decode_legal);", a.reset)
        } else {
            format!("if ({} && {valid}) assert (decode_legal);", a.reset)
        };
        let always = Self::tags_or(during_reset);
        writeln!(
            body,
            "{queue}
            wire fetch_legal, decode_legal;
            instruction_legal u_fetch({},fetch_legal);
            instruction_legal u_decode({word},decode_legal);
            reg past = 0;
            always @(posedge {}) begin
                past <= 1;
                if (!past) assume (!{});
                {assumptions}
                {decode_check}
                assert (!{always});
                if ({}) begin
                    if ({valid}) assert (!{decode_taint});
                    assert (!({}));
                    if ({rd} || {wr}) assert (!{addr});
                    if ({wr}) assert (!{store});
                end
            end",
            a.instruction,
            a.clock,
            a.reset,
            a.reset,
            observations.join(" | ")
        )
        .unwrap();

        let ports = self.design.input_ports.iter();
        let mut hdr = format!(
            "module tailor_induction({});\n",
            ports
                .clone()
                .map(|(n, w)| format!("input [{}:0] {n}", w - 1))
                .collect::<Vec<_>>()
                .join(", ")
        );
        // Normalize port ordering by net ID and derive the same compact signal
        // indices for the expressions above.
        let mut indexed = self
            .values
            .iter()
            .map(|(&n, &i)| (i, n))
            .collect::<Vec<_>>();
        indexed.sort_unstable();
        let mut connect = ports.map(|(n, _)| format!(".{n}({n})")).collect::<Vec<_>>();
        if !indexed.is_empty() {
            let w = indexed.len();
            writeln!(hdr, "wire [{}:0] value_port;", w - 1).unwrap();
            writeln!(hdr, "wire [{}:0] actual;", w - 1).unwrap();
            for (order, (net, _)) in self.values.iter().enumerate() {
                writeln!(
                    hdr,
                    "assign actual[{}]=value_port[{order}];",
                    self.values[net]
                )
                .unwrap();
            }
            connect.push(".tailor_values(value_port)".into());
        }
        if free_width != 0 {
            writeln!(hdr, "(* anyseq *) reg [{}:0] arbitrary;", free_width - 1).unwrap();
            connect.push(".tailor_free(arbitrary)".into());
        }
        writeln!(hdr, "{} reference_core({});", a.module, connect.join(", ")).unwrap();
        for b in self.affected.iter().copied().collect::<BTreeSet<_>>() {
            writeln!(hdr, "wire {};", self.tag(b)).unwrap();
            if self.seeds.contains(&b) {
                writeln!(hdr, "assign {} = 1'b1;", self.tag(b)).unwrap();
            }
        }
        Ok(format!("{hdr}{body}endmodule\n{}", legality(bdd, legal)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::{Memory, yosys};
    use std::{process::Command, time::Duration};

    #[test]
    fn sequential_certificate_keeps_a_stalled_live_product() -> Result<()> {
        if ["yosys", "abc"]
            .iter()
            .any(|tool| Command::new(tool).arg("-h").output().is_err())
        {
            return Ok(());
        }
        let dir =
            std::env::temp_dir().join(format!("tailor-pipeline-proof-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let test = (|| {
            // A multiply is admitted by bit zero. Both registers hold across
            // a stall and an idle register can hold an arbitrary product.
            fs::write(
                dir.join("fixture.v"),
                r#"
module demo(input clk,rst,input [31:0] inst,dram,
            output reg [31:0] pc,output [31:0] addr,data,
            output [2:0] mode, output read,write);
    reg [31:0] decode;
    reg valid, live, wide;
    reg [15:0] product;
    reg [7:0] architect;
    wire hold = dram[31];
    always @(posedge clk or negedge rst) begin
        if (!rst) begin pc<=0; decode<=0; valid<=0; live<=0; wide<=0; architect<=0; end
        else if (!hold) begin
            decode<=inst; valid<=1; pc<=pc+4;
            live<=valid && decode[0];
            wide<=decode[1];
            if (live) architect<=wide ? product[15:8] : product[7:0];
        end
    end
    wire [7:0] operand=decode[0] ? decode[15:8] : 8'h00;
    wire [15:0] product_next=operand*decode[23:16];
    always @(posedge clk) if (!hold)
        product<=product_next + {8'b0,dram[7:0]};
    assign addr=0;
    assign mode=2;
    assign data={24'b0,architect};
    assign read=0;
    assign write=live && !hold;
endmodule
"#,
            )?;
            let end = Instant::now() + Duration::from_secs(45);
            yosys(
                &dir,
                "import",
                "read_verilog fixture.v\nproc\nopt_expr\nopt_clean\nwrite_json design.json\n",
                end,
            )?;
            let binding = Binding {
                module: "demo".into(),
                clock: "clk".into(),
                reset: "rst".into(),
                instruction: "inst".into(),
                decode_word: "decode".into(),
                decode_valid: "valid".into(),
                architectural_state: vec!["architect".into()],
                protected_controls: vec!["hold".into(), "write".into()],
                handshake: None,
                memory: Memory {
                    fetch_address: "pc".into(),
                    data_address: "addr".into(),
                    read_data: "dram".into(),
                    write_data: "data".into(),
                    mode: "mode".into(),
                    read_enable: "read".into(),
                    write_enable: "write".into(),
                },
            };
            let design = Design::load(&dir.join("design.json"), &binding)?;
            let proposed = design
                .resources()
                .into_iter()
                .map(Edit::Remove)
                .collect::<Vec<_>>();
            let mut invalid = binding.clone();
            invalid.decode_valid = "hold".into();
            assert!(Design::load(&dir.join("design.json"), &invalid).is_err());

            assert_eq!(proposed.len(), 1);
            let mut bdd = Bdd::new();
            let legal = bdd.cube(1, 0);
            certify(
                &design,
                &binding,
                &proposed,
                &bdd,
                legal,
                &dir.join("disabled"),
                end,
            )?;
            assert!(
                certify(
                    &design,
                    &binding,
                    &proposed,
                    &bdd,
                    1,
                    &dir.join("live"),
                    end
                )
                .is_err()
            );
            // Exclude one operand bit only when the multiply is selected.
            // Multiplication with other operand bits stays legal.
            let blocked = bdd.cube(0x101, 0x101);
            let scoped = bdd.not(blocked);
            let fields = crate::pipeline::fields::Fields::discover(&design, &binding, &mut bdd, 1)?;
            let narrowed = fields
                .for_policy(&bdd, scoped)
                .into_iter()
                .map(Edit::Tie)
                .collect::<Vec<_>>();
            assert!(!narrowed.is_empty());
            certify(
                &design,
                &binding,
                &narrowed,
                &bdd,
                scoped,
                &dir.join("field"),
                end,
            )?;
            assert!(
                certify(
                    &design,
                    &binding,
                    &narrowed,
                    &bdd,
                    1,
                    &dir.join("field-live"),
                    end
                )
                .is_err()
            );
            // The lower byte still uses multiplication and addition.
            // Cutting higher operand bits must preserve its carry chain.
            let precision = design.precision_proposals(&[]);
            let edits = precision[0]
                .iter()
                .cloned()
                .map(Edit::Tie)
                .collect::<Vec<_>>();
            assert!(precision[0].iter().all(|tie| tie.index >= 8));
            let short = bdd.cube(2, 0);
            certify(
                &design,
                &binding,
                &edits,
                &bdd,
                short,
                &dir.join("short"),
                end,
            )?;
            assert!(certify(&design, &binding, &edits, &bdd, 1, &dir.join("wide"), end).is_err());
            assert!(fs::read_to_string(dir.join("wide/proof.log"))?.contains("was asserted"));
            // An output that drives a protected port is never an edit root.
            let mut changed = binding.clone();
            changed.protected_controls.push("product_next".into());
            let limited = Design::load(&dir.join("design.json"), &changed)?;
            assert!(limited.resources().is_empty());
            Ok(())
        })();
        if test.is_ok() {
            fs::remove_dir_all(&dir)?;
        }
        test
    }
}
