//! A sequential noninterference certificate. A taint bit overapproximates
//! whether replacing a resource can change that bit in any cycle. Control
//! values are read from the original model with arbitrary resource results.
//! The actual original behavior is a subset of this nondeterministic model.
use super::{
    Binding, check_fetch, legality,
    netlist::{Bit, Cell, Design},
    run, yosys,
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
    edits: &[String],
    bdd: &Bdd,
    legal: Id,
    dir: &Path,
    end: Instant,
) -> Result<()> {
    check_fetch(bdd, legal)?;
    fs::create_dir_all(dir)?;
    let mut witness = Witness::new(design, binding, edits)?;
    let hdl = witness.emit(bdd, legal)?;
    let mut model = design.abstracted(edits, true)?;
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
    yosys(
        dir,
        "induction-build",
        "read_json induction-model.json\nread_verilog -formal -sv induction.sv\n         prep -top tailor_induction -flatten\nasync2sync\nformalff -clk2ff\nchformal -lower\n         opt -full\ntechmap\nopt -fast\nsimplemap\ndffunmap\naigmap\nsetundef -zero\nopt_clean\n         write_aiger -zinit -B sequential.aig\n",
        end,
    )?;
    let report = run(
        dir,
        "abc",
        &["-c", "read_aiger sequential.aig; fold; pdr"],
        "proof.log",
        end,
    )?;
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
    // The index is assigned at first use. The exported port is sorted by it.
    values: BTreeMap<u32, usize>,
}

impl<'a> Witness<'a> {
    fn new(design: &'a Design, binding: &'a Binding, edits: &[String]) -> Result<Self> {
        let mut cut = HashSet::new();
        for alias in &binding.architectural_state {
            cut.extend(design.range(alias)?);
        }
        let seeds = design.seeds(edits)?;
        let affected = design.reachable(seeds.clone(), &cut, false);
        Ok(Self {
            design,
            binding,
            affected,
            seeds,
            cut,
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
        let tags = bits
            .into_iter()
            .filter(|b| self.affected.contains(b))
            .map(|b| self.tag(b))
            .collect::<BTreeSet<_>>();
        if tags.is_empty() {
            "1'b0".into()
        } else {
            format!("({})", tags.into_iter().collect::<Vec<_>>().join(" | "))
        }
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

    fn cell(&mut self, c: &Cell, state: usize, lines: &mut String, observations: &mut Vec<String>) {
        let affected = |b: &Bit| self.affected.contains(b);
        if c.outputs.iter().all(|b| self.seeds.contains(b)) {
            return;
        }
        if c.state() {
            let d = c.pin("D");
            let q = c.pin("Q");
            let mut state_bits = vec![];
            for (&q, &d) in q.iter().zip(d) {
                if self.cut.contains(&q) && affected(&d) {
                    observations.push(self.tag(d));
                } else if affected(&q) {
                    state_bits.push((self.tag(q), self.tag(d)));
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
            let a = c.pin("A");
            let b = c.pin("B");
            let select_taint = self.any(s.iter().copied());
            for (i, &y) in outputs.iter().enumerate() {
                if !self.affected.contains(&y) {
                    continue;
                }
                let ay = self.tag(a[i]);
                let mut cases = vec![];
                for (j, &s) in s.iter().enumerate() {
                    let input = self.tag(b[i + j * outputs.len()]);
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
        } else {
            // Any unmodeled combinational dependency can propagate
            // disagreement, including carry chains and reconvergence.
            let source = self.any(c.inputs.iter().copied());
            for &out in c.outputs.iter().filter(|b| affected(b)) {
                writeln!(lines, "assign {} = {source};", self.tag(out)).unwrap();
            }
        }
    }

    fn emit(&mut self, bdd: &Bdd, legal: Id) -> Result<String> {
        let mut body = String::new();
        let mut observations = vec![];
        for (i, c) in self.design.cells.values().enumerate() {
            self.cell(c, i, &mut body, &mut observations);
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
        let word = self.vector(&self.design.net(&a.decode_word)?);
        let valid = self.value(self.design.net(&a.decode_valid)?[0]);
        writeln!(
            body,
            "wire fetch_legal, decode_legal;
            instruction_legal u_fetch({},fetch_legal);
            instruction_legal u_decode({word},decode_legal);
            reg past = 0;
            always @(posedge {}) begin
                past <= 1;
                if (!past) assume (!{});
                assume (fetch_legal);
                if ({}) begin
                    if ({valid}) assert (decode_legal);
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

        let ports = self.design.ports.iter().filter(|(n, _)| {
            [&a.clock, &a.reset, &a.instruction, &a.memory.read_data].contains(&n)
        });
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
        if !self.seeds.is_empty() {
            writeln!(
                hdr,
                "(* anyseq *) reg [{}:0] arbitrary;",
                self.seeds.len() - 1
            )
            .unwrap();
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
    use crate::pipeline::Memory;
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
    reg valid, live;
    reg [7:0] product, architect;
    wire hold = dram[31];
    always @(posedge clk or negedge rst) begin
        if (!rst) begin pc<=0; decode<=0; valid<=0; live<=0; architect<=0; end
        else if (!hold) begin
            decode<=inst; valid<=1; pc<=pc+4;
            live<=valid && decode[0];
            if (live) architect<=product;
        end
    end
    wire [7:0] product_next=decode[15:8]*decode[23:16];
    always @(posedge clk) if (!hold)
        product<=product_next;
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
            let proposed = design.resources();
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
