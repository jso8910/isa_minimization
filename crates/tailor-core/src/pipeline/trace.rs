//! Look for policy-dependent constants past the decode stage. Simulation
//! only prioritizes edits. An unbounded proof still decides what is safe.
use super::{
    Binding, formal_aig, legality,
    netlist::{Bit, Design, Edit, Tie},
    run, yosys,
};
use crate::bdd::{Bdd, Id, Node};
use anyhow::{Context, Result, ensure};
use rand::{Rng, SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{
    collections::{BTreeMap, HashSet},
    fmt::Write,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

const CYCLES: usize = 4096;
const EPISODE: usize = 256;

pub struct Discovery {
    dir: PathBuf,
    uses: BTreeMap<u32, Vec<Tie>>,
    base: Vec<Option<bool>>,
}

impl Discovery {
    pub fn new(
        design: &Design,
        binding: &Binding,
        bdd: &Bdd,
        base: Id,
        dir: PathBuf,
        end: Instant,
    ) -> Result<Option<Self>> {
        let mut uses = BTreeMap::<_, Vec<_>>::new();
        for (name, cell) in &design.cells {
            for pin in cell
                .input_pins
                .iter()
                .filter(|p| design.can_tie(name, cell, p))
            {
                for (index, bit) in cell.pin(pin).iter().enumerate() {
                    if let Bit::Net(net) = *bit {
                        uses.entry(net).or_default().push(Tie {
                            cell: name.clone(),
                            pin: pin.clone(),
                            index,
                            value: false,
                            unconditional_taint: false,
                        });
                    }
                }
            }
        }
        if uses.is_empty() {
            return Ok(None);
        }
        fs::create_dir_all(&dir)?;
        let mut raw = design.raw.clone();
        let top = &mut raw["modules"][&design.module];
        let bits = uses.keys().copied().collect::<Vec<_>>();
        let output = (0_u32..)
            .map(|i| format!("tailor_trace_{i}"))
            .find(|port| top["netnames"].get(port).is_none() && top["ports"].get(port).is_none())
            .context("could not name trace port")?;
        top["ports"][&output] = json!({"direction":"output","bits":bits});
        top["netnames"][&output] = json!({"hide_name":0,"bits":bits,"attributes":{}});
        crate::write(&dir.join("trace-core.json"), &raw)?;
        yosys(
            &dir,
            "trace-source",
            "read_json trace-core.json\nwrite_verilog -noattr trace-core.v\n",
            end,
        )?;
        let width = uses.len();
        // Samples span multiple reset episodes. Mask out the initial fill
        // slots so uninitialized datapath flops don't hide every proposal.
        fs::write(
            dir.join("trace-tb.v"),
            format!(
                r#"module tailor_trace_tb;
    reg clk, rst;
    reg [63:0] stimulus [0:{last}];
    reg [31:0] inst, data;
    wire [{high}:0] observed;
    reg [{high}:0] ones = 0, zeros = 0;
    integer i;
    {module} dut(.{clock}(clk), .{reset}(rst), .{instruction}(inst),
                 .{read_data}(data), .{output}(observed));
    initial begin
        $readmemh("stimulus.mem", stimulus);
        clk = 0;
        rst = 1;
        for (i = 0; i < {cycles}; i = i + 1) begin
            rst = (i % {episode} != 0);
            {{data, inst}} = stimulus[i];
            #1;
            if (i % {episode} >= 16) begin
                ones = ones | observed;
                zeros = zeros | ~observed;
            end
            clk = 1;
            #1;
            clk = 0;
        end
        $display("ones %b", ones);
        $display("zeros %b", zeros);
        $finish;
    end
endmodule
"#,
                module = binding.module,
                clock = binding.clock,
                reset = binding.reset,
                instruction = binding.instruction,
                read_data = binding.memory.read_data,
                last = CYCLES - 1,
                high = width - 1,
                cycles = CYCLES,
                episode = EPISODE,
            ),
        )?;
        run(
            &dir,
            "verilator",
            &[
                "--binary",
                "--timing",
                "--no-assert",
                "-j",
                "4",
                "-Wno-fatal",
                "--top-module",
                "tailor_trace_tb",
                "--Mdir",
                "obj",
                "trace-core.v",
                "trace-tb.v",
            ],
            "trace-build.log",
            end,
        )?;
        let base = simulate(&dir, dir.as_path(), width, bdd, base, end)?;
        Ok(Some(Self { dir, uses, base }))
    }

    pub fn propose(
        &self,
        bdd: &Bdd,
        legal: Id,
        dir: &Path,
        edits: &[Edit],
        end: Instant,
    ) -> Result<Vec<Vec<Tie>>> {
        let observed = simulate(&self.dir, dir, self.uses.len(), bdd, legal, end)?;
        let removed = edits
            .iter()
            .filter_map(Edit::removed)
            .collect::<HashSet<_>>();
        let tied = edits
            .iter()
            .filter_map(|edit| match edit {
                Edit::Tie(t) => Some((&t.cell, &t.pin, t.index)),
                _ => None,
            })
            .collect::<HashSet<_>>();
        // One group per driving wire. Tying all its editable consumers
        // together lets synthesis reclaim the driver and its upstream cone.
        let mut proposals = self
            .uses
            .values()
            .zip(self.base.iter().zip(observed))
            .filter_map(|(uses, (base, observed))| {
                let value = observed.filter(|v| Some(v) != base.as_ref())?;
                let group: Vec<_> = uses
                    .iter()
                    .filter(|t| {
                        !removed.contains(t.cell.as_str())
                            && !tied.contains(&(&t.cell, &t.pin, t.index))
                    })
                    .cloned()
                    .map(|t| Tie { value, ..t })
                    .collect();
                (!group.is_empty()).then_some(group)
            })
            .collect::<Vec<_>>();
        proposals.sort_by_key(|group| std::cmp::Reverse(group.len()));
        Ok(proposals)
    }
}

/// A sampled constant can be a rare live value. Refute several such
/// guesses in one sequential query, then pass the remaining batch to the
/// normal noninterference proof. Include reset cycles and skip properties
/// that exhaust their individual solver budget. This screen never certifies an edit.
pub fn screen_wires(
    design: &Design,
    binding: &Binding,
    bdd: &Bdd,
    legal: Id,
    groups: &[Vec<Tie>],
    dir: &Path,
    end: Instant,
) -> Result<HashSet<usize>> {
    fs::create_dir_all(dir)?;
    let (mut model, free) = design.abstract_reference(&[])?;
    let top = &mut model["modules"][&design.module];
    let taps = (0_u32..)
        .map(|i| format!("tailor_screen_{i}"))
        .find(|port| top["netnames"].get(port).is_none() && top["ports"].get(port).is_none())
        .context("could not name screening port")?;
    let mut wires = vec![];
    let mut expected = String::new();
    for group in groups {
        let t = &group[0];
        let Bit::Net(net) = design.cells[&t.cell].pin(&t.pin)[t.index] else {
            anyhow::bail!("invalid sampled wire")
        };
        wires.push(net);
        expected.push(if t.value { '1' } else { '0' });
    }
    expected = expected.chars().rev().collect();
    top["ports"][&taps] = json!({"direction":"output","bits":wires});
    top["netnames"][&taps] = json!({"hide_name":0,"bits":wires,"attributes":{}});
    crate::write(&dir.join("screen-core.json"), &model)?;

    let optional = if free == 0 {
        (String::new(), "")
    } else {
        (
            format!("(* anyseq *) reg [{}:0] free_data;", free - 1),
            ", .tailor_free(free_data)",
        )
    };
    let width = groups.len();
    let monitor = legality(bdd, legal);
    fs::write(
        dir.join("screen.sv"),
        format!(
            "module tailor_screen(input clk, rst, input [31:0] inst, data, output [{high}:0] bad);
             wire [{high}:0] seen;
             wire legal;
             {free_declaration}
             {module} dut(.{clk}(clk), .{rst}(rst), .{inst}(inst), .{data}(data), .{taps}(seen){free_port});
             instruction_legal fetch(inst, legal);
             reg past = 0;
             always @(posedge clk) begin
                past <= 1;
                if (!past) assume(!rst);
                assume(legal);
             end
             assign bad = seen ^ {width}'b{expected};
             endmodule
             {monitor}",
            high = width - 1,
            free_declaration = optional.0,
            free_port = optional.1,
            module = binding.module,
            clk = binding.clock,
            rst = binding.reset,
            inst = binding.instruction,
            data = binding.memory.read_data,
        ),
    )?;
    formal_aig(
        dir,
        "read_json screen-core.json\nread_verilog -formal -sv screen.sv",
        "tailor_screen",
        end,
    )?;
    let seconds = crate::remaining(end)?.saturating_sub(1).max(1);
    let output = run(
        dir,
        "abc",
        &[
            "-c",
            &format!("read_aiger sequential.aig; fold; pdr -a -H 100 -T {seconds}"),
        ],
        "screen.log",
        end,
    )?;
    Ok(output
        .lines()
        .filter_map(|line| {
            let line = line.trim_start();
            let index = if let Some(line) = line.strip_prefix("Output ") {
                line.split_once(" was asserted")?.0
            } else {
                line.strip_prefix("Timing out on output ")?
                    .split_once(" in frame")?
                    .0
            };
            let index = index.trim().parse::<usize>().ok()?;
            (index < width).then_some(index)
        })
        .collect())
}

/// Each random bit preference is honored if the corresponding BDD branch
/// can still reach true. Rare encodings need no rejection-sampling loop.
fn word(bdd: &Bdd, mut root: Id, mut choices: u32) -> u32 {
    while root > 1 {
        let Node(index, low, high) = bdd.nodes[root as usize];
        let bit = 1 << (index - 1);
        if high == 0 || low != 0 && choices & bit == 0 {
            choices &= !bit;
            root = low;
        } else {
            choices |= bit;
            root = high;
        }
    }
    choices
}

fn simulate(
    binary_dir: &Path,
    dir: &Path,
    width: usize,
    bdd: &Bdd,
    legal: Id,
    end: Instant,
) -> Result<Vec<Option<bool>>> {
    ensure!(legal != 0, "cannot sample an empty instruction policy");
    fs::create_dir_all(dir)?;
    let mut rng = StdRng::seed_from_u64(42);
    let mut input = String::new();
    for _ in 0..CYCLES {
        let instruction = word(bdd, legal, rng.next_u32());
        let data = rng.next_u32();
        writeln!(input, "{data:08x}{instruction:08x}").unwrap();
    }
    fs::write(dir.join("stimulus.mem"), input)?;
    let model = binary_dir.join("obj/Vtailor_trace_tb").canonicalize()?;
    let output = run(
        dir,
        model.to_str().context("trace path is not UTF-8")?,
        &[],
        "trace.log",
        end,
    )?;
    let read = |prefix| {
        let bits = output
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .context("missing pipeline trace samples")?;
        ensure!(bits.len() == width, "pipeline trace width differs");
        Ok::<_, anyhow::Error>(bits.bytes().rev())
    };
    // An X in either mask remains inconclusive.
    Ok(read("ones ")?
        .zip(read("zeros ")?)
        .map(|pair| match pair {
            (b'1', b'0') => Some(true),
            (b'0', b'1') => Some(false),
            _ => None,
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::{Memory, Model, miter, taint};
    use std::{process::Command, time::Duration};

    #[test]
    fn sample_narrow_and_disjoint_policies() {
        let mut bdd = Bdd::new();
        let zero = bdd.cube(u32::MAX, 0);
        let all = bdd.cube(u32::MAX, u32::MAX);
        let either = bdd.or(zero, all);
        for candidate in [0, u32::MAX, 42, 1 << 31] {
            assert_eq!(word(&bdd, zero, candidate), 0);
            assert!(bdd.test(either, word(&bdd, either, candidate)));
        }
        assert_eq!(word(&bdd, either, u32::MAX), u32::MAX);
    }

    #[test]
    fn late_selector_is_proved_under_the_policy_and_live_without_it() -> Result<()> {
        if ["yosys", "abc", "verilator"]
            .iter()
            .any(|tool| Command::new(tool).arg("-V").output().is_err())
        {
            return Ok(());
        }
        let dir =
            std::env::temp_dir().join(format!("tailor-pipeline-trace-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let test = (|| {
            fs::write(
                dir.join("fixture.v"),
                include_str!("../../../../tests/fixtures/pipeline-late-selector.v"),
            )?;
            let end = Instant::now() + Duration::from_secs(60);
            yosys(
                &dir,
                "import",
                "read_verilog fixture.v\nproc\nopt_expr\nopt_clean\nwrite_json design.json\n",
                end,
            )?;
            let binding = Binding {
                module: "late_selector".into(),
                clock: "clk".into(),
                reset: "rst".into(),
                instruction: "inst".into(),
                decode_word: "decode".into(),
                decode_valid: "valid".into(),
                architectural_state: vec!["architect".into(), "reset_captured".into()],
                protected_controls: vec!["hold".into()],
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
            let mut bdd = Bdd::new();
            let restricted = bdd.cube(1, 0);
            let trace = Discovery::new(&design, &binding, &bdd, 1, dir.join("base"), end)?
                .context("fixture has no trace pins")?;
            let delayed = design.net("delayed_mode")?[0];
            let edits = trace
                .propose(&bdd, restricted, &dir.join("policy"), &[], end)?
                .into_iter()
                .flatten()
                .filter(|t| design.cells[&t.cell].pin(&t.pin)[t.index] == delayed)
                .map(Edit::Tie)
                .collect::<Vec<_>>();
            ensure!(!edits.is_empty(), "missed the post-decode selector");
            let groups = vec![
                edits
                    .iter()
                    .filter_map(|e| match e {
                        Edit::Tie(t) => Some(t.clone()),
                        _ => None,
                    })
                    .collect(),
            ];
            assert_eq!(
                screen_wires(
                    &design,
                    &binding,
                    &bdd,
                    1,
                    &groups,
                    &dir.join("screen-broad"),
                    end,
                )?,
                HashSet::from([0])
            );
            taint::certify(
                &design,
                &binding,
                &edits,
                &bdd,
                restricted,
                &dir.join("proven"),
                end,
            )?;
            assert!(
                taint::certify(
                    &design,
                    &binding,
                    &edits,
                    &bdd,
                    1,
                    &dir.join("counterexample"),
                    end,
                )
                .is_err()
            );
            assert!(
                fs::read_to_string(dir.join("counterexample/proof.log"))?.contains("was asserted")
            );

            let dram = design.net("dram")?;
            let paired = |kind: &str, bit: Bit| {
                design
                    .cells
                    .iter()
                    .filter(|(_, cell)| cell.kind == kind)
                    .flat_map(|(name, cell)| {
                        cell.input_pins.iter().flat_map(move |pin| {
                            cell.pin(pin)
                                .iter()
                                .enumerate()
                                .filter(move |(_, input)| **input == bit)
                                .map(move |(index, _)| {
                                    Edit::Tie(Tie {
                                        cell: name.clone(),
                                        pin: pin.clone(),
                                        index,
                                        value: false,
                                        unconditional_taint: false,
                                    })
                                })
                        })
                    })
                    .collect::<Vec<_>>()
            };
            let reconvergent = paired("$add", dram[16]);
            assert_eq!(reconvergent.len(), 2);
            assert!(
                taint::certify(
                    &design,
                    &binding,
                    &reconvergent,
                    &bdd,
                    1,
                    &dir.join("reconvergent-taint"),
                    end,
                )
                .is_err()
            );
            miter::certify(
                &design,
                &binding,
                &reconvergent,
                &bdd,
                1,
                &dir.join("reconvergent"),
                end,
            )?;
            assert!(
                miter::certify(
                    &design,
                    &binding,
                    &reconvergent[..1],
                    &bdd,
                    1,
                    &dir.join("miter-counterexample"),
                    end,
                )
                .is_err()
            );

            // This write only happens during reset. Its value is still
            // observable later, so cutting the unreset flop requires a check.
            let reset_write = paired("$mux", design.net("reset_data")?[0]);
            assert_eq!(reset_write.len(), 1);
            let Edit::Tie(reset_tie) = &reset_write[0] else {
                unreachable!()
            };
            assert_eq!(
                screen_wires(
                    &design,
                    &binding,
                    &bdd,
                    1,
                    &[vec![reset_tie.clone()]],
                    &dir.join("screen-reset"),
                    end,
                )?,
                HashSet::from([0]),
            );
            assert!(
                taint::certify(
                    &design,
                    &binding,
                    &reset_write,
                    &bdd,
                    1,
                    &dir.join("reset-counterexample"),
                    end,
                )
                .is_err()
            );
            assert!(
                fs::read_to_string(dir.join("reset-counterexample/proof.log"))?
                    .contains("was asserted")
            );

            let mapped = dir.join("mapped");
            let lib = Path::new(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../examples/NangateOpenCellLibrary_typical.lib"
            ));
            let model = Model::new(
                binding,
                &dir.join("design.json"),
                &mapped,
                &mut bdd,
                1,
                lib,
                end,
                crate::pipeline::Mapping::Fast,
            )?;
            let (area, _, traced, _) = model.emit(&mapped, &bdd, restricted, lib, end)?;
            assert!(traced > 0, "no post-decode edits survived mapping");
            assert!(area < model.baseline);
            Ok(())
        })();
        if test.is_ok() {
            fs::remove_dir_all(dir)?;
        }
        test
    }
}
