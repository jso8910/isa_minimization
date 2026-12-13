//! Sequential specialization of an elaborated, word-level Yosys design.
mod audit;
pub(super) mod board;
mod fields;
pub(super) mod jobs;
mod miter;
mod netlist;
mod taint;
mod trace;
use crate::{bdd::Bdd, bdd::Id, proof, remaining};
use anyhow::{Context, Result, ensure};
use netlist::Edit;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::VecDeque,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
    time::{Duration, Instant},
};

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub module: String,
    pub clock: String,
    pub reset: String,
    pub instruction: String,
    pub decode_word: String,
    pub decode_valid: String,
    pub architectural_state: Vec<String>,
    pub protected_controls: Vec<String>,
    pub memory: Memory,
}

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Memory {
    pub fetch_address: String,
    pub data_address: String,
    pub read_data: String,
    pub write_data: String,
    pub mode: String,
    pub read_enable: String,
    pub write_enable: String,
}

impl Binding {
    pub fn load(path: &Path) -> Result<Self> {
        let b: Self = serde_json::from_slice(&fs::read(path)?)?;
        for name in [
            &b.module,
            &b.clock,
            &b.reset,
            &b.instruction,
            &b.memory.fetch_address,
            &b.memory.data_address,
            &b.memory.read_data,
            &b.memory.write_data,
            &b.memory.mode,
            &b.memory.read_enable,
            &b.memory.write_enable,
        ] {
            ensure!(
                netlist::identifier(name),
                "invalid Verilog port or module name {name}"
            );
        }
        ensure!(
            !b.architectural_state.is_empty() && !b.protected_controls.is_empty(),
            "pipeline needs architectural state and protected controls"
        );
        Ok(b)
    }
}

/// Validate a new binding without synthesizing or changing the design.
pub(super) fn inspect(binding: &Path, core: &Path) -> Result<Value> {
    let binding = Binding::load(binding)?;
    let design = netlist::Design::load(core, &binding)?;
    let mut editable = 0;
    let mut state = 0;
    for (name, cell) in &design.cells {
        for pin in &cell.input_pins {
            if design.can_tie(name, cell, pin) {
                let width = cell.pin(pin).len();
                editable += width;
                if cell.state() {
                    state += width;
                }
            }
        }
    }
    Ok(json!({
        "module": binding.module,
        "decode_bits": design.net(&binding.decode_word)?.len(),
        "elaborated_cells": design.cells.len(),
        "protected_cells": design.protected_count(),
        "editable_input_bits": editable,
        "editable_state_input_bits": state,
        "resource_proposals": design.proposals()?
    }))
}

pub const FILLER: u32 = 0xe1a0_0000; // MOV r0,r0 is part of the ARM lowering basis.
pub const LAUNCH: u32 = 0xea00_3ffe; // B from reset address zero to the ELF entry.
pub const MANIFEST: &str = "pipeline-binding.json";
pub const MAPPING_FILE: &str = "pipeline-mapping.json";

#[derive(
    Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize, clap::ValueEnum,
)]
#[serde(rename_all = "snake_case")]
pub(super) enum Mapping {
    Fast,
    #[default]
    Standard,
}

impl Mapping {
    fn load(dir: &Path) -> Result<Self> {
        match fs::read(dir.join(MAPPING_FILE)) {
            Ok(bytes) => Ok(serde_json::from_slice(&bytes)?),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(Self::Fast),
            Err(err) => Err(err.into()),
        }
    }
}

/// Save the logs for both proven and rejected transformations.
fn run(dir: &Path, program: &str, args: &[&str], log: &str, deadline: Instant) -> Result<String> {
    let path = dir.join(log);
    let file = fs::File::create(&path)?;
    let status = Command::new("timeout")
        .arg(remaining(deadline)?.to_string())
        .arg(program)
        .args(args)
        .current_dir(dir)
        .stdout(file.try_clone()?)
        .stderr(file)
        .status()
        .with_context(|| format!("launch {program}"))?;
    ensure!(
        status.success(),
        "{program} failed ({status}), see {}",
        path.display()
    );
    Ok(fs::read_to_string(path)?)
}

fn yosys(dir: &Path, name: &str, body: &str, deadline: Instant) -> Result<String> {
    let script = format!("{name}.ys");
    fs::write(dir.join(&script), body)?;
    run(
        dir,
        "yosys",
        &["-Q", "-s", &script],
        &format!("{name}.log"),
        deadline,
    )
}

fn formal_aig(dir: &Path, files: &str, top: &str, end: Instant) -> Result<()> {
    yosys(
        dir,
        "induction-build",
        &format!(
            "{files}\nprep -top {top} -flatten\nasync2sync\nformalff -clk2ff\nchformal -lower\n\
             opt -full\ntechmap\nopt -fast\nsimplemap\ndffunmap\naigmap\nsetundef -zero\n\
             opt_clean\nwrite_aiger -zinit -B sequential.aig\n"
        ),
        end,
    )?;
    Ok(())
}

pub(super) fn check_fetch(bdd: &Bdd, legal: Id) -> Result<()> {
    ensure!(
        bdd.test(legal, FILLER) && bdd.test(legal, LAUNCH),
        "pipeline board requires the legal reset branch and speculative filler"
    );
    Ok(())
}

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum ProofMethod {
    #[default]
    Taint,
    Miter,
}

impl ProofMethod {
    fn certify(
        self,
        design: &netlist::Design,
        binding: &Binding,
        edits: &[Edit],
        bdd: &Bdd,
        legal: Id,
        dir: &Path,
        end: Instant,
    ) -> Result<()> {
        let prove = match self {
            Self::Taint => taint::certify,
            Self::Miter => miter::certify,
        };
        prove(design, binding, edits, bdd, legal, dir, end)
    }
}

/// Each edit replaces a group of structural resources. A certificate for a
/// policy also applies to every subset of that policy.
struct Certificate {
    excluded: Id,
    edits: Vec<Edit>,
    area: f64,
}

struct Selection {
    edits: Vec<Edit>,
    area: f64,
    proof: Option<(PathBuf, ProofMethod)>,
}

impl Selection {
    fn accept(&mut self, edits: Vec<Edit>, area: f64, dir: PathBuf, method: ProofMethod) {
        *self = Self {
            edits,
            area,
            proof: Some((dir, method)),
        };
    }
}

pub(super) struct Model {
    design: netlist::Design,
    pub binding: Binding,
    pub baseline: f64,
    certificates: Vec<Certificate>,
    fields: fields::Fields,
    base: Id,
    trace: OnceLock<Option<trace::Discovery>>,
    mapping: Mapping,
    output: PathBuf,
}

impl Model {
    pub fn new(
        binding: Binding,
        input: &Path,
        output: &Path,
        bdd: &mut Bdd,
        base: Id,
        lib: &Path,
        end: Instant,
        mapping: Mapping,
    ) -> Result<Self> {
        let design = netlist::Design::load(input, &binding)?;
        let fields = fields::Fields::discover(&design, &binding, bdd, base)?;
        let baseline = map(&design, &[], output, "baseline", lib, end, mapping)?;
        Ok(Self {
            design,
            binding,
            baseline,
            certificates: vec![],
            fields,
            base,
            trace: OnceLock::new(),
            mapping,
            output: output.into(),
        })
    }

    fn applicable(&self, bdd: &Bdd, legal: Id) -> Option<&Certificate> {
        self.certificates
            .iter()
            .filter(|c| !bdd.intersects(legal, c.excluded))
            .min_by(|a, b| a.area.total_cmp(&b.area))
    }

    pub fn propose(&mut self, bdd: &mut Bdd, legal: Id, lib: &Path, end: Instant) -> Result<()> {
        for (attempt, cells) in self.design.proposals()?.into_iter().enumerate() {
            if remaining(end).is_err() {
                break;
            }
            let dir = self.output.join(if attempt == 0 {
                "discovery".into()
            } else {
                format!("discovery-{attempt}")
            });
            let edits = cells.into_iter().map(Edit::Remove).collect::<Vec<_>>();
            let candidate = (|| {
                taint::certify(&self.design, &self.binding, &edits, bdd, legal, &dir, end)?;
                let area = map(&self.design, &edits, &dir, "anchor", lib, end, self.mapping)?;
                check_partition(
                    &self.output.join("baseline-mapped.json"),
                    &dir.join("anchor-mapped.json"),
                    &self.binding.module,
                    self.design.protected_count() != 0,
                )?;
                Ok::<_, anyhow::Error>(area)
            })();
            match candidate {
                Ok(area) if area < self.baseline => {
                    self.certificates.push(Certificate {
                        excluded: bdd.not(legal),
                        edits,
                        area,
                    });
                    break;
                }
                Ok(_) => {}
                Err(e) => eprintln!("Retained pipeline resource logic: {e}"),
            }
        }
        Ok(())
    }

    pub fn estimate(&self, bdd: &Bdd, legal: Id) -> f64 {
        let area = self
            .applicable(bdd, legal)
            .map_or(self.baseline, |cert| cert.area);
        // Each pin can remove part of a mux or data cone. Cap this tentative
        // area credit until the finalist's actual edit is proved and mapped.
        area - (self.fields.count(bdd, legal) as f64 * 0.75).min(area * 0.05)
    }

    pub fn emit(
        &self,
        dir: &Path,
        bdd: &Bdd,
        legal: Id,
        lib: &Path,
        end: Instant,
    ) -> Result<(f64, Vec<Edit>, usize, usize)> {
        let certificate = self.applicable(bdd, legal);
        let mut selected = Selection {
            edits: certificate.map_or_else(Vec::new, |c| c.edits.clone()),
            area: certificate.map_or(self.baseline, |c| c.area),
            proof: None,
        };
        fs::create_dir_all(dir)?;
        let before_precision = selected.edits.len();
        if legal != self.base && remaining(end)? >= 42 {
            let until = Instant::now() + Duration::from_secs((remaining(end)? / 3).min(86));
            self.try_precision(dir, bdd, legal, lib, &mut selected, until);
        }
        let precision = selected.edits.len() - before_precision;
        let mut proposed = selected.edits.clone();
        proposed.extend(
            self.fields
                .for_policy(bdd, legal)
                .into_iter()
                .filter(|t| {
                    !selected.edits.iter().any(|r| match r {
                        Edit::Remove(name) => name == &t.cell,
                        Edit::Tie(prior) => {
                            prior.cell == t.cell && prior.pin == t.pin && prior.index == t.index
                        }
                    })
                })
                .map(Edit::Tie),
        );
        if proposed.len() > selected.edits.len() {
            let trial = dir.join("field-attempt");
            let until = Instant::now() + Duration::from_secs((remaining(end)? / 3).max(1));
            if let Some((area, method)) =
                self.try_edits(&trial, bdd, legal, lib, &proposed, selected.area, until)
            {
                selected.accept(proposed, area, trial, method);
            }
        }
        let before_trace = selected.edits.len(); // Keep enough time to map or certify the last successful proposal.
        if legal != self.base && remaining(end)? >= 20 {
            let until = Instant::now() + Duration::from_secs(remaining(end)? / 2);
            if let Err(e) = self.try_trace(dir, bdd, legal, lib, &mut selected, until) {
                eprintln!("Pipeline trace proposals stopped: {e}");
            }
        }
        let Selection { edits, proof, .. } = selected;
        let traced = edits.len() - before_trace;
        crate::write(&dir.join("pipeline-edits.json"), &edits)?;
        let area = map(
            &self.design,
            &edits,
            dir,
            "core_resynthesized",
            lib,
            end,
            self.mapping,
        )?;
        check_partition(
            &self.output.join("baseline-mapped.json"),
            &dir.join("core_resynthesized-mapped.json"),
            &self.binding.module,
            self.design.protected_count() != 0,
        )?;
        fs::copy(
            dir.join("core_resynthesized-input.json"),
            dir.join("core_specialized.json"),
        )?;
        source(dir, &edits, &dir.join("core_specialized.v"), end)?;
        let method = if let Some((trial, method)) = proof {
            // Mapping does not change the already certified elaborated witness.
            let (trial, artifacts) = match method {
                ProofMethod::Taint => {
                    (trial, ["induction-model.json", "induction.sv", "proof.log"])
                }
                ProofMethod::Miter => (
                    trial.join("miter-attempt"),
                    ["miter.json", "miter.sv", "proof.log"],
                ),
            };
            for artifact in artifacts {
                fs::copy(trial.join(artifact), dir.join(artifact))?;
            }
            method
        } else {
            taint::certify(&self.design, &self.binding, &edits, bdd, legal, dir, end)?;
            ProofMethod::Taint
        };
        crate::write(&dir.join("pipeline-proof.json"), &method)?;
        Ok((area, edits, traced, precision))
    }

    fn try_precision(
        &self,
        dir: &Path,
        bdd: &Bdd,
        legal: Id,
        lib: &Path,
        selected: &mut Selection,
        end: Instant,
    ) {
        for (attempt, group) in self
            .design
            .precision_proposals(&selected.edits)
            .into_iter()
            .enumerate()
        {
            let Ok(time) = remaining(end) else {
                break;
            };
            if time < 8 {
                break;
            }
            let mut proposed = selected.edits.clone();
            proposed.extend(group.into_iter().map(Edit::Tie));
            let trial = dir.join(format!("precision-attempt-{attempt}"));
            let stop = Instant::now() + Duration::from_secs(time.min(42));
            if let Some((area, method)) =
                self.try_edits(&trial, bdd, legal, lib, &proposed, selected.area, stop)
            {
                selected.accept(proposed, area, trial, method);
                break;
            }
        }
    }

    fn try_trace(
        &self,
        dir: &Path,
        bdd: &Bdd,
        legal: Id,
        lib: &Path,
        selected: &mut Selection,
        end: Instant,
    ) -> Result<()> {
        let Some(discovery) = self.trace.get_or_init(|| {
            match trace::Discovery::new(
                &self.design,
                &self.binding,
                bdd,
                self.base,
                self.output.join("pipeline-trace"),
                end,
            ) {
                Ok(trace) => trace,
                Err(e) => {
                    eprintln!("Pipeline trace discovery unavailable: {e}");
                    None
                }
            }
        }) else {
            return Ok(());
        };
        let sample = dir.join("trace-sample");
        let mut groups = discovery.propose(bdd, legal, &sample, &selected.edits, end)?;
        if groups.is_empty() {
            return Ok(());
        }
        crate::write(&sample.join("proposals.json"), &groups)?;
        if groups.len() > 8 && remaining(end).is_ok_and(|t| t >= 18) {
            // Screen before building a large edit miter. The screen includes
            // reset cycles so early taint cannot veto a batch of otherwise
            // constant signals.
            let stop = Instant::now() + Duration::from_secs((remaining(end)? / 3).min(22));
            let screen = sample.join("counterexamples");
            match trace::screen_wires(
                &self.design,
                &self.binding,
                bdd,
                legal,
                &groups,
                &screen,
                stop,
            ) {
                Ok(rejected) => {
                    groups = groups
                        .into_iter()
                        .enumerate()
                        .filter_map(|(i, g)| (!rejected.contains(&i)).then_some(g))
                        .collect();
                    crate::write(&sample.join("screened.json"), &groups)?;
                }
                Err(e) => eprintln!("Pipeline trace screen inconclusive: {e}"),
            }
        }
        if groups.is_empty() {
            return Ok(());
        }
        let mut queue = VecDeque::from([(0, groups.len())]);
        for attempt in 0..8 {
            let Some((lo, hi)) = queue.pop_front() else {
                break;
            };
            let time = end.saturating_duration_since(Instant::now()).as_secs();
            if time < 5 {
                break;
            }
            let mut proposed = selected.edits.clone();
            proposed.extend(groups[lo..hi].iter().flatten().cloned().map(Edit::Tie));
            let trial = dir.join(format!("trace-attempt-{attempt}"));
            let stop = Instant::now() + Duration::from_secs((time / 2).max(5));
            if let Some((area, method)) =
                self.try_edits(&trial, bdd, legal, lib, &proposed, selected.area, stop)
            {
                selected.accept(proposed, area, trial, method);
                continue;
            }
            if hi - lo > 1 {
                // Keep trying independent groups after a failed batch.
                let mid = lo + (hi - lo) / 2;
                queue.extend([(lo, mid), (mid, hi)]);
            }
        }
        Ok(())
    }

    fn try_edits(
        &self,
        dir: &Path,
        bdd: &Bdd,
        legal: Id,
        lib: &Path,
        edits: &[Edit],
        area_limit: f64,
        end: Instant,
    ) -> Option<(f64, ProofMethod)> {
        let measured = (|| {
            let time = remaining(end)?;
            let taint_end = if time >= 35 {
                Instant::now() + Duration::from_secs(time * 2 / 3)
            } else {
                end
            };
            let method = match taint::certify(
                &self.design,
                &self.binding,
                edits,
                bdd,
                legal,
                dir,
                taint_end,
            ) {
                Ok(()) => ProofMethod::Taint,
                Err(err) => {
                    if time < 35 || remaining(end)? < 10 {
                        return Err(err);
                    }
                    miter::certify(
                        &self.design,
                        &self.binding,
                        edits,
                        bdd,
                        legal,
                        &dir.join("miter-attempt"),
                        end,
                    )
                    .with_context(|| format!("taint proof was inconclusive ({err})"))?;
                    ProofMethod::Miter
                }
            };
            let area = map(&self.design, edits, dir, "trial", lib, end, self.mapping)?;
            check_partition(
                &self.output.join("baseline-mapped.json"),
                &dir.join("trial-mapped.json"),
                &self.binding.module,
                self.design.protected_count() != 0,
            )?;
            crate::write(&dir.join("trial-area.json"), &area)?;
            Ok::<_, anyhow::Error>((area, method))
        })();
        match measured {
            Ok((area, method)) => (area < area_limit).then_some((area, method)),
            Err(e) => {
                eprintln!("Rejected pipeline edit batch in {}: {e}", dir.display());
                None
            }
        }
    }
}

fn source(dir: &Path, edits: &[Edit], path: &Path, end: Instant) -> Result<()> {
    yosys(
        dir,
        "source",
        "read_json core_specialized.json\nwrite_verilog -noattr generated-source.v\n",
        end,
    )?;
    let mut text =
        String::from("// Pipeline transformation. Removed resource outputs are tied to zero.\n");
    for edit in edits {
        text.push_str("// ");
        text.push_str(&edit.description().replace(['\n', '\r'], " "));
        text.push('\n');
    }
    text.push_str(&fs::read_to_string(dir.join("generated-source.v"))?);
    fs::write(path, text)?;
    Ok(())
}

fn map(
    design: &netlist::Design,
    edits: &[Edit],
    dir: &Path,
    name: &str,
    lib: &Path,
    end: Instant,
    method: Mapping,
) -> Result<f64> {
    fs::create_dir_all(dir)?;
    crate::write(
        &dir.join(format!("{name}-input.json")),
        &design.abstracted(edits)?,
    )?;
    let lib = lib.canonicalize()?;
    let lib = lib.to_str().context("Liberty path is not UTF-8")?;
    ensure!(!lib.contains(['"', '\n', '\r']), "unsupported Liberty path");
    let abc = match method {
        Mapping::Fast => "abc -fast",
        Mapping::Standard => "abc",
    };
    let mapping = |top: &str| {
        format!(
            "synth -top {top} -noabc\ndfflibmap -liberty \"{lib}\"\n{abc} -liberty \"{lib}\"\nclean\n"
        )
    };

    if design.protected_count() == 0 {
        // A binding can protect a direct port or flop output. Its value
        // is still observed by the proof, but there is no submod to map.
        yosys(
            dir,
            &format!("{name}-datapath"),
            &format!(
                "read_json {name}-input.json\n{}write_json {name}-linked.json\n",
                mapping(&design.module)
            ),
            end,
        )?;
    } else {
        map_partitioned(design, edits, dir, name, mapping, end)?;
    }
    let text = yosys(
        dir,
        name,
        &format!(
            "read_json {name}-linked.json\nread_liberty -lib -ignore_miss_func -ignore_miss_dir \"{lib}\"\n\
         hierarchy -check -top {}\ncheck -assert\nstat -liberty \"{lib}\"\n\
         write_verilog -noattr {name}.v\nwrite_json {name}-mapped.json\n",
            design.module
        ),
        end,
    )?;
    let area = text
        .lines()
        .filter(|line| line.contains("Chip area for"))
        .next_back()
        .context("missing area in synthesis log")?
        .split_whitespace()
        .last()
        .context("missing area value")?
        .parse()?;
    let counts = audit::structural(
        &dir.join(format!("{name}-mapped.json")),
        &design.module,
        design.protected_count() != 0,
    )?;
    crate::write(&dir.join(format!("{name}-logic-audit.json")), &counts)?;
    Ok(area)
}

fn map_partitioned(
    design: &netlist::Design,
    edits: &[Edit],
    dir: &Path,
    name: &str,
    mapping: impl Fn(&str) -> String,
    end: Instant,
) -> Result<()> {
    crate::write(&dir.join("before-partition.json"), &design.raw)?;
    // Extract once on the original graph. Even formerly shared outputs
    // stay in the protected interface when an edit drops their users.
    yosys(
        dir,
        "partition",
        "read_json before-partition.json\nsubmod\nwrite_json protected-input.json\n",
        end,
    )?;
    let mut partitioned: Value =
        serde_json::from_slice(&fs::read(dir.join("protected-input.json"))?)?;
    netlist::substitute(&mut partitioned, &design.module, edits, false)?;
    let protected = format!("{}_tailor_protected", design.module);
    let controls = partitioned["modules"][&protected].clone();
    ensure!(
        controls.is_object(),
        "missing protected logic after partitioning"
    );
    // Map the original control partition alone. Keeping it opaque while
    // mapping the rest prevents ABC's context and gate numbering from
    // choosing different implementations of the protected control logic.
    crate::write(
        &dir.join("controls-input.json"),
        &json!({"modules":{protected.clone():controls.clone()}}),
    )?;
    yosys(
        dir,
        "controls-map",
        &format!(
            "read_json controls-input.json\n{}write_json controls-mapped.json\n",
            mapping(&protected)
        ),
        end,
    )?;
    let control_map: Value = serde_json::from_slice(&fs::read(dir.join("controls-mapped.json"))?)?;
    let mut opaque = controls;
    opaque["attributes"]["blackbox"] = json!("00000000000000000000000000000001");
    opaque["cells"] = json!({});
    partitioned["modules"][&protected] = opaque;
    crate::write(&dir.join(format!("{name}-partitioned.json")), &partitioned)?;
    yosys(
        dir,
        &format!("{name}-datapath"),
        &format!(
            "read_json {name}-partitioned.json\n{}write_json {name}-datapath.json\n",
            mapping(&design.module)
        ),
        end,
    )?;
    let mut top: Value =
        serde_json::from_slice(&fs::read(dir.join(format!("{name}-datapath.json")))?)?;
    top["modules"][&protected] = control_map["modules"][&protected].clone();
    crate::write(&dir.join(format!("{name}-linked.json")), &top)?;
    Ok(())
}

fn legality(bdd: &Bdd, root: Id) -> String {
    proof::monitor(bdd, root)
}

// The isolated mapper gives the protected module deterministic cell and
// wire names. Compare the entire encoded circuit and its port interface.
fn check_partition(original: &Path, specialized: &Path, top: &str, expected: bool) -> Result<()> {
    if !expected {
        return Ok(());
    }
    let protected = format!("{top}_tailor_protected");
    let reference: Value = serde_json::from_slice(&fs::read(original)?)?;
    let variant: Value = serde_json::from_slice(&fs::read(specialized)?)?;
    let a = &reference["modules"][&protected];
    let b = &variant["modules"][&protected];
    ensure!(
        a.is_object() && a == b,
        "protected control partition changed during mapping"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapped_control_partition_rejects_changed_decision() -> Result<()> {
        let dir =
            std::env::temp_dir().join(format!("tailor-partition-proof-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        let a = dir.join("baseline.json");
        let b = dir.join("edit.json");
        let mut value = json!({"modules":{"demo_tailor_protected":{
            "ports":{
                "ready":{"direction":"input","bits":[2]},
                "blocked":{"direction":"input","bits":[3]},
                "issue":{"direction":"output","bits":[4]}
            },
            "cells":{"u":{"type":"AND2_X1","connections":{"A":[2],"B":[3],"Y":[4]},
                "port_directions":{"A":"input","B":"input","Y":"output"}}}
        }}});
        crate::write(&a, &value)?;
        check_partition(&a, &a, "demo", true)?;
        value["modules"]["demo_tailor_protected"]["cells"]["u"]["type"] = json!("OR2_X1");
        crate::write(&b, &value)?;
        assert!(check_partition(&a, &b, "demo", true).is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
