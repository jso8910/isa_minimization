//! Sequential specialization of an elaborated, word-level Yosys design.
mod audit;
pub(super) mod board;
mod fields;
pub(super) mod jobs;
mod netlist;
mod taint;
use crate::{bdd::Bdd, bdd::Id, proof, remaining};
use anyhow::{Context, Result, ensure};
use netlist::Edit;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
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
    Ok(
        json!({"module":binding.module,"decode_bits":design.net(&binding.decode_word)?.len(),
        "elaborated_cells":design.cells.len(),"protected_cells":design.protected_count(),
        "resource_proposals":design.proposals()?}),
    )
}

pub const FILLER: u32 = 0xe1a0_0000; // MOV r0,r0 is part of the ARM lowering basis.
pub const LAUNCH: u32 = 0xea00_3ffe; // B from reset address zero to the ELF entry.
pub const MANIFEST: &str = "pipeline-binding.json";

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

pub(super) fn check_fetch(bdd: &Bdd, legal: Id) -> Result<()> {
    ensure!(
        bdd.test(legal, FILLER) && bdd.test(legal, LAUNCH),
        "pipeline board requires the legal reset branch and speculative filler"
    );
    Ok(())
}

/// Each edit replaces a group of structural resources. A certificate for a
/// policy also applies to every subset of that policy.
struct Certificate {
    excluded: Id,
    edits: Vec<Edit>,
    area: f64,
}

pub(super) struct Model {
    design: netlist::Design,
    pub binding: Binding,
    pub baseline: f64,
    certificates: Vec<Certificate>,
    fields: fields::Fields,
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
    ) -> Result<Self> {
        let design = netlist::Design::load(input, &binding)?;
        let fields = fields::Fields::discover(&design, &binding, bdd, base)?;
        let baseline = map(&design, &[], output, "baseline", lib, end)?;
        Ok(Self {
            design,
            binding,
            baseline,
            certificates: vec![],
            fields,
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
                let area = map(&self.design, &edits, &dir, "anchor", lib, end)?;
                check_partition(
                    &self.output.join("baseline-mapped.json"),
                    &dir.join("anchor-mapped.json"),
                    &self.binding.module,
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
    ) -> Result<(f64, Vec<Edit>)> {
        let resources = self
            .applicable(bdd, legal)
            .map_or(&[][..], |c| c.edits.as_slice());
        let mut proposed = resources.to_vec();
        proposed.extend(
            self.fields
                .for_policy(bdd, legal)
                .into_iter()
                .filter(|t| {
                    !resources
                        .iter()
                        .any(|r| r.removed() == Some(t.cell.as_str()))
                })
                .map(Edit::Tie),
        );
        fs::create_dir_all(dir)?;
        let edits = if proposed.len() > resources.len() {
            // Leave part of the remaining time for the certified fallback.
            let trial = dir.join("field-attempt");
            let until =
                Instant::now() + std::time::Duration::from_secs((remaining(end)? / 2).max(1));
            let try_fields = (|| {
                taint::certify(
                    &self.design,
                    &self.binding,
                    &proposed,
                    bdd,
                    legal,
                    &trial,
                    until,
                )?;
                let area = map(&self.design, &proposed, &trial, "trial", lib, until)?;
                check_partition(
                    &self.output.join("baseline-mapped.json"),
                    &trial.join("trial-mapped.json"),
                    &self.binding.module,
                )?;
                Ok::<_, anyhow::Error>(area)
            })();
            match try_fields {
                Ok(area)
                    if area
                        < self
                            .applicable(bdd, legal)
                            .map_or(self.baseline, |c| c.area) =>
                {
                    proposed
                }
                Ok(_) => resources.to_vec(),
                Err(e) => {
                    eprintln!("Rejected proposed field ties: {e}");
                    resources.to_vec()
                }
            }
        } else {
            proposed
        };
        crate::write(&dir.join("pipeline-edits.json"), &edits)?;
        let area = map(&self.design, &edits, dir, "core_resynthesized", lib, end)?;
        check_partition(
            &self.output.join("baseline-mapped.json"),
            &dir.join("core_resynthesized-mapped.json"),
            &self.binding.module,
        )?;
        fs::copy(
            dir.join("core_resynthesized-input.json"),
            dir.join("core_specialized.json"),
        )?;
        source(dir, &edits, &dir.join("core_specialized.v"), end)?;
        if edits.iter().any(|e| matches!(e, Edit::Tie(_))) {
            // This exact edit list and predicate already passed the field
            // proof. Mapping cannot change its elaborated witness.
            for artifact in ["induction-model.json", "induction.sv", "proof.log"] {
                fs::copy(dir.join("field-attempt").join(artifact), dir.join(artifact))?;
            }
        } else {
            taint::certify(&self.design, &self.binding, &edits, bdd, legal, dir, end)?;
        }
        Ok((area, edits))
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
) -> Result<f64> {
    fs::create_dir_all(dir)?;
    crate::write(
        &dir.join(format!("{name}-input.json")),
        &design.abstracted(edits)?,
    )?;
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
    let lib = lib.canonicalize()?;
    let lib = lib.to_str().context("Liberty path is not UTF-8")?;
    ensure!(!lib.contains(['"', '\n', '\r']), "unsupported Liberty path");
    let mapping = |top: &str| {
        format!(
            "synth -top {top} -noabc\ndfflibmap -liberty \"{lib}\"\nabc -fast -liberty \"{lib}\"\nclean\n"
        )
    };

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
    let counts = audit::structural(&dir.join(format!("{name}-mapped.json")), &design.module)?;
    crate::write(&dir.join(format!("{name}-logic-audit.json")), &counts)?;
    Ok(area)
}

fn legality(bdd: &Bdd, root: Id) -> String {
    proof::monitor(bdd, root)
}

// The isolated mapper gives the protected module deterministic cell and
// wire names. Compare the entire encoded circuit and its port interface.
fn check_partition(original: &Path, specialized: &Path, top: &str) -> Result<()> {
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
        check_partition(&a, &a, "demo")?;
        value["modules"]["demo_tailor_protected"]["cells"]["u"]["type"] = json!("OR2_X1");
        crate::write(&b, &value)?;
        assert!(check_partition(&a, &b, "demo").is_err());
        fs::remove_dir_all(dir)?;
        Ok(())
    }
}
