//! Sequential specialization of an elaborated, word-level Yosys design.
mod audit;
mod fields;
mod miter;
mod netlist;
mod taint;
mod trace;
use crate::bdd::Node;
use crate::{bdd::Bdd, bdd::Id, remaining};
use anyhow::{Context, Result, ensure};
pub use netlist::{Design, Edit};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::fmt::Write as _;
use std::{
    collections::{BTreeMap, VecDeque},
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub handshake: Option<Handshake>,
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

/// An in-order request/grant bus whose responses arrive on a later edge.
#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Handshake {
    pub fetch_request: String,
    pub fetch_grant: String,
    pub fetch_response: String,
    pub fetch_error: String,
    pub data_grant: String,
    pub data_response: String,
    pub data_error: String,
    /// A fixed-width target may require word-aligned live instruction PCs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub word_aligned_decode_pc: Option<String>,
    /// The software environment supplies legal instructions at the
    /// reference decode boundary, including after a redirect.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub legal_at_decode: bool,
    /// Drive a legal filler on the bus during idle cycles and errors.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub legal_bus_values: bool,
    pub byte_enables: u8,
    pub max_fetch_pending: u8,
    pub max_data_pending: u8,
}

impl Handshake {
    pub fn inputs(&self) -> [&String; 6] {
        [
            &self.fetch_grant,
            &self.fetch_response,
            &self.fetch_error,
            &self.data_grant,
            &self.data_response,
            &self.data_error,
        ]
    }
}

impl Binding {
    /// Build the environment contract from validated port roles. There is
    /// no fairness assumption, so the proof includes arbitrary bus stalls.
    fn assumptions(&self, fetch: &str, data: &str) -> (String, String) {
        let Some(h) = &self.handshake else {
            return (String::new(), "assume (fetch_legal);".into());
        };
        let queues = [
            (
                "if_pending",
                fetch,
                &h.fetch_grant,
                &h.fetch_response,
                &h.fetch_error,
                h.max_fetch_pending,
            ),
            (
                "ls_pending",
                data,
                &h.data_grant,
                &h.data_response,
                &h.data_error,
                h.max_data_pending,
            ),
        ];
        let mut declarations = String::new();
        let mut checks = String::new();
        for (name, request, grant, valid, error, depth) in queues {
            let clk = &self.clock;
            let rst = &self.reset;
            let width = (u8::BITS - depth.leading_zeros()).max(1);
            declarations += &format!(
                "reg [{high}:0] {name} = 0;
                 always @(posedge {clk}) begin
                   if (!{rst}) {name} <= 0;
                   else case ({{{grant},{valid}}})
                     2'b10: {name} <= {name} + 1'b1;
                     2'b01: {name} <= {name} - 1'b1;
                     default: ;
                   endcase
                 end
",
                high = width - 1,
            );
            checks += &format!(
                "if ({rst}) begin
                   if ({grant}) assume (({request}) && (({name} < {depth}) || {valid}));
                   if ({valid}) assume ({name} != 0);
                   if ({error}) assume ({valid});
                 end else begin assume (!{grant}); assume (!{valid}); assume (!{error}); end
"
            );
        }
        if h.legal_bus_values {
            checks += "assume (fetch_legal);";
        } else {
            checks += &format!(
                "if ({} && !{}) assume (fetch_legal);",
                h.fetch_response, h.fetch_error
            );
        }
        (declarations, checks)
    }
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
        if let Some(h) = &b.handshake {
            ensure!(
                h.max_fetch_pending > 0 && h.max_data_pending > 0 && h.byte_enables > 0,
                "invalid memory response contract"
            );
            for name in h.inputs().into_iter().chain([&h.fetch_request]) {
                ensure!(netlist::identifier(name), "invalid handshake port {name}");
            }
        }
        ensure!(
            !b.architectural_state.is_empty() && !b.protected_controls.is_empty(),
            "pipeline needs architectural state and protected controls"
        );
        Ok(b)
    }
}

/// Validate a new binding without synthesizing or changing the design.
pub fn inspect(binding: &Path, core: &Path) -> Result<Value> {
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

pub const MANIFEST: &str = "pipeline-binding.json";
pub const MAPPING_FILE: &str = "pipeline-mapping.json";

#[derive(
    Clone, Copy, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize, clap::ValueEnum,
)]
#[serde(rename_all = "snake_case")]
pub enum Mapping {
    Fast,
    #[default]
    Standard,
}

impl Mapping {
    pub fn load(dir: &Path) -> Result<Self> {
        match fs::read(dir.join(MAPPING_FILE)) {
            Ok(bytes) => Ok(serde_json::from_slice(&bytes)?),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(Self::Fast),
            Err(err) => Err(err.into()),
        }
    }
}

/// Save the logs for both proven and rejected transformations.
pub fn run(
    dir: &Path,
    program: &str,
    args: &[&str],
    log: &str,
    deadline: Instant,
) -> Result<String> {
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

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofMethod {
    #[default]
    Taint,
    Miter,
    InputConstants,
}

impl ProofMethod {
    pub fn certify(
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
            Self::InputConstants => {
                let allowed = design.input_constants(binding, bdd, legal)?;
                design.validate_edits(edits)?;
                ensure!(
                    !edits.is_empty() && edits.iter().all(|edit| allowed.contains(edit)),
                    "the policy does not imply all edited instruction input constants"
                );
                fs::create_dir_all(dir)?;
                fs::write(
                    dir.join("proof.log"),
                    "BDD implication proved each substituted physical input constant. Equal transitions preserve equal state from reset.\n",
                )?;
                return Ok(());
            }
        };
        prove(design, binding, edits, bdd, legal, dir, end)
    }
}

/// Each edit replaces a group of structural resources. A certificate for a
/// policy also applies to every subset of that policy.
struct Certificate {
    excluded: Id,
    legal: Id,
    edits: Vec<Edit>,
    area: f64,
    proof: PathBuf,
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

pub struct Model {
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
        let mut groups = self.design.proposals()?;
        if self.binding.handshake.is_some() {
            // Give a small resource-only edit a chance before cutting its
            // downstream consumers and widening the sequential state cone.
            groups.sort_by_key(Vec::len);
        }
        let count = groups.len();
        for (attempt, cells) in groups.into_iter().enumerate() {
            let Ok(seconds) = remaining(end) else { break };
            let trial_end = if self.binding.handshake.is_some() {
                Instant::now() + Duration::from_secs((seconds / (count - attempt) as u64).max(1))
            } else {
                end
            };
            let dir = self.output.join(if attempt == 0 {
                "discovery".into()
            } else {
                format!("discovery-{attempt}")
            });
            let edits = cells.into_iter().map(Edit::Remove).collect::<Vec<_>>();
            let candidate = (|| {
                taint::certify(
                    &self.design,
                    &self.binding,
                    &edits,
                    bdd,
                    legal,
                    &dir,
                    trial_end,
                )?;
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
                        legal,
                        edits,
                        area,
                        proof: dir,
                    });
                    break;
                }
                Ok(_) => {}
                Err(e) => {
                    fs::create_dir_all(&dir)?;
                    fs::write(dir.join("rejected.txt"), format!("{e:#}\n"))?;
                    eprintln!("Retained pipeline resource logic: {e}");
                }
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
            proof: certificate
                .filter(|c| c.legal == legal)
                .map(|c| (c.proof.clone(), ProofMethod::Taint)),
        };
        fs::create_dir_all(dir)?;
        // Legal bus constants have a separate, exact implication proof.
        // Mapping the ties first retains the reduction if induction on a
        // larger batch later runs out of time.
        if selected.edits.is_empty() {
            let constants = self.design.input_constants(&self.binding, bdd, legal)?;
            if !constants.is_empty() {
                let trial = dir.join("bus-constants");
                let method = ProofMethod::InputConstants;
                method.certify(
                    &self.design,
                    &self.binding,
                    &constants,
                    bdd,
                    legal,
                    &trial,
                    end,
                )?;
                let area = map(
                    &self.design,
                    &constants,
                    &trial,
                    "constants",
                    lib,
                    end,
                    self.mapping,
                )?;
                if area < selected.area {
                    selected.accept(constants, area, trial, method);
                }
            }
        }
        let fields = self.fields.for_policy(bdd, legal);
        let mut proposed = selected.edits.clone();
        proposed.extend(
            fields
                .clone()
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
            crate::write(&dir.join("field-proposals.json"), &proposed)?;
            let trial = dir.join("field-attempt");
            let until = Instant::now() + Duration::from_secs((remaining(end)? / 3).max(1));
            if let Some((area, method)) =
                self.try_edits(&trial, bdd, legal, lib, &proposed, selected.area, until)
            {
                selected.accept(proposed, area, trial, method);
            } else if self.binding.handshake.is_some() && remaining(end)? >= 50 {
                // Idle payload can invalidate one tie without invalidating
                // other decoder reductions. Retry largest drivers separately.
                let mut groups = BTreeMap::<_, Vec<_>>::new();
                for tie in fields {
                    if let Some(bit) = self
                        .design
                        .cells
                        .get(&tie.cell)
                        .and_then(|c| c.pin(&tie.pin).get(tie.index))
                    {
                        groups.entry(*bit).or_default().push(Edit::Tie(tie));
                    }
                }
                let mut groups = groups.into_values().collect::<Vec<_>>();
                groups.sort_by_key(|group| std::cmp::Reverse(group.len()));
                for (i, group) in groups.into_iter().take(3).enumerate() {
                    let time = remaining(end)?;
                    if time < 45 {
                        break;
                    }
                    let mut edits = selected.edits.clone();
                    for edit in group {
                        if !edits.contains(&edit) {
                            edits.push(edit);
                        }
                    }
                    let trial = dir.join(format!("field-group-{i}"));
                    let until = Instant::now() + Duration::from_secs((time / 5).min(25));
                    if let Some((area, method)) =
                        self.try_edits(&trial, bdd, legal, lib, &edits, selected.area, until)
                    {
                        selected.accept(edits, area, trial, method);
                    }
                }
            }
        }
        let before_precision = selected.edits.len();
        if legal != self.base && remaining(end)? >= 45 {
            let until = Instant::now() + Duration::from_secs((remaining(end)? / 4).min(42));
            self.try_precision(dir, bdd, legal, lib, &mut selected, until);
        }
        let precision = selected.edits.len() - before_precision;
        let before_trace = selected.edits.len(); // Keep enough time to map or certify the last successful proposal.
        if legal != self.base && self.binding.handshake.is_none() && remaining(end)? >= 20 {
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
            let (trial, artifacts): (_, &[_]) = match method {
                ProofMethod::Taint => (
                    trial,
                    &["induction-model.json", "induction.sv", "proof.log"],
                ),
                ProofMethod::Miter => (
                    trial.join("miter-attempt"),
                    &["miter.json", "miter.sv", "proof.log"],
                ),
                ProofMethod::InputConstants => (trial, &["proof.log"]),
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

pub fn source(dir: &Path, edits: &[Edit], path: &Path, end: Instant) -> Result<()> {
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

pub fn map(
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
        // Analysis taps may be marked keep through elaboration. Physical
        // outputs and the protected partition define the mapping roots.
        format!(
            "setattr -unset keep a:tailor_analysis\nsynth -top {top} -noabc\ndfflibmap -liberty \"{lib}\"\n{abc} -liberty \"{lib}\"\nclean\n"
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

pub fn legality(bdd: &Bdd, root: Id) -> String {
    monitor(bdd, root)
}

// The isolated mapper gives the protected module deterministic cell and
// wire names. Compare the entire encoded circuit and its port interface.
pub fn check_partition(
    original: &Path,
    specialized: &Path,
    top: &str,
    expected: bool,
) -> Result<()> {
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

/// A standalone checker for the fetch environment. It is not synthesized
/// into the core or included in either area measurement.
pub fn monitor(b: &Bdd, legal: Id) -> String {
    let logic = legal_logic(b, legal, "inst");
    format!("module instruction_legal(input [31:0] inst, output legal);\n{logic}endmodule\n")
}
pub fn legal_logic(b: &Bdd, id: Id, port: &str) -> String {
    // Number by traversal, independent of which other BDDs happened to be
    // created during search. A fresh verification run can reproduce the file.
    let mut lines = "wire valid0 = 0; wire valid1 = 1;\n".to_string();
    let mut ids = std::collections::HashMap::from([(0, 0), (1, 1)]);
    fn visit(
        b: &Bdd,
        id: Id,
        ids: &mut std::collections::HashMap<Id, usize>,
        lines: &mut String,
        port: &str,
    ) -> usize {
        if let Some(&i) = ids.get(&id) {
            return i;
        }
        let Node(i, l, h) = b.nodes[id as usize];
        let l = visit(b, l, ids, lines, port);
        let h = visit(b, h, ids, lines, port);
        let n = ids.len();
        ids.insert(id, n);
        writeln!(
            lines,
            "wire valid{n} = {port}[{}] ? valid{h} : valid{l};",
            i - 1
        )
        .unwrap();
        n
    }
    let root = visit(b, id, &mut ids, &mut lines, port);
    writeln!(lines, "assign legal = valid{root};").unwrap();
    lines
}
