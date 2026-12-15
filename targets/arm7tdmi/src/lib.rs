pub mod arm32;
mod database;
use arm32::{arm, lower, program, stoke_arm};
pub use tailor_core::{
    bdd, bit, decoded_program, evaluator, instruction_semantics, isa_specification,
    semantic_matching, stoke, stoke_isa,
};
use tailor_core::{isa, search, target::ExecutionBackend};
// isaopt driver. Candidate estimates never substitute for a verified result.
mod hardware;
mod pipeline;
mod proof;
mod rewrite;
mod rtl;
mod superopt;
mod window;
use anyhow::{Context, Result, bail, ensure};
use bdd::Id;
use clap::{Parser, Subcommand};
use database::{Book, Database, Schedule};
use hardware::Core;
use isa::{Isa, Policy};
use program::Program;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

#[derive(Parser)]
#[command(about = "Application-specific ARM-state ISA specialization")]
struct Cli {
    /// Persistent STOKE results and attempt history, shared across applications.
    #[arg(long, global = true, default_value = ".tailor/rewrites.json")]
    database: PathBuf,
    /// Ignore persistent records. Keep within-run reuse enabled.
    #[arg(long, global = true)]
    no_cache: bool,
    /// Maximum STOKE searches per run. Zero disables new searches.
    #[arg(long, global = true, default_value_t = 32)]
    searches: usize,
    /// MCMC proposals per search.
    #[arg(long, global = true, default_value_t = 4096)]
    steps: usize,
    /// STOKE problem adapter. `generic` derives it from the shared ISA spec;
    /// see docs/stoke-isa.md for the measured comparison.
    #[arg(long, global = true, value_enum, default_value = "native")]
    stoke_adapter: tailor_core::stoke_isa::Adapter,
    #[arg(long, global = true, value_enum, default_value = "payoff")]
    schedule: Schedule,
    /// Minimize mapped area under this execution ratio instead of area x fetches.
    #[arg(long, global = true)]
    max_slowdown: Option<f64>,
    /// Omit gate-level execution. Static legality, interpreter and proofs still run.
    #[arg(long, global = true)]
    no_rtl: bool,
    /// Use the independent Yosys SAT miter even if the paired BDD proof succeeds.
    #[arg(long, global = true)]
    sat: bool,
    /// Give each illegal instruction its own trampoline. By default nearby
    /// trampolines in one basic block share a merged body.
    #[arg(long, global = true)]
    no_merge: bool,
    #[command(subcommand)]
    command: Action,
    #[arg(short, long, default_value = "results", global = true)]
    out: PathBuf,
    #[arg(long, default_value = "isa/arm.json", global = true)]
    isa: PathBuf,
    /// Optional pipeline binding. With this option --core is elaborated Yosys JSON.
    #[arg(long, global = true)]
    pipeline_binding: Option<PathBuf>,
    /// Mapping quality for new pipeline designs. Replay uses the saved mode.
    #[arg(long, global = true, value_enum)]
    pipeline_mapping: Option<pipeline::Mapping>,
    #[arg(long, default_value = "examples/arm32_core_syn.v", global = true)]
    core: PathBuf,
    #[arg(
        long,
        default_value = "examples/NangateOpenCellLibrary_typical.lib",
        global = true
    )]
    lib: PathBuf,
    #[arg(long,default_value_t=3600,global=true,value_parser=clap::value_parser!(u64).range(1..=3600))]
    budget: u64,
    #[arg(long, default_value_t = 1_500_000_000, global = true)]
    limit: u64,
    #[arg(long, default_value_t = 42, global = true)]
    seed: u64,
}
#[derive(Subcommand)]
enum Action {
    /// Profile, search, synthesize and verify.
    Optimize {
        input: PathBuf,
        /// Use the old fixed-preset search that keeps the whole lowering
        /// basis legal, for comparison with the default search.
        #[arg(long)]
        legacy_search: bool,
    },
    /// Apply a certified policy directly to the core.
    Specialize {
        policy: PathBuf,
        /// Prove a pipeline policy even when the general ARM rewriter cannot target it.
        #[arg(long)]
        hardware_only: bool,
        /// Compile and verify an application on the specialized pipeline.
        #[arg(long, conflicts_with = "hardware_only")]
        application: Option<PathBuf>,
    },
    /// Compile C or an Embench benchmark directory and check its translation.
    Rewrite { policy: PathBuf, input: PathBuf },
    /// Recheck a previous optimization using the original netlist.
    Verify {
        directory: PathBuf,
        /// Replay a standalone rewrite (no specialized netlist).
        #[arg(long)]
        software_only: bool,
    },
    /// Inspect field coverage and programmability without emitting a processor.
    Inspect { policy: PathBuf },
    /// Write the maximal legacy field candidate for manual editing.
    ExportCandidate { path: PathBuf },
    /// Inspect port-level instruction decode examples.
    Probe,
}
fn write(path: &Path, x: &impl serde::Serialize) -> Result<()> {
    fs::write(path, serde_json::to_string_pretty(x)?)?;
    Ok(())
}
fn certified(isa: &mut Isa, p: &Policy, basis: Id) -> Result<Id> {
    let legal = isa.restrict(p)?;
    ensure!(
        basis_available(isa, legal, basis),
        "restriction intersects the general lowering basis. Computational completeness cannot be certified"
    );
    Ok(legal)
}
/// The one completeness check. A sufficient condition: every encoding of the
/// constructive lowering basis is legal. All gates and reports derive from it.
fn basis_available(isa: &mut Isa, legal: Id, basis: Id) -> bool {
    let bad = isa.b.not(legal);
    !isa.b.intersects(bad, basis)
}
/// Recheck a searched policy. Failure disqualifies only this candidate.
fn admit(isa: &mut Isa, c: &search::Candidate, basis: Id) -> Result<Id> {
    let legal = certified(isa, &c.policy, basis)?;
    ensure!(
        c.legal == legal,
        "policy does not reproduce the searched encodings"
    );
    Ok(legal)
}
/// Register operand fields. `search::explore` keeps them unrestricted.
const REGISTER_FIELDS: [&str; 8] = ["rn", "rd", "rm", "rs", "hi", "lo", "mul_rd", "addend"];
/// Words every searched candidate must keep legal: program words that even
/// whole-image virtualization under `basis` cannot lower (the guaranteed
/// fallback, see `lower::rules`), and on the pipeline board the reset branch
/// and speculative filler. In-place, learned and paired replacements are not
/// counted on, since they depend on the candidate.
fn required_words(p: &Program, b: &bdd::Bdd, basis: Id, pipeline: bool) -> Vec<u32> {
    let mut words: Vec<u32> = p
        .code()
        .iter()
        .filter(|&&(pc, w)| {
            lower::Emit::new(b, basis, pc, program::EXTRA, true)
                .lower(w)
                .is_err()
        })
        .map(|&(_, w)| w)
        .chain(if pipeline {
            pipeline::FETCH.to_vec()
        } else {
            vec![]
        })
        .collect();
    words.sort_unstable();
    words.dedup();
    words
}
fn feasible(c: &search::Candidate) -> bool {
    (c.estimated_cycles, c.estimated_words) != rewrite::INFEASIBLE
}
/// Order the feasible candidates for measurement, keeping their indices.
fn shortlist(
    candidates: &[search::Candidate],
    cap: Option<f64>,
    form_index: Option<usize>,
) -> Vec<(usize, &search::Candidate)> {
    let mut list: Vec<_> = candidates
        .iter()
        .enumerate()
        .filter(|(_, c)| feasible(c))
        .collect();
    if let Some(cap) = cap {
        // Preserve the unconstrained Pareto set for later comparisons.
        list.sort_by(|(_, a), (_, b)| {
            ((a.estimated_cycles as f64) > cap)
                .cmp(&((b.estimated_cycles as f64) > cap))
                .then_with(|| a.estimated_area.total_cmp(&b.estimated_area))
                .then(a.estimated_cycles.cmp(&b.estimated_cycles))
        });
    }
    // Give the lower-complexity fallback a measured trial before
    // expensive policies with uncertain area and execution estimates.
    if let Some(slot) = list.iter().position(|(i, _)| Some(*i) == form_index) {
        list[..=slot].rotate_right(1);
    }
    list
}
/// True for failures of the environment rather than of one candidate: I/O,
/// a missing or killed tool (`timeout` exits 124, the shell 126/127), an
/// exhausted budget, or a missing binding. These abort `optimize`, so a broken
/// setup cannot pass as a run whose finalists were all rejected.
fn setup_error(err: &anyhow::Error) -> bool {
    let text = format!("{err:#}");
    err.chain().any(|e| e.is::<std::io::Error>())
        || [
            "time budget exhausted",
            "execution deadline",
            "missing legacy core binding",
            "exit status: 124",
            "exit status: 126",
            "exit status: 127",
        ]
        .iter()
        .any(|pattern| text.contains(pattern))
}
/// Record why a finalist was dropped. The search continues without it.
fn reject(log: &mut Vec<Value>, i: usize, c: &search::Candidate, stage: &str, reason: &str) {
    eprintln!("candidate {i} rejected at {stage}: {reason}");
    log.push(json!({"trial":i,"stage":stage,"reason":reason,"policy":c.policy}));
}
fn read(path: &Path) -> Result<Policy> {
    let source = fs::read_to_string(path).with_context(|| path.display().to_string())?;
    if serde_json::from_str::<Value>(&source)?
        .get("active_forms")
        .is_none()
    {
        return Ok(serde_json::from_str(&source)?);
    }
    // Preserve the TAILOR field disjunctions when serializing the result.
    // The port's base exclusions and the usual basis check still apply.
    let target = crate::arm32::definitions::isa();
    let cand =
        tailor_core::candidate_io::read_candidate(path, &target).map_err(anyhow::Error::msg)?;
    let forms = tailor_core::field_policy::fields(&target, &cand)?;
    use isa::Expr::*;
    let any = forms
        .into_iter()
        .map(|fields| All {
            all: fields
                .into_iter()
                .map(|options| Any {
                    any: options
                        .into_iter()
                        .map(|(mask, eq)| Eq {
                            field: "word".into(),
                            mask: Some(mask),
                            eq,
                        })
                        .collect(),
                })
                .collect(),
        })
        .collect();
    Ok(Policy {
        exclude: vec![Not {
            not: Box::new(Any { any }),
        }],
        basis_only: false,
    })
}
fn remaining(deadline: Instant) -> Result<u64> {
    let n = deadline.saturating_duration_since(Instant::now()).as_secs();
    ensure!(n > 0, "time budget exhausted");
    Ok(n)
}
fn describe(out: &Path, p: &Policy, isa: &Isa, l: Id, basis: bool) -> Result<()> {
    write(&out.join("restricted-isa.json"), p)?;
    write(&out.join("isa-definition.json"), &isa.def)?;
    fs::write(
        out.join("instruction_legal.v"),
        tailor_core::pipeline::monitor(&isa.b, l),
    )?;
    let basis_status = if basis {
        "The general lowering basis is available."
    } else {
        "The policy does not retain the general lowering basis."
    };
    let mut md = format!(
        "# Restricted ARM ISA\n\n{basis_status} All matching exclusions apply.\n\n| Form | Availability |\n|---|---|\n"
    );
    for (name, id) in &isa.forms {
        let status = if !isa.b.intersects(*id, l) {
            "Removed"
        } else {
            "Available subject to exclusions"
        };
        md += &format!("| {name} | {status} |\n")
    }
    md += &format!("\n```json\n{}\n```\n", serde_json::to_string_pretty(p)?);
    fs::write(out.join("restricted-isa.md"), md)?;
    Ok(())
}
struct ArmExecution;

impl ExecutionBackend for ArmExecution {
    type Image = Program;
    type Execution = arm::Run;

    fn validate(&self, image: &Program, bdd: &bdd::Bdd, legal: Id) -> Result<()> {
        rewrite::validate(image, bdd, legal)
    }

    fn execute(&self, image: &Program, limit: u64, end: Instant) -> Result<arm::Run> {
        arm::run(image, limit, end)
    }

    fn same(&self, expected: &arm::Run, result: &arm::Run) -> bool {
        expected.same(result)
    }
}

struct Job<'a> {
    cfg: &'a Cli,
    deadline: Instant,
    started: Instant,
}
impl Job<'_> {
    fn core(&self, isa: &mut Isa) -> Result<Core> {
        Core::load(
            &self.cfg.core,
            &self.cfg.lib,
            isa.def
                .hardware
                .as_ref()
                .context("missing legacy core binding")?,
            &mut isa.b,
        )
    }
    fn compile(&self, input: &Path, isa: &Isa) -> Result<(Program, arm::Run)> {
        let p = program::compile(input, &self.cfg.out, remaining(self.deadline)?)?;
        let run =
            ArmExecution.execute_legal(&p, &isa.b, isa.base, self.cfg.limit, self.deadline)?;
        ensure!(
            !input.is_dir() || run.status == 0,
            "Embench self-check failed ({})",
            run.status
        );
        eprintln!(
            "Profiled {} instructions, {} ARM words",
            run.cycles,
            p.code().len()
        );
        let blocks = &p.analysis().blocks;
        let live = &p.analysis().live_out;
        let sites:Vec<_>=p.code().iter().enumerate().map(|(i,&(pc,w))|{
            let f=run.counts[((pc-program::TEXT)/4)as usize];
            json!({"pc":pc,"block":blocks[i],"word":w,"live":live[i],"fetched":f.fetched,"taken":f.taken,"loop_extra":f.loop_extra})
        }).collect();
        write(&self.cfg.out.join("profile.json"), &sites)?;
        Ok((p, run))
    }
    fn translate(
        &self,
        out: &Path,
        isa: &Isa,
        l: Id,
        p: &Program,
        baseline: &arm::Run,
        book: &Book,
    ) -> Result<Value> {
        let merge = !self.cfg.no_merge;
        let plan = rewrite::rewrite(p, &isa.b, l, book, merge)?;
        write(&out.join("selected-rewrites.json"), &plan.learned)?;
        // Replay needs the translation mode to rebuild the identical plan.
        write(
            &out.join("rewrite-options.json"),
            &json!({"merge_windows": merge}),
        )?;
        let q = plan.save(p, out)?;
        rewrite::validate(&q, &isa.b, l)?;
        plan.audit(p, &q, out, remaining(self.deadline)?.min(20))?;
        let result = ArmExecution.execute(&q, self.cfg.limit, self.deadline)?;
        ensure!(
            ArmExecution.same(baseline, &result),
            "differential execution mismatch"
        );
        fs::write(out.join("stdout.bin"), &result.stdout)?;
        Ok(
            json!({"original_cycles":baseline.cycles,"cycles":result.cycles,"original_words":p.code().len(),"words":q.code().len()+q.extra.len(),"status":result.status,"virtualized":plan.virtualized,"patched":plan.patches.len(),"enumerated_pairs":plan.pair_count(),"stoke_sites":plan.learned.len(),"merged_windows":plan.windows,"merged_slots":plan.window_slots}),
        )
    }
    fn rewrite_application(&self, input: &Path, isa: &Isa, legal: Id) -> Result<(arm::Run, Value)> {
        let (p, baseline) = self.compile(input, isa)?;
        let mut db = Database::open(self.cfg)?;
        db.improve(
            &rewrite::profile(&p, &baseline, false).groups,
            &isa.b,
            &[legal],
            self.cfg.searches,
            self.deadline,
        );
        db.save(self.cfg)?;
        let stats = self.translate(&self.cfg.out, isa, legal, &p, &baseline, &db.book)?;
        program::disasm(&self.cfg.out)?;
        Ok((baseline, stats))
    }
    fn hardware(&self, out: &Path, core: &Core, isa: &Isa, l: Id) -> Result<Value> {
        let t = core.trim(&isa.b, l);
        let v = out.join("core_specialized.v");
        fs::write(&v, core.emit(&t))?;
        let measured = proof::synth(
            isa.def
                .hardware
                .as_ref()
                .context("missing legacy core binding")?,
            out,
            &v,
            &self.cfg.lib,
            "core_resynthesized",
            remaining(self.deadline)?.min(30),
        )?;
        Ok(
            json!({"input_cells":core.count,"input_area":core.area,"kept_cells":t.kept,"estimated_area":t.area,"mapped_area":measured}),
        )
    }
    fn prove(&self, out: &Path, isa: &Isa, l: Id, core: &Core) -> Result<()> {
        if !self.cfg.sat {
            match core.prove_pairs(
                &isa.b,
                l,
                &fs::read_to_string(out.join("core_specialized.v"))?,
            ) {
                Ok(log) => {
                    fs::write(out.join("proof.log"), log)?;
                    return Ok(());
                }
                Err(e) => eprintln!("Pair proof: {e}. Trying independent Yosys SAT miter."),
            }
        }
        proof::prove(
            isa.def
                .hardware
                .as_ref()
                .context("missing legacy core binding")?,
            out,
            &isa.b,
            l,
            &self.cfg.core,
            &self.cfg.lib,
            remaining(self.deadline)?.min(120),
        )
    }
    fn replay_legacy_hardware(&self, out: &Path, isa: &mut Isa, l: Id) -> Result<()> {
        let core = self.core(isa)?;
        let src = out.join("core_specialized.v");
        if !self.cfg.sat && fs::read(&src)? == fs::read(&self.cfg.core)? {
            fs::write(
                out.join("proof.log"),
                "Reference selected. Netlists are identical.\n",
            )?;
        } else {
            self.prove(out, isa, l, &core)?;
        }
        // Rebuild the mapped output using the same synthesis flow. This
        // detects stale or edited artifacts while still trusting the mapper.
        proof::synth(
            isa.def
                .hardware
                .as_ref()
                .context("missing legacy core binding")?,
            out,
            &src,
            &self.cfg.lib,
            "remapped",
            remaining(self.deadline)?.min(30),
        )?;
        ensure!(
            fs::read(out.join("remapped.v"))? == fs::read(out.join("core_resynthesized.v"))?,
            "mapped Verilog differs from reproducible synthesis, check Yosys and ABC versions"
        );
        Ok(())
    }
    fn optimize(&self, input: &Path, isa: &mut Isa, basis: Id, legacy_search: bool) -> Result<()> {
        let out = &self.cfg.out;
        let (p, baseline) = self.compile(input, isa)?;
        let mut pipeline = self.pipeline(out, isa)?;
        let core = if pipeline.is_none() {
            Some(self.core(isa)?)
        } else {
            None
        };
        let anchor = isa.def.search.anchor.clone();
        let small = certified(isa, &anchor, basis)?;
        let (area, calibration) = if let Some(model) = pipeline.as_mut() {
            pipeline::check_fetch(&isa.b, isa.base)?;
            ensure!(
                !(self.cfg.no_rtl && self.cfg.max_slowdown.is_some()),
                "pipeline cycle caps require gate simulation"
            );
            let until =
                Instant::now() + Duration::from_secs((remaining(self.deadline)? / 3).max(1));
            model.propose(&mut isa.b, small, &self.cfg.lib, until)?;
            (model.baseline, [0., 0.])
        } else {
            let core = core.as_ref().unwrap();
            let area = proof::synth(
                isa.def
                    .hardware
                    .as_ref()
                    .context("missing legacy core binding")?,
                out,
                &self.cfg.core,
                &self.cfg.lib,
                "baseline",
                remaining(self.deadline)?.min(30),
            )?;
            let t = core.trim(&isa.b, small);
            let full = core.trim(&isa.b, isa.base);
            let src = out.join("anchor.v");
            fs::write(&src, core.emit(&t))?;
            let low = proof::synth(
                isa.def
                    .hardware
                    .as_ref()
                    .context("missing legacy core binding")?,
                out,
                &src,
                &self.cfg.lib,
                "anchor_mapped",
                remaining(self.deadline)?.min(30),
            )?;
            let slope = ((area - full.area) - (low - t.area))
                / (full.adders.saturating_sub(t.adders).max(1) as f64);
            (area, [low - t.area - slope * t.adders as f64, slope])
        };
        let pipeline_baseline = if let Some(model) = pipeline.as_ref().filter(|_| !self.cfg.no_rtl)
        {
            Some(self.pipeline_gate(
                &model.binding,
                &out.join("gate-original"),
                &out.join("baseline.v"),
                &out.join("application_original.elf"),
                &baseline,
                isa,
                isa.base,
            )?)
        } else {
            None
        };
        let until = self.started + Duration::from_secs(self.cfg.budget * 2 / 3);
        let profile = rewrite::profile(&p, &baseline, !self.cfg.no_merge);
        let mut db = Database::open(self.cfg)?;
        let search_started = Instant::now();
        let estimate_area = |bdd: &bdd::Bdd, legal| {
            if let Some(model) = &pipeline {
                model.estimate(bdd, legal)
            } else {
                let t = core.as_ref().unwrap().trim(bdd, legal);
                t.area + calibration[0] + calibration[1] * t.adders as f64
            }
        };
        let search_cap = self.cfg.max_slowdown.map(|v| v * baseline.cycles as f64);
        let found = if legacy_search {
            search::run(
                isa,
                basis,
                estimate_area,
                &mut ArmFeedback(&profile, &mut db),
                search_cap,
                pipeline.is_some(),
                self.cfg.seed,
                until,
            )?
        } else {
            // The rules accept exactly the policies that keep `basis`, so
            // `admit` below still holds for every searched candidate.
            let rules = lower::rules(&mut isa.b);
            let mut viable = |b: &mut bdd::Bdd, legal: Id| Ok(rules.solve(b, legal).is_ok());
            let program_words: Vec<u32> = p.code().iter().map(|&(_, w)| w).collect();
            let required = required_words(&p, &isa.b, basis, pipeline.is_some());
            let mut options = search::Options::new(&mut viable, until);
            options.program_words = &program_words;
            options.required_words = &required;
            // Register operands keep no pattern genes, as on RISC-V, so the
            // search spends its time on forms and the remaining fields.
            options.fixed_fields = &REGISTER_FIELDS;
            options.cap = search_cap;
            options.pipeline = pipeline.is_some();
            options.seed = self.cfg.seed;
            search::explore(
                isa,
                options,
                estimate_area,
                &mut ArmFeedback(&profile, &mut db),
            )?
        };
        let search_seconds = search_started.elapsed().as_secs_f64();
        eprintln!(
            "{} candidates, {} generations, {} Pareto points in {:.2}s",
            found.evaluated,
            found.generations,
            found.front.len(),
            search_seconds
        );
        db.save(self.cfg)?;
        write(&out.join("pareto.json"), &found.front)?;
        write(
            &out.join("search.json"),
            &json!({"search":if legacy_search {"run"} else {"explore"},
            "evaluated":found.evaluated,"generations":found.generations,
            "rejected":found.rejected,"infeasible":found.infeasible,
            "stop":format!("{:?}",found.stop),"seconds":search_seconds}),
        )?;
        let mut candidates = found.front.clone();
        let form_index = found.form_probe.as_ref().map(|probe| {
            if let Some(index) = candidates.iter().position(|c| c.legal == probe.legal) {
                index
            } else {
                candidates.push(probe.clone());
                candidates.len() - 1
            }
        });
        let mut rejected = vec![];
        for (i, c) in candidates.iter().enumerate().filter(|(_, c)| !feasible(c)) {
            reject(
                &mut rejected,
                i,
                c,
                "estimate",
                "no native or virtualized lowering",
            );
        }
        let cap = self
            .cfg
            .max_slowdown
            .map(|ratio| ratio * baseline.cycles as f64);
        let shortlist = shortlist(&candidates, cap, form_index);
        // Re-rank a shortlist using actual linked executions and matched ABC maps.
        let mut trials = vec![];
        let mut measured = vec![];
        let reference_isa = isa.base;
        // An inconclusive late pipeline trial must leave time to emit the
        // already checked reference and select from the proved candidates.
        let reserve = if pipeline.is_some() {
            (self.cfg.budget / 3).min(60)
        } else {
            0
        };
        let trial_job = Job {
            cfg: self.cfg,
            deadline: self.deadline - Duration::from_secs(reserve),
            started: self.started,
        };
        let mut trial = 0;
        let single_cycle = pipeline.is_none();
        for (i, c) in shortlist
            .into_iter()
            .filter(|(_, c)| single_cycle || c.legal != reference_isa)
        {
            if measured.len() == 5 || (pipeline.is_none() && trial == 5) {
                break;
            }
            let time = trial_job.deadline.saturating_duration_since(Instant::now());
            if (pipeline.is_some() || trial > 0) && time.as_secs() < 12 {
                break;
            }
            let l = match admit(isa, c, basis) {
                Ok(l) => l,
                Err(err) => {
                    // Nothing was measured, so leave the trial slot available.
                    reject(&mut rejected, i, c, "completeness", &err.to_string());
                    continue;
                }
            };
            trial += 1;
            let dir = out.join(format!("trial-{i}"));
            fs::create_dir_all(&dir)?;
            let sw = match trial_job.translate(&dir, isa, l, &p, &baseline, &db.book) {
                Ok(sw) => sw,
                Err(err) => {
                    reject(&mut rejected, i, c, "software", &err.to_string());
                    continue;
                }
            };
            if let Some((clocks, cap)) = pipeline_baseline.zip(self.cfg.max_slowdown) {
                // This core issues at most one instruction per cycle.
                // A candidate above the cap even at that rate cannot qualify.
                if sw["cycles"].as_u64().unwrap() as f64 > cap * clocks as f64 {
                    eprintln!(
                        "pipeline candidate {i}: instruction-count lower bound exceeds clock cap"
                    );
                    continue;
                }
            }
            let hw = if let Some(model) = pipeline.as_mut() {
                match trial_job.pipeline_trial(model, &dir, isa, l) {
                    Ok((mut hw, certified)) => {
                        // The hardware proof holds whatever the gate checks
                        // below decide, so later stricter trials may reuse it.
                        hw["certificate_added"] = json!(model.register(&mut isa.b, &certified)?);
                        hw
                    }
                    Err(err) if setup_error(&err) => return Err(err),
                    Err(err) => {
                        reject(&mut rejected, i, c, "hardware", &err.to_string());
                        continue;
                    }
                }
            } else {
                match self.hardware(&dir, core.as_ref().unwrap(), isa, l) {
                    Ok(hw) => hw,
                    Err(err) if setup_error(&err) => return Err(err),
                    Err(err) => {
                        reject(&mut rejected, i, c, "hardware", &err.to_string());
                        continue;
                    }
                }
            };
            let mut cycles = sw["cycles"].as_u64().unwrap();
            let mut reference_cycles = baseline.cycles;
            let mut measured_cycles = None;
            if let Some(model) = &pipeline {
                if let Some(n) = pipeline_baseline {
                    reference_cycles = n;
                    match trial_job.pipeline_gate(
                        &model.binding,
                        &dir.join("gate-specialized"),
                        &dir.join("core_resynthesized.v"),
                        &dir.join("application_rewritten.elf"),
                        &baseline,
                        isa,
                        l,
                    ) {
                        Ok(measured) => {
                            cycles = measured;
                            measured_cycles = Some(json!({"original":n,"restricted":measured}));
                        }
                        Err(err) if setup_error(&err) => return Err(err),
                        Err(err) => {
                            reject(&mut rejected, i, c, "gate simulation", &err.to_string());
                            write(&dir.join("gate-failure.json"), &err.to_string())?;
                            continue;
                        }
                    }
                }
            }
            let score = hw["mapped_area"].as_f64().unwrap() / area * cycles as f64
                / reference_cycles as f64;
            eprintln!(
                "trial {i}: area {}, cost {cycles}, normalized product {score:.4}",
                hw["mapped_area"]
            );
            let words = sw["words"].as_u64().unwrap();
            let mut item = json!({"trial":i,"policy":c.policy,"hardware":hw,"software":sw,"normalized_product":score,
                "estimated_mapped_area":c.estimated_area,"estimated_cycles":c.estimated_cycles,
                "estimated_words":c.estimated_words});
            if let Some(cycles) = measured_cycles {
                item["gate_cycles"] = cycles;
            }
            measured.push(item.clone());
            if self
                .cfg
                .max_slowdown
                .is_none_or(|cap| cycles as f64 <= cap * reference_cycles as f64)
            {
                let objective = if self.cfg.max_slowdown.is_some() {
                    hw["mapped_area"].as_f64().unwrap() / area
                } else {
                    score
                };
                trials.push((objective, words, i, item, dir));
            }
        }
        write(&out.join("rejected.json"), &rejected)?;
        // Keep the original as an explicit fallback for failed or slower trials.
        {
            let dir = out.join("reference");
            fs::create_dir_all(&dir)?;
            let sw = self.translate(&dir, isa, isa.base, &p, &baseline, &db.book)?;
            let hw = if let Some(model) = &pipeline {
                self.pipeline_trial(model, &dir, isa, isa.base)?.0
            } else {
                let core = core.as_ref().unwrap();
                fs::copy(&self.cfg.core, dir.join("core_specialized.v"))?;
                fs::copy(out.join("baseline.v"), dir.join("core_resynthesized.v"))?;
                fs::copy(out.join("baseline.log"), dir.join("core_resynthesized.log"))?;
                json!({"input_cells":core.count,"input_area":core.area,"estimated_area":core.area,
                    "kept_cells":core.count,"mapped_area":area})
            };
            let mut item = json!({"trial":"reference","hardware":hw,"software":sw,"normalized_product":1.0,
                "estimated_mapped_area":area,"estimated_cycles":baseline.cycles,"estimated_words":p.code().len()});
            if let Some(cycles) = pipeline_baseline {
                item["gate_cycles"] = json!({"original":cycles,"restricted":cycles});
            }
            measured.push(item.clone());
            trials.push((1., p.code().len() as u64, candidates.len(), item, dir));
        }
        write(&out.join("measured.json"), &measured)?;
        trials.sort_by(|x, y| x.0.total_cmp(&y.0).then(x.1.cmp(&y.1)));
        if pipeline.is_none() && !self.cfg.no_rtl {
            rtl::measure(
                &out.join("gate-original"),
                &self.cfg.core,
                &self.cfg.lib,
                &out.join("application_original.elf"),
                &baseline,
                baseline.cycles,
                self.deadline,
            )?;
        }
        // Candidates that reached the final ranking and then failed a check.
        let mut final_rejects = 0;
        for (_, _, i, mut item, dir) in trials {
            let (policy, legal) = if let Some(c) = candidates.get(i) {
                if let Some(core) = &core {
                    eprintln!("Proving trial {i} against original state boundaries");
                    if let Err(e) = self.prove(&dir, isa, c.legal, core) {
                        // A failed proof stays on record with its policy.
                        reject(&mut rejected, i, c, "proof", &e.to_string());
                        write(&out.join("rejected.json"), &rejected)?;
                        final_rejects += 1;
                        continue;
                    }
                }
                (c.policy.clone(), c.legal)
            } else {
                if pipeline.is_none() {
                    ensure!(fs::read(&self.cfg.core)? == fs::read(dir.join("core_specialized.v"))?);
                    fs::write(
                        dir.join("proof.log"),
                        "Reference selected. Netlists are identical.\n",
                    )?;
                }
                (Policy::default(), isa.base)
            };
            if pipeline.is_none() && !self.cfg.no_rtl {
                let n = item["software"]["cycles"].as_u64().unwrap();
                match rtl::measure(
                    &dir.join("gate-specialized"),
                    &dir.join("core_specialized.v"),
                    &self.cfg.lib,
                    &dir.join("application_rewritten.elf"),
                    &baseline,
                    n,
                    self.deadline,
                ) {
                    Ok(cycles) => {
                        item["gate_cycles"] =
                            json!({"original":baseline.cycles,"restricted":cycles})
                    }
                    Err(e) => {
                        eprintln!("gate simulation failed: {e}");
                        write(&dir.join("gate-failure.json"), &e.to_string())?;
                        if let Some(c) = candidates.get(i) {
                            reject(&mut rejected, i, c, "final gate simulation", &e.to_string());
                            write(&out.join("rejected.json"), &rejected)?;
                            final_rejects += 1;
                        }
                        continue;
                    }
                }
            }
            for f in [
                "selected-rewrites.json",
                "rewrite-options.json",
                "application_rewritten.elf",
                "stdout.bin",
                "rewrites.smt2",
                "rewrites.log",
                "core_specialized.v",
                "core_resynthesized.v",
                "proof.log",
                "core_resynthesized.log",
            ] {
                fs::copy(dir.join(f), out.join(f))?;
            }
            if pipeline.is_some() {
                for f in [
                    "core_specialized.json",
                    "pipeline-edits.json",
                    "pipeline-proof.json",
                    "core_resynthesized-logic-audit.json",
                ] {
                    fs::copy(dir.join(f), out.join(f))?;
                }
            }
            program::disasm(out)?;
            let has_basis = basis_available(isa, legal, basis);
            describe(out, &policy, isa, legal, has_basis)?;
            item["baseline_mapped_area"] = json!(area);
            item["evaluated"] = json!(found.evaluated);
            item["search_seconds"] = json!(search_seconds);
            item["generations"] = json!(found.generations);
            item["seed"] = json!(self.cfg.seed);
            item["seconds"] = json!(self.started.elapsed().as_secs_f64());
            let hw = &item["hardware"];
            let sw = &item["software"];
            let product_metric = if pipeline_baseline.is_some() {
                "pipeline clocks"
            } else {
                "executed instructions"
            };
            let report = format!(
                "# ARM specialization\n\n| Metric | Original | Specialized |\n|---|---:|---:|\n| Mapped area | {area:.3} | {} |\n| Executed instructions | {} | {} |\n| ARM words | {} | {} |\n\nThe search evaluated {} ISAs. Normalized area × {product_metric} is {:.4}. Lower is better.\n\nFormal verification proved the commented core equivalent under the restricted input predicate. The two ELF runs agreed on exit status, output and globals/heap. See restricted-isa.md for exclusions and measured.json for shortlist results.\n",
                hw["mapped_area"],
                sw["original_cycles"],
                sw["cycles"],
                sw["original_words"],
                sw["words"],
                found.evaluated,
                item["normalized_product"].as_f64().unwrap()
            );
            let report = if let Some(cycles) =
                item.get("gate_cycles").filter(|_| pipeline.is_some())
            {
                format!(
                    "{report}\nMeasured pipeline clocks are {} original and {} specialized. Selection uses mapped area and measured clocks.\n",
                    cycles["original"], cycles["restricted"]
                )
            } else if pipeline.is_some() {
                format!(
                    "{report}\nInstruction counts are proxies. Pipeline clocks were not measured.\n"
                )
            } else {
                report
            };
            let report = format!(
                "{report}\nSelection objective is {}. Gate simulation {}. STOKE sites {}.\n",
                self.cfg
                    .max_slowdown
                    .map(|x| format!("minimum mapped area under {x}× {product_metric}"))
                    .unwrap_or_else(|| format!("minimum area times {product_metric}")),
                if self.cfg.no_rtl { "skipped" } else { "passed" },
                sw["stoke_sites"]
            );
            // Say plainly when no restricted design survived its checks.
            let finalist_rejects = rejected.iter().filter(|r| r["stage"] != "estimate").count();
            let report = if i < candidates.len() || finalist_rejects == 0 {
                report
            } else if measured.len() - 1 == final_rejects {
                format!(
                    "{report}\nEvery finalist was rejected ({finalist_rejects} rejections, see rejected.json). The original core and program are reported.\n"
                )
            } else {
                format!(
                    "{report}\nThe original design was selected. {finalist_rejects} finalist rejections are listed in rejected.json.\n"
                )
            };
            item["rejected_finalists"] = json!(finalist_rejects);
            item["max_slowdown"] = json!(self.cfg.max_slowdown);
            item["seconds"] = json!(self.started.elapsed().as_secs_f64());
            fs::write(out.join("report.md"), &report)?;
            println!("{report}");
            write(&out.join("metrics.json"), &item)?;
            return verification(out, true, true, !self.cfg.no_rtl, has_basis);
        }
        bail!("no finalist passed both execution and hardware verification within the budget")
    }
}
/// `basis` is the result of `basis_available`, not an assumption of the caller.
fn verification(
    out: &Path,
    hardware: bool,
    software: bool,
    gates: bool,
    basis: bool,
) -> Result<()> {
    write(
        &out.join("verification.json"),
        &json!({"complete":true,"gate_execution_checked":gates,"basis_certified":basis,"hardware_proved":hardware,"software_checked":software}),
    )
}
pub fn run(args: Vec<std::ffi::OsString>) -> Result<()> {
    let cfg = Cli::parse_from(args);
    ensure!(
        cfg.max_slowdown.is_none_or(|v| v.is_finite() && v >= 1.),
        "max-slowdown must be finite and >= 1"
    );
    ensure!(
        cfg.pipeline_mapping.is_none() || cfg.pipeline_binding.is_some(),
        "--pipeline-mapping requires --pipeline-binding"
    );
    let started = Instant::now();
    let job = Job {
        cfg: &cfg,
        started,
        deadline: started + Duration::from_secs(cfg.budget),
    };
    let mut isa = load_isa(&cfg.isa)?;
    let basis = lower::basis(&mut isa.b);
    let out = &cfg.out;
    if !matches!(
        cfg.command,
        Action::Verify { .. }
            | Action::Inspect { .. }
            | Action::ExportCandidate { .. }
            | Action::Probe
    ) {
        fs::create_dir_all(out)?;
        write(&out.join("verification.json"), &json!({"complete":false}))?;
    }
    match &cfg.command {
        Action::Inspect { policy } => {
            let p = read(policy)?;
            let legal = isa.restrict(&p)?;
            let has_basis = basis_available(&mut isa, legal, basis);
            let barred = isa.b.not(legal);
            let missing = isa.b.and(basis, barred);
            println!(
                "{}",
                json!({"legal_words":isa.b.count(legal),"basis_certified":has_basis,
                "missing_basis_words":isa.b.count(missing)})
            );
            Ok(())
        }
        Action::ExportCandidate { path } => {
            tailor_core::candidate_io::write_max_candidate(path, &crate::arm32::definitions::isa())
                .map_err(anyhow::Error::msg)
        }
        Action::Probe => {
            if let Some(binding) = &cfg.pipeline_binding {
                println!("{}", pipeline::inspect(binding, &cfg.core)?);
            } else {
                println!("{}", job.core(&mut isa)?.probes()?);
            }
            Ok(())
        }
        Action::Optimize {
            input,
            legacy_search,
        } => job.optimize(input, &mut isa, basis, *legacy_search),
        Action::Specialize {
            policy,
            hardware_only,
            application,
        } => {
            ensure!(
                (!hardware_only && application.is_none()) || cfg.pipeline_binding.is_some(),
                "--hardware-only and --application require --pipeline-binding"
            );
            let pol = read(policy)?;
            let l = if *hardware_only {
                isa.restrict(&pol)?
            } else {
                certified(&mut isa, &pol, basis)?
            };
            let has_basis = basis_available(&mut isa, l, basis);
            if cfg.pipeline_binding.is_some() {
                let hw = job.pipeline_specialize(out, &mut isa, l, application.as_deref())?;
                describe(out, &pol, &isa, l, has_basis)?;
                write(&out.join("metrics.json"), &hw)?;
                println!("{hw}");
                return verification(
                    out,
                    true,
                    application.is_some(),
                    application.is_some() && !cfg.no_rtl,
                    has_basis,
                );
            }
            let core = job.core(&mut isa)?;
            let mut hw = job.hardware(out, &core, &isa, l)?;
            hw["baseline_mapped_area"] = json!(proof::synth(
                isa.def
                    .hardware
                    .as_ref()
                    .context("missing legacy core binding")?,
                out,
                &cfg.core,
                &cfg.lib,
                "baseline",
                remaining(job.deadline)?.min(30)
            )?);
            job.prove(out, &isa, l, &core)?;
            describe(out, &pol, &isa, l, has_basis)?;
            write(&out.join("metrics.json"), &hw)?;
            println!("{hw}");
            verification(out, true, false, false, has_basis)
        }
        Action::Rewrite { policy, input } => {
            let pol = read(policy)?;
            let l = certified(&mut isa, &pol, basis)?;
            let has_basis = basis_available(&mut isa, l, basis);
            let (_, stats) = job.rewrite_application(input, &isa, l)?;
            if let Some(binding) = &cfg.pipeline_binding {
                write(
                    &out.join(pipeline::MANIFEST),
                    &pipeline::Binding::load(binding)?,
                )?;
            }
            describe(out, &pol, &isa, l, has_basis)?;
            write(&out.join("metrics.json"), &stats)?;
            println!("{stats}");
            verification(out, false, true, false, has_basis)
        }
        Action::Verify {
            directory,
            software_only,
        } => {
            write(
                &directory.join("verification.json"),
                &json!({"complete":false}),
            )?;
            let definition: Value =
                serde_json::from_slice(&fs::read(directory.join("isa-definition.json"))?)?;
            ensure!(
                definition == serde_json::to_value(&isa.def)?,
                "pass --isa with the original ISA definition"
            );
            let policy = read(&directory.join("restricted-isa.json"))?;
            let hardware_only = !*software_only
                && directory.join("core_specialized.v").is_file()
                && !directory.join("application_original.elf").exists()
                && !directory.join("application_rewritten.elf").exists();
            let pipeline_hardware_only =
                hardware_only && directory.join(pipeline::MANIFEST).is_file();
            let l = if pipeline_hardware_only {
                isa.restrict(&policy)?
            } else {
                certified(&mut isa, &policy, basis)?
            };
            ensure!(
                fs::read_to_string(directory.join("instruction_legal.v"))?
                    == tailor_core::pipeline::monitor(&isa.b, l),
                "instruction monitor does not match policy"
            );
            let has_basis = basis_available(&mut isa, l, basis);
            if pipeline_hardware_only {
                return job.pipeline_verify_specialization(directory, &isa, l, has_basis);
            }
            if hardware_only {
                job.replay_legacy_hardware(directory, &mut isa, l)?;
                println!("Constrained hardware equivalence and remapping passed.");
                return verification(directory, true, false, false, has_basis);
            }
            let p = Program::load(&directory.join("application_original.elf"))?;
            let q = Program::load(&directory.join("application_rewritten.elf"))?;
            rewrite::validate(&p, &isa.b, isa.base)?;
            rewrite::validate(&q, &isa.b, l)?;
            let selected: Vec<database::Recipe> =
                serde_json::from_slice(&fs::read(directory.join("selected-rewrites.json"))?)?;
            let mut book = Book::default();
            for r in &selected {
                book.put(r.clone());
            }
            // Outputs without the options file predate block merging.
            let options = directory.join("rewrite-options.json");
            let merge = options.exists() && {
                let v: Value = serde_json::from_slice(&fs::read(&options)?)?;
                v["merge_windows"].as_bool() == Some(true)
            };
            let plan = rewrite::rewrite(&p, &isa.b, l, &book, merge)?;
            ensure!(plan.learned == selected, "STOKE audit records differ");
            plan.audit(&p, &q, directory, remaining(job.deadline)?.min(20))?;
            let original = arm::run(&p, cfg.limit, job.deadline)?;
            let rewritten = arm::run(&q, cfg.limit, job.deadline)?;
            ensure!(
                original.same(&rewritten)
                    && original.stdout == fs::read(directory.join("stdout.bin"))?,
                "execution or output mismatch"
            );
            let metrics: Value =
                serde_json::from_slice(&fs::read(directory.join("metrics.json"))?)?;
            let sw = metrics.get("software").unwrap_or(&metrics);
            ensure!(
                sw["cycles"] == rewritten.cycles
                    && sw["original_cycles"] == original.cycles
                    && sw["status"] == original.status,
                "saved execution metrics differ"
            );
            if directory.join(pipeline::MANIFEST).is_file() || cfg.pipeline_binding.is_some() {
                return job.pipeline_verify(
                    directory,
                    &isa,
                    l,
                    &original,
                    &metrics,
                    *software_only,
                    has_basis,
                );
            }
            if let Some(cap) = metrics["max_slowdown"].as_f64() {
                ensure!(
                    rewritten.cycles as f64 <= cap * original.cycles as f64,
                    "measured slowdown exceeds cap"
                );
            }
            if *software_only {
                if !cfg.no_rtl {
                    for (label, run) in [("original", &original), ("rewritten", &rewritten)] {
                        rtl::measure(
                            &directory.join("gate-original"),
                            &cfg.core,
                            &cfg.lib,
                            &directory.join(format!("application_{label}.elf")),
                            &original,
                            run.cycles,
                            job.deadline,
                        )?;
                    }
                }
                println!("Software legality, proof replay and execution passed.");
                return verification(directory, false, true, !cfg.no_rtl, has_basis);
            }
            job.replay_legacy_hardware(directory, &mut isa, l)?;
            let src = directory.join("core_specialized.v");
            if !cfg.no_rtl {
                rtl::measure(
                    &directory.join("gate-original"),
                    &cfg.core,
                    &cfg.lib,
                    &directory.join("application_original.elf"),
                    &original,
                    original.cycles,
                    job.deadline,
                )?;
                let selected = metrics["trial"]
                    .as_u64()
                    .map_or_else(|| "reference".into(), |i| format!("trial-{i}"));
                rtl::measure(
                    &directory.join(selected).join("gate-specialized"),
                    &src,
                    &cfg.lib,
                    &directory.join("application_rewritten.elf"),
                    &original,
                    rewritten.cycles,
                    job.deadline,
                )?;
            }
            println!("Legality, execution, constrained hardware equivalence and remapping passed.");
            verification(directory, true, true, !cfg.no_rtl, has_basis)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture(path: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(path)
    }
    fn arm() -> Isa {
        load_isa(&fixture("isa/arm.json")).unwrap()
    }
    /// Union of the encodings the lowering rules require.
    fn rule_floor(isa: &mut Isa) -> (tailor_core::capability::RuleSet, Id) {
        let rules = lower::rules(&mut isa.b);
        let sets: Vec<Id> = rules
            .rules()
            .iter()
            .flat_map(|r| r.encodings.iter().map(|e| e.set))
            .collect();
        let floor = sets.into_iter().fold(0, |acc, set| isa.b.or(acc, set));
        (rules, floor)
    }
    #[test]
    fn lowering_rules_partition_the_basis() {
        let mut isa = arm();
        let basis = lower::basis(&mut isa.b);
        let (rules, floor) = rule_floor(&mut isa);
        // The emitter follows the fixed basis only, so the rules must say
        // exactly that: viable if and only if the basis stays legal.
        assert_eq!(floor, basis);
        assert!(rules.solve(&isa.b, isa.base).is_ok());
        assert!(rules.solve(&isa.b, basis).is_ok());
        for rule in rules.rules() {
            for e in &rule.encodings {
                let keep = isa.b.not(e.set);
                let legal = isa.b.and(isa.base, keep);
                assert!(rules.solve(&isa.b, legal).is_err(), "{}", rule.name);
            }
        }
    }
    #[test]
    fn lowering_rules_reject_a_policy_whose_only_store_is_pc_relative() {
        use tailor_core::capability::{Capability, Width};
        let mut isa = arm();
        let rules = lower::rules(&mut isa.b);
        let b = &mut isa.b;
        // Every store: single transfers, halfword stores, STM and SWP.
        let mut stores = b.cube(0x0c10_0000, 0x0400_0000);
        for (m, v) in [
            (0x0e10_00f0, 0x0000_00b0),
            (0x0e10_00f0, 0x0000_00d0),
            (0x0e10_00f0, 0x0000_00f0),
            (0x0e10_0000, 0x0800_0000),
            (0x0fb0_0ff0, 0x0100_0090),
        ] {
            let cube = b.cube(m, v);
            stores = b.or(stores, cube);
        }
        // Except STR rd, [pc, #+/-imm] without writeback.
        let pc_store = b.cube(0x0f7f_0000, 0x050f_0000);
        assert!(b.test(pc_store, 0xe58f_1008));
        let keep = b.not(pc_store);
        let removed = b.and(stores, keep);
        let keep = b.not(removed);
        let legal = b.and(isa.base, keep);
        assert!(b.test(legal, 0xe58f_1008) && !b.test(legal, 0xe581_0000));
        let missing = rules.solve(b, legal).unwrap_err();
        assert!(
            missing
                .missing
                .iter()
                .any(|m| m.capability == Capability::StoreComputed(Width::Word))
        );
    }
    /// Whole-image virtualization within the rule encodings alone lowers
    /// every supported instruction class.
    #[test]
    fn every_fallback_lowers_within_the_rule_encodings() {
        let mut isa = arm();
        let (_, floor) = rule_floor(&mut isa);
        let mut words = vec![
            0xe3a0_d401, // startup MOV sp, #0x01000000
            0xe12f_ff1e, // BX lr
            0xeb00_0010, // BL
            0x1a00_0004, // BNE
            0xe8bd_a000, // LDMIA sp!, {sp, pc}
            0xe92d_4ff0, // STMDB sp!, {r4-r11, lr}
            0xe109_1092, // SWP
            0xe149_1092, // SWPB
            0xe1d1_20b2, // LDRH
            0xe1c1_20b2, // STRH
            0xe1d1_20d1, // LDRSB
            0xe191_20f3, // LDRSH register
            0xe002_0391, // MUL
            0xe022_3491, // MLA
            0xe0c3_2194, // SMULL
            0xe0a3_2194, // UMLAL
        ];
        for cond in [0x0, 0x1, 0x8, 0xb, 0xd, 0xe] {
            for (d, n, m) in [(0, 1, 2), (13, 13, 14), (15, 15, 15), (12, 3, 12)] {
                let regs = cond << 28 | n << 16 | d << 12;
                for op in 0..16 {
                    for s in [0, 1 << 20] {
                        let w = regs | op << 21 | s;
                        words.push(w | m);
                        words.push(w | m | 0x2 << 5 | 7 << 7);
                        words.push(w | m | 0x3 << 5 | 1 << 8 | 0x10);
                        words.push(w | 1 << 25 | 0x4ff);
                    }
                }
                for l in [0, 1 << 20] {
                    for b in [0, 1 << 22] {
                        // Offset, pre-indexed and post-indexed addressing.
                        for mode in [0x0180_0000, 0x0120_0000, 0x0080_0000] {
                            words.push(regs | 0x0400_0000 | mode | l | b | 0x24);
                            words.push(regs | 0x0600_0000 | mode | l | b | m | 3 << 7);
                        }
                    }
                }
            }
        }
        let mut checked = 0;
        for w in words {
            if !isa.b.test(isa.base, w) {
                continue;
            }
            let lowered =
                lower::Emit::new(&isa.b, floor, program::TEXT + 4, program::EXTRA, true).lower(w);
            assert!(lowered.is_ok(), "{w:08x}: {:?}", lowered.err());
            checked += 1;
        }
        assert!(checked > 1000, "only {checked} words checked");
    }
    #[test]
    fn imported_policy_matches_arm_intersection() -> Result<()> {
        use tailor_core::{candidate_io, field_policy};
        let mut a = arm();
        let path = &fixture("tests/fixtures/arraysum.json");
        let target = crate::arm32::definitions::isa();
        let cand = candidate_io::read_candidate(path, &target).map_err(anyhow::Error::msg)?;
        let raw = field_policy::compile(&mut a.b, &field_policy::fields(&target, &cand)?);
        assert_eq!(a.b.count(raw), 934801140);
        let imported = a.restrict(&read(path)?)?;
        assert_eq!(imported, a.b.and(raw, a.base));
        let basis = lower::basis(&mut a.b);
        assert!(certified(&mut a, &read(path)?, basis).is_err());
        Ok(())
    }
    #[test]
    fn shared_and_scoped_fields() -> Result<()> {
        let mut isa = arm();
        let b = lower::basis(&mut isa.b);
        let l = certified(&mut isa, &read(&fixture("isa/shift-bit.json"))?, b)?;
        for n in 0..32 {
            for w in [0xe1a01002, 0xe7912003] {
                assert_eq!(isa.b.test(l, w | (n << 7)), n & 2 == 0)
            }
        }
        // The same bits represent another field for an immediate constant.
        assert!(isa.b.test(l, 0xe3a01102));
        let p = serde_json::from_str(
            r#"{"exclude":[{"all":[{"form":"half_imm"},{"field":"half_offset","range":[32,35]}]},{"all":[{"form":"mem_reg"},{"field":"rd","same":"rn"}]}]}"#,
        )?;
        let l = certified(&mut isa, &p, b)?;
        for (w, ok) in [
            (0xe1d142b3, false),
            (0xe1d142b4, true),
            (0xe7911003, false),
            (0xe7912003, true),
        ] {
            assert_eq!(isa.b.test(l, w), ok, "{w:x}")
        }
        Ok(())
    }
    #[test]
    fn register_only_alu_is_programmable() -> Result<()> {
        let mut isa = arm();
        let basis = lower::basis(&mut isa.b);
        let p =
            serde_json::from_str(r#"{"exclude":[{"form":"dp_imm"},{"field":"opcode","eq":1}]}"#)?;
        let legal = certified(&mut isa, &p, basis)?;
        assert!(!isa.b.test(legal, 0xe3a0_0001));
        assert!(!isa.b.test(legal, 0xe020_1002));
        Ok(())
    }
    #[test]
    fn incomplete_isas_rejected() -> Result<()> {
        let mut isa = arm();
        let basis = lower::basis(&mut isa.b);
        for text in [
            r#"{"exclude":[{"field":"l","eq":0}]}"#,
            r#"{"exclude":[{"form":"branch"}]}"#,
        ] {
            assert!(certified(&mut isa, &serde_json::from_str(text)?, basis).is_err())
        }
        assert!(
            isa.restrict(&serde_json::from_str(
                r#"{"exclude":[{"field":"typo","eq":0}]}"#
            )?)
            .is_err()
        );
        Ok(())
    }
    #[test]
    fn bad_candidates_are_dropped_individually() -> Result<()> {
        struct Costs(Id);
        impl search::Feedback for Costs {
            fn estimate(&self, b: &bdd::Bdd, legal: Id) -> (u64, usize) {
                // Without a sample of the basis, report an impossible rewrite.
                if b.intersects(legal, self.0) {
                    (1000, 100)
                } else {
                    rewrite::INFEASIBLE
                }
            }
        }
        let mut isa = arm();
        let basis = lower::basis(&mut isa.b);
        // LDR r0, [r12, r1] belongs to `mem_reg`, a whole-form gene.
        let load = isa.b.cube(u32::MAX, 0xe79c_0001);
        // An empty required set (basis 0) disables the gene filter, so the
        // search proposes incomplete policies. Keep form and field-value
        // genes (some of which remove basis words). Bit and scoped genes
        // would push the rule count past the 128-bit genome.
        isa.def.search.bits.clear();
        isa.def.search.scoped_forms.clear();
        let found = search::run(
            &mut isa,
            0,
            |b, l| b.count(l) as f64,
            &mut Costs(load),
            None,
            false,
            1,
            // Later generations combine value genes into incomplete policies.
            // Stagnation ends the seeded search well before this bound.
            Instant::now() + Duration::from_secs(2),
        )?;
        let front = &found.front;
        assert!(front.iter().any(|c| !feasible(c)));
        for cap in [None, Some(1200.), Some(f64::MAX)] {
            let list = shortlist(front, cap, None);
            assert!(!list.is_empty() && list.iter().all(|(_, c)| feasible(c)));
            // An infeasible form probe must not displace a real candidate.
            let bad = front.iter().position(|c| !feasible(c));
            assert_eq!(list.len(), shortlist(front, cap, bad).len());
            let (last, _) = *list.last().unwrap();
            assert_eq!(shortlist(front, cap, Some(last))[0].0, last);
        }
        let mut log = vec![];
        for (i, c) in front.iter().enumerate() {
            match admit(&mut isa, c, basis) {
                Ok(legal) => assert!(basis_available(&mut isa, legal, basis)),
                Err(e) => reject(&mut log, i, c, "completeness", &e.to_string()),
            }
        }
        assert!(!log.is_empty());
        assert!(log.iter().all(|r| r["policy"]["exclude"].is_array()));
        Ok(())
    }
    #[test]
    fn verification_reports_the_supplied_completeness_result() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tailor-basis-{}", std::process::id()));
        fs::create_dir_all(&dir)?;
        for basis in [true, false] {
            verification(&dir, true, true, true, basis)?;
            let saved: Value = serde_json::from_slice(&fs::read(dir.join("verification.json"))?)?;
            assert_eq!(saved["basis_certified"], basis);
            assert_eq!(saved["complete"], true);
        }
        fs::remove_dir_all(dir)?;
        Ok(())
    }
    #[test]
    fn gates_and_proof() -> Result<()> {
        let mut isa = arm();
        let core = Core::load(
            &fixture("examples/arm32_core_syn.v"),
            &fixture("examples/NangateOpenCellLibrary_typical.lib"),
            isa.def
                .hardware
                .as_ref()
                .context("missing legacy core binding")?,
            &mut isa.b,
        )?;
        assert_eq!(core.count, 3795);
        assert!((core.area - 6964.944).abs() < 0.001);
        for name in ["no-multiply", "shift-bit", "compact", "basis"] {
            let l = isa.restrict(&read(&fixture(&format!("isa/{name}.json")))?)?;
            let t = core.trim(&isa.b, l);
            if name == "no-multiply" {
                assert!(t.area < 3000.)
            }
            let code = core.emit(&t);
            let proof = core.prove_pairs(&isa.b, l, &code)?;
            // Include every port bit and state cell input on the sample core.
            assert!(proof.contains("312 output/state pins"));
            assert!(
                core.prove_pairs(&isa.b, l, &code.replace("1'b0", "1'b1"))
                    .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn symbolic_identities() -> Result<()> {
        let z = std::process::Command::new("z3")
            .arg(fixture("tests/rules.smt2"))
            .output()?;
        assert!(z.status.success());
        assert_eq!(z.stdout, b"unsat\n");
        Ok(())
    }
}

fn load_isa(path: &Path) -> Result<Isa> {
    let definition = serde_json::from_slice(&fs::read(path)?)?;
    Isa::with_implicit_fields(definition, "arm7tdmi-arm", &["cond"], lower::basis)
}

struct ArmFeedback<'a>(&'a rewrite::Profile, &'a mut Database);

impl search::Feedback for ArmFeedback<'_> {
    fn estimate(&self, b: &bdd::Bdd, legal: Id) -> (u64, usize) {
        rewrite::estimate(self.0, b, legal, &self.1.book)
    }

    fn improve(&mut self, b: &bdd::Bdd, legal: &[Id], until: Instant) -> bool {
        self.1.improve(&self.0.groups, b, legal, 4, until)
    }
}

pub struct Factory;

impl tailor_core::target::TargetFactory for Factory {
    fn id(&self) -> &'static str {
        "arm7tdmi-arm"
    }

    fn run(&self, request: tailor_core::target::Request) -> Result<()> {
        ensure!(
            request.config.is_none(),
            "ARM uses --isa for its encoding definition"
        );
        run(request.args)
    }
}
/// Independent expansion for regression checks on small, frozen policies.
#[cfg(test)]
mod policy_regression {
    use anyhow::Result;
    use tailor_core::{
        bdd::Bdd,
        field_policy::{compile, cube, fields},
    };
    #[test]
    fn arraysum_matches_expanded_candidate() -> Result<()> {
        let isa = crate::arm32::definitions::isa();
        let cand = tailor_core::candidate_io::read_candidate(
            std::path::Path::new(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../tests/fixtures/arraysum.json"
            )),
            &isa,
        )
        .map_err(anyhow::Error::msg)?;
        let mut b = Bdd::new();
        let direct = compile(&mut b, &fields(&isa, &cand)?);
        let mut reference = 0;
        for inst in &isa.instructions {
            for form in &inst.forms {
                if !cand.active_forms[&inst.name].contains(&form.name) {
                    continue;
                }
                for p in form.fields_to_encodings(&cand.valid_field_uses) {
                    let (m, v) = cube(&p, 0)?;
                    let c = b.cube(m, v);
                    reference = b.or(reference, c);
                }
            }
        }
        assert_ne!(reference, 0);
        assert_eq!(b.xor(reference, direct), 0);
        Ok(())
    }
}
