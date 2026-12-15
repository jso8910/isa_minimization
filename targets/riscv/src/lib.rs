//! RISC-V target adapter. ISA extensions, ELF layout, and board conventions
//! live here. The shared engine owns policy, synthesis, equivalence, and GA.
mod board;
pub mod core_profile;
pub mod definitions;
mod isa;
mod liveness;
mod machine;
mod program;
mod rewrite;
mod stoke_rv;

use anyhow::{Context, Result, ensure};
use clap::{Args, Parser, Subcommand};
use isa::Config;
use program::Program;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use tailor_core::{
    bdd::{Bdd, Id},
    isa::{Isa, Policy},
    pipeline::{self, Binding, Design, Edit, Mapping, Model, ProofMethod},
    search::{self, Feedback},
    target::{self, ExecutionBackend, Identity, Request, TargetFactory},
    write,
};

/// Executes images on the configured core profile.
struct RiscvExecution {
    core: core_profile::Core,
}

impl RiscvExecution {
    fn new(config: &Config) -> Result<Self> {
        Ok(Self {
            core: core_profile::Core::new(config.core.as_ref())?,
        })
    }
}

impl ExecutionBackend for RiscvExecution {
    type Image = Program;
    type Execution = machine::Run;

    fn validate(&self, image: &Program, bdd: &Bdd, legal: Id) -> Result<()> {
        image.validate(bdd, legal)
    }

    fn execute(&self, image: &Program, limit: u64, end: Instant) -> Result<machine::Run> {
        machine::run(image, &self.core, limit, end)
    }

    fn same(&self, expected: &machine::Run, result: &machine::Run) -> bool {
        expected.same(result)
    }
}

pub struct Factory;

impl TargetFactory for Factory {
    fn id(&self) -> &'static str {
        "riscv"
    }

    fn run(&self, request: Request) -> Result<()> {
        let args = Cli::try_parse_from(request.args).unwrap_or_else(|e| e.exit());
        let mut config: Config = match request.config {
            Some(path) => read(&path)?,
            None => request
                .saved
                .as_ref()
                .map(|i| serde_json::from_value(i.config.clone()))
                .transpose()?
                .unwrap_or_default(),
        };
        config.validate()?;
        if let Some(saved) = request.saved {
            ensure!(
                serde_json::to_value(&config)? == saved.config,
                "target configuration differs from saved run"
            );
        }
        let end = Instant::now() + Duration::from_secs(args.budget);
        let mut isa = isa::build(&config)?;
        match args.command {
            Action::Inspect {
                core,
                pipeline_binding,
                policy,
            } => {
                let legal = match policy {
                    Some(path) => isa.restrict(&read(&path)?)?,
                    None => isa.base,
                };
                let excluded = isa.b.not(legal);
                let mut report = json!({"legal_words":isa.b.count(legal),
                    "basis_preserved":!isa.b.intersects(excluded,isa.basis)});
                if let Some(core) = core {
                    report["hardware"] = pipeline::inspect(&pipeline_binding, &core)?;
                }
                println!("{}", serde_json::to_string_pretty(&report)?);
            }
            Action::Rewrite {
                application,
                policy,
                out,
            } => {
                let policy = read(&policy)?;
                let legal = isa.restrict(&policy)?;
                let job = Job {
                    end,
                    limit: args.limit,
                    resource_proof_seconds: args.resource_proof_seconds,
                    software_only: args.no_rtl,
                    stoke_adapter: args.stoke_adapter,
                    config: &config,
                };
                job.setup(&isa, &out, &policy)?;
                let original = program::compile(&config, &application, &out, end)?;
                let before = RiscvExecution::new(&config)?
                    .execute_legal(&original, &isa.b, isa.base, args.limit, end)?;
                check_benchmark(&application, &before)?;
                let after = job.rewrite(&isa, legal, &original, &before, &out, None)?;
                write(
                    &out.join("metrics.json"),
                    &json!({"software":software(&original, &before, &after)}),
                )?;
            }
            Action::Specialize {
                hardware,
                application,
                policy,
                out,
            } => {
                let policy = read(&policy)?;
                let legal = isa.restrict(&policy)?;
                let job = Job {
                    end,
                    limit: args.limit,
                    resource_proof_seconds: args.resource_proof_seconds,
                    software_only: args.no_rtl,
                    stoke_adapter: args.stoke_adapter,
                    config: &config,
                };
                job.specialize(
                    &mut isa,
                    legal,
                    &policy,
                    &hardware,
                    application.as_deref(),
                    &out,
                )?;
            }
            Action::Optimize {
                hardware,
                application,
                max_slowdown,
                seed,
                legacy_search,
                out,
            } => {
                let job = Job {
                    end,
                    limit: args.limit,
                    resource_proof_seconds: args.resource_proof_seconds,
                    software_only: args.no_rtl,
                    stoke_adapter: args.stoke_adapter,
                    config: &config,
                };
                job.optimize(
                    &mut isa,
                    &hardware,
                    &application,
                    max_slowdown,
                    seed,
                    legacy_search,
                    &out,
                )?;
            }
            Action::Verify {
                out,
                core,
                lib,
                pipeline_binding,
            } => {
                ensure!(
                    core.is_some() == lib.is_some(),
                    "supply --core and --lib together"
                );
                let hardware = core.zip(lib).map(|(core, lib)| Hardware {
                    core,
                    lib,
                    pipeline_binding,
                    pipeline_mapping: Mapping::default(),
                });
                let job = Job {
                    end,
                    limit: args.limit,
                    resource_proof_seconds: args.resource_proof_seconds,
                    software_only: args.no_rtl,
                    stoke_adapter: args.stoke_adapter,
                    config: &config,
                };
                job.verify(&mut isa, hardware.as_ref(), &out)?;
            }
        }
        Ok(())
    }
}

#[derive(Parser)]
#[command(
    name = "tailor --target riscv",
    about = "Specialize a fixed-width RV32 core"
)]
struct Cli {
    #[arg(long, global = true, default_value_t = 600, value_parser=clap::value_parser!(u64).range(1..=3600))]
    budget: u64,
    #[arg(long, global = true, default_value_t = 150_000_000)]
    limit: u64,
    /// Override the shared budget for resource-removal proofs, in seconds.
    /// Remapping and replay still need time within --budget.
    #[arg(long, global = true, value_parser=clap::value_parser!(u64).range(1..=3450))]
    resource_proof_seconds: Option<u64>,
    /// Skip gate simulation. Hardware specialization and proof still run.
    #[arg(long, global = true)]
    no_rtl: bool,
    /// STOKE problem adapter. `generic` derives it from the shared ISA spec;
    /// see docs/stoke-isa.md for the measured comparison.
    #[arg(long, global = true, value_enum, default_value = "native")]
    stoke_adapter: tailor_core::stoke_isa::Adapter,
    #[command(subcommand)]
    command: Action,
}

#[derive(Args)]
struct Hardware {
    #[arg(long)]
    core: PathBuf,
    #[arg(long, default_value=concat!(env!("CARGO_MANIFEST_DIR"),"/ibex/binding.json"))]
    pipeline_binding: PathBuf,
    #[arg(long)]
    lib: PathBuf,
    #[arg(long, value_enum, default_value = "standard")]
    pipeline_mapping: Mapping,
}

#[derive(Subcommand)]
enum Action {
    Inspect {
        #[arg(long)]
        core: Option<PathBuf>,
        #[arg(long, default_value=concat!(env!("CARGO_MANIFEST_DIR"),"/ibex/binding.json"))]
        pipeline_binding: PathBuf,
        #[arg(long)]
        policy: Option<PathBuf>,
    },
    Rewrite {
        application: PathBuf,
        #[arg(long)]
        policy: PathBuf,
        #[arg(short, long)]
        out: PathBuf,
    },
    Specialize {
        #[command(flatten)]
        hardware: Hardware,
        #[arg(long)]
        application: Option<PathBuf>,
        #[arg(long)]
        policy: PathBuf,
        #[arg(short, long)]
        out: PathBuf,
    },
    Optimize {
        application: PathBuf,
        #[command(flatten)]
        hardware: Hardware,
        #[arg(long, default_value_t = 1.15)]
        max_slowdown: f64,
        #[arg(long, default_value_t = 1)]
        seed: u64,
        /// Use the old fixed-preset search that keeps the whole fixed
        /// software basis legal, for comparison with the default search.
        #[arg(long)]
        legacy_search: bool,
        #[arg(short, long)]
        out: PathBuf,
    },
    Verify {
        out: PathBuf,
        #[arg(long)]
        core: Option<PathBuf>,
        #[arg(long)]
        lib: Option<PathBuf>,
        #[arg(long, default_value=concat!(env!("CARGO_MANIFEST_DIR"),"/ibex/binding.json"))]
        pipeline_binding: PathBuf,
    },
}

fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_slice(&fs::read(path)?).with_context(|| format!("read {}", path.display()))
}

fn check_benchmark(input: &Path, run: &machine::Run) -> Result<()> {
    ensure!(
        !input.is_dir() || run.status == 0,
        "Embench self-check failed ({})",
        run.status
    );
    Ok(())
}

fn software(original: &Program, before: &machine::Run, after: &machine::Run) -> Value {
    json!({
        "original_words": original.code.len(),
        "restricted_words": after.static_words,
        "original_instructions": before.instructions,
        "restricted_instructions": after.instructions,
        "exit_status": before.status,
    })
}

/// Records which rewriter version and options produced a saved rewrite.
const PROVENANCE: &str = "rewrite-provenance.json";

struct Job<'a> {
    config: &'a Config,
    limit: u64,
    end: Instant,
    software_only: bool,
    resource_proof_seconds: Option<u64>,
    stoke_adapter: tailor_core::stoke_isa::Adapter,
}

impl Job<'_> {
    fn discovery_deadline(&self) -> Instant {
        let now = Instant::now();
        let left = self.end.saturating_duration_since(now);
        let allowance = self.resource_proof_seconds.map_or_else(
            || (left / 3).min(Duration::from_secs(100)),
            |secs| Duration::from_secs(secs).min(left.saturating_sub(Duration::from_secs(120))),
        );
        now + allowance
    }

    fn setup(&self, isa: &Isa, out: &Path, policy: &Policy) -> Result<()> {
        fs::create_dir_all(out)?;
        write(
            &out.join(target::MANIFEST),
            &Identity {
                id: "riscv".into(),
                config: serde_json::to_value(self.config)?,
            },
        )?;
        write(&out.join("isa-definition.json"), &isa.def)?;
        write(&out.join("restricted-isa.json"), policy)
    }

    fn model(&self, isa: &mut Isa, hardware: &Hardware, out: &Path) -> Result<Model> {
        let binding = Binding::load(&hardware.pipeline_binding)?;
        write(&out.join(pipeline::MANIFEST), &binding)?;
        write(
            &out.join(pipeline::MAPPING_FILE),
            &hardware.pipeline_mapping,
        )?;
        Model::new(
            binding,
            &hardware.core,
            out,
            &mut isa.b,
            isa.base,
            &hardware.lib,
            self.end,
            hardware.pipeline_mapping,
        )
    }

    fn rewrite(
        &self,
        isa: &Isa,
        legal: Id,
        original: &Program,
        before: &machine::Run,
        out: &Path,
        replay: Option<&rewrite::Replacements>,
    ) -> Result<machine::Run> {
        let result = out.join("application_rewritten.elf");
        let witnesses = rewrite::emit(
            original,
            &isa.b,
            legal,
            &result,
            replay,
            self.stoke_adapter,
            self.end,
        )?;
        write(&out.join("rewrite-witnesses.json"), &witnesses)?;
        write(
            &out.join(PROVENANCE),
            &json!({
                "rewriter_version": rewrite::REWRITER_VERSION,
                "tailor_version": env!("CARGO_PKG_VERSION"),
                "stoke_adapter": format!("{:?}", self.stoke_adapter),
            }),
        )?;
        let rewritten = Program::load(&result)?;
        let after = RiscvExecution::new(self.config)?.execute(&rewritten, self.limit, self.end)?;
        ensure!(
            RiscvExecution::new(self.config)?.same(before, &after),
            "RV rewrite changed stdout, exit status, or final data memory"
        );
        Ok(after)
    }

    fn finish(
        &self,
        isa: &Isa,
        legal: Id,
        hardware: &Hardware,
        model: &Model,
        out: &Path,
    ) -> Result<(Value, pipeline::Certified)> {
        let certified = model.emit_certified(out, &isa.b, legal, &hardware.lib, self.end)?;
        fs::write(
            out.join("instruction_legal.v"),
            pipeline::legality(&isa.b, legal),
        )?;
        let metrics = json!({"baseline_mapped_area":model.baseline,"mapped_area":certified.area,
            "estimated_area":model.estimate(&isa.b,legal),"pipeline_edits":certified.edits.len(),
            "trace_edits":certified.traced,"precision_edits":certified.precision,
            "proof":certified.method});
        Ok((metrics, certified))
    }

    fn specialize(
        &self,
        isa: &mut Isa,
        legal: Id,
        policy: &Policy,
        hw: &Hardware,
        application: Option<&Path>,
        out: &Path,
    ) -> Result<()> {
        self.setup(isa, out, policy)?;
        let software = if let Some(input) = application {
            let original = program::compile(self.config, input, out, self.end)?;
            let before = RiscvExecution::new(self.config)?
                .execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
            check_benchmark(input, &before)?;
            let after = self.rewrite(isa, legal, &original, &before, out, None)?;
            Some((software(&original, &before, &after), before))
        } else {
            None
        };

        // A failed hardware proposal must not consume time reserved for
        // building and replaying the two mapped simulation models.
        let remaining = self.end.saturating_duration_since(Instant::now());
        let reserve = if software.is_some() && !self.software_only {
            (remaining / 2).min(Duration::from_secs(180))
        } else {
            Duration::ZERO
        };
        let hardware = Job {
            end: self.end - reserve,
            ..*self
        };
        let mut model = hardware.model(isa, hw, out)?;
        if legal != isa.base || !self.config.has_m() {
            model.propose(&mut isa.b, legal, &hw.lib, hardware.discovery_deadline())?;
        }
        let (mut metrics, _) = hardware.finish(isa, legal, hw, &model, out)?;
        if let Some((software, before)) = software {
            metrics["software"] = software;
            if !self.software_only {
                metrics["gate_cycles"] =
                    self.gates(isa, legal, hw, out, "core_resynthesized.v", &before)?;
            }
        }
        write(&out.join("metrics.json"), &metrics)?;
        println!("{}", serde_json::to_string_pretty(&metrics)?);
        Ok(())
    }

    fn gates(
        &self,
        isa: &Isa,
        legal: Id,
        hw: &Hardware,
        out: &Path,
        variant: &str,
        expected: &machine::Run,
    ) -> Result<Value> {
        let measure = |job: &str, verilog: &str, elf: &str, legal| {
            board::measure(
                &out.join(job),
                &out.join(verilog),
                &hw.lib,
                &out.join(elf),
                expected,
                &isa.b,
                legal,
                self.limit,
                self.end,
            )
        };
        let before = measure(
            "gate-original",
            "baseline.v",
            "application_original.elf",
            isa.base,
        )?;
        let after = measure(
            "gate-restricted",
            variant,
            "application_rewritten.elf",
            legal,
        )?;
        Ok(json!({"original":before,"restricted":after}))
    }

    fn verify(&self, isa: &mut Isa, hw: Option<&Hardware>, out: &Path) -> Result<()> {
        let legal = isa.restrict(&read(&out.join("restricted-isa.json"))?)?;
        ensure!(
            read::<Value>(&out.join("isa-definition.json"))? == serde_json::to_value(&isa.def)?,
            "saved ISA differs from the RV target definition"
        );
        let has_hw = out.join(pipeline::MANIFEST).exists();
        let saved: Value = read(&out.join("metrics.json"))?;
        let original = out.join("application_original.elf");
        let mut reference = None;
        if original.exists() {
            let original = Program::load(&original)?;
            let rewritten = Program::load(&out.join("application_rewritten.elf"))?;
            rewritten.validate(&isa.b, legal)?;
            let replay = out.join("replay");
            fs::create_dir_all(&replay)?;
            let before = RiscvExecution::new(self.config)?
                .execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
            // Replay with the options recorded at rewrite time, so a different
            // `--stoke-adapter` on the verify command line cannot cause a
            // spurious mismatch.
            let provenance: Option<Value> = out
                .join(PROVENANCE)
                .exists()
                .then(|| read(&out.join(PROVENANCE)))
                .transpose()?;
            let saved_version = provenance
                .as_ref()
                .and_then(|p| p["rewriter_version"].as_u64());
            let job = match provenance
                .as_ref()
                .and_then(|p| p["stoke_adapter"].as_str())
            {
                Some(name) => Job {
                    stoke_adapter: clap::ValueEnum::from_str(name, true)
                        .map_err(|e| anyhow::anyhow!("{PROVENANCE}: {e}"))?,
                    ..*self
                },
                None => Job { ..*self },
            };
            let after = job.rewrite(
                isa,
                legal,
                &original,
                &before,
                &replay,
                Some(&read(&out.join("rewrite-witnesses.json"))?),
            )?;
            if fs::read(replay.join("application_rewritten.elf"))?
                != fs::read(out.join("application_rewritten.elf"))?
            {
                // The run is not verified. Still check the saved ELF's
                // behavior directly so the report says whether the program
                // itself is sound, separately from the stale/mismatched replay.
                let saved_run =
                    RiscvExecution::new(self.config)?.execute(&rewritten, self.limit, self.end)?;
                let behaves = RiscvExecution::new(self.config)?.same(&before, &saved_run);
                let stale = saved_version != Some(u64::from(rewrite::REWRITER_VERSION));
                let result = json!({
                    "software": false,
                    "hardware_equivalence": false,
                    "gate_replay": false,
                    "rewrite_replay": if stale { "stale" } else { "mismatch" },
                    "saved_rewriter_version": saved_version,
                    "current_rewriter_version": rewrite::REWRITER_VERSION,
                    "saved_rewrite_legal": true,
                    "saved_rewrite_same_behavior": behaves,
                });
                write(&out.join("verification.json"), &result)?;
                println!("{result}");
                let found = saved_version.map_or(
                    "no rewriter version (saved before provenance was recorded)".into(),
                    |v| format!("rewriter version {v}"),
                );
                let check = format!(
                    "Independently, the saved rewritten ELF is legal and {} the original's stdout, exit status and final data memory (not a replay; hardware not checked).",
                    if behaves { "matches" } else { "does NOT match" }
                );
                if stale {
                    anyhow::bail!(
                        "RV rewrite replay is stale: {} records {found}, but this tool is rewriter version {}. Re-run optimize or rewrite to produce a verifiable run. {check}",
                        out.display(),
                        rewrite::REWRITER_VERSION
                    );
                }
                anyhow::bail!(
                    "RV rewrite differs on replay with the same rewriter version {}; this is a determinism bug. {check}",
                    rewrite::REWRITER_VERSION
                );
            }
            ensure!(
                saved["software"] == software(&original, &before, &after),
                "RV software metrics differ on replay"
            );
            reference = Some(before);
        }
        let mut gates = false;
        if has_hw {
            let hw = hw.context("hardware replay needs --core and --lib")?;
            let binding = Binding::load(&out.join(pipeline::MANIFEST))?;
            ensure!(
                binding == Binding::load(&hw.pipeline_binding)?,
                "binding differs from saved run"
            );
            let design = Design::load(&hw.core, &binding)?;
            let edits: Vec<Edit> = read(&out.join("pipeline-edits.json"))?;
            let specialized = design.abstracted(&edits)?;
            ensure!(
                read::<Value>(&out.join("core_specialized.json"))? == specialized,
                "specialized JSON differs from the certified edits"
            );
            ensure!(
                fs::read_to_string(out.join("instruction_legal.v"))?
                    == pipeline::legality(&isa.b, legal),
                "saved instruction monitor differs from the policy"
            );
            let method: ProofMethod = read(&out.join("pipeline-proof.json"))?;
            let mapping = Mapping::load(out)?;
            let replay = out.join("replay");
            method.certify(
                &design,
                &binding,
                &edits,
                &isa.b,
                legal,
                &replay.join("proof"),
                self.end,
            )?;
            write(&replay.join("core_specialized.json"), &specialized)?;
            pipeline::source(
                &replay,
                &edits,
                &replay.join("core_specialized.v"),
                self.end,
            )?;
            ensure!(
                fs::read(out.join("core_specialized.v"))?
                    == fs::read(replay.join("core_specialized.v"))?,
                "saved specialized Verilog differs from the certified source"
            );
            let area = pipeline::map(
                &design, &edits, &replay, "remapped", &hw.lib, self.end, mapping,
            )?;
            let baseline = pipeline::map(
                &design,
                &[],
                &replay,
                "baseline",
                &hw.lib,
                self.end,
                mapping,
            )?;
            ensure!(
                saved["mapped_area"] == area && saved["baseline_mapped_area"] == baseline,
                "RV mapped area differs on replay"
            );
            pipeline::check_partition(
                &replay.join("baseline-mapped.json"),
                &replay.join("remapped-mapped.json"),
                &binding.module,
                design.protected_count() != 0,
            )?;
            ensure!(
                fs::read(out.join("core_resynthesized.v"))? == fs::read(replay.join("remapped.v"))?,
                "saved mapped Verilog differs from the remap"
            );
            if let Some(before) = reference.as_ref().filter(|_| !self.software_only) {
                for file in ["application_original.elf", "application_rewritten.elf"] {
                    fs::copy(out.join(file), replay.join(file))?;
                }
                let measured = self.gates(isa, legal, hw, &replay, "remapped.v", before)?;
                if let Some(cap) = saved.get("max_slowdown").and_then(Value::as_f64) {
                    let before = measured["original"]
                        .as_f64()
                        .context("missing original gate cycles")?;
                    let after = measured["restricted"]
                        .as_f64()
                        .context("missing restricted gate cycles")?;
                    ensure!(
                        after <= before * cap,
                        "measured RV slowdown exceeds the cap"
                    );
                }
                if let Some(prior) = saved.get("gate_cycles") {
                    ensure!(prior == &measured, "RV gate cycles differ on replay");
                }
                gates = true;
            }
        }
        let result = json!({"software":reference.is_some(),"hardware_equivalence":has_hw,"gate_replay":gates});
        write(&out.join("verification.json"), &result)?;
        println!("{result}");
        Ok(())
    }

    fn optimize(
        &self,
        isa: &mut Isa,
        hw: &Hardware,
        input: &Path,
        cap: f64,
        seed: u64,
        legacy_search: bool,
        out: &Path,
    ) -> Result<()> {
        ensure!(
            cap.is_finite() && cap >= 1.,
            "max slowdown must be finite and at least 1"
        );
        self.setup(isa, out, &Policy::default())?;
        let original = program::compile(self.config, input, out, self.end)?;
        let before = RiscvExecution::new(self.config)?
            .execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
        check_benchmark(input, &before)?;
        let mut model = self.model(isa, hw, out)?;
        let anchor = isa.restrict(&isa.def.search.anchor.clone())?;
        if anchor != isa.base || !self.config.has_m() {
            model.propose(&mut isa.b, anchor, &hw.lib, self.discovery_deadline())?;
        }
        let mut feedback = Profile::new(&original.code, &before)?;
        // The search compares absolute estimated instruction counts.
        let instruction_cap = cap * before.instructions as f64;
        let selected = if legacy_search {
            let until = self.end.min(Instant::now() + Duration::from_secs(5));
            search::run(
                isa,
                isa.basis,
                |b, l| model.estimate(b, l),
                &mut feedback,
                Some(instruction_cap),
                true,
                seed,
                until,
            )?
        } else {
            // The open-ended search costs more per candidate than the
            // fixed presets, and its result bounds everything after it.
            let until = self.end.min(Instant::now() + Duration::from_secs(20));
            let rules = isa::lowering_rules(&mut isa.b);
            let mut viable = |b: &mut Bdd, legal: Id| Ok(rules.solve(b, legal).is_ok());
            let program_words: Vec<u32> = original.code.values().copied().collect();
            let required = required_words(&original);
            let mut options = search::Options::new(&mut viable, until);
            options.program_words = &program_words;
            options.required_words = &required;
            // Stubs may use any guest register natively, and the rules
            // cover every register, so register patterns are not searched.
            options.fixed_fields = &["rd", "rs1", "rs2"];
            options.cap = Some(instruction_cap);
            options.pipeline = true;
            options.seed = seed;
            search::explore(isa, options, |b, l| model.estimate(b, l), &mut feedback)?
        };
        write(
            &out.join("search.json"),
            &json!({"search":if legacy_search {"run"} else {"explore"},
            "evaluated":selected.evaluated,"generations":selected.generations,
            "rejected":selected.rejected,"infeasible":selected.infeasible,
            "stop":format!("{:?}",selected.stop),
            "front":selected.front,"form_probe":selected.form_probe}),
        )?;
        let mut candidates = selected.front;
        candidates.retain(|c| c.legal != isa.base);
        let probe = selected
            .form_probe
            .filter(|probe| probe.legal != isa.base)
            .map(|probe| {
                candidates
                    .iter()
                    .position(|c| c.legal == probe.legal)
                    .unwrap_or_else(|| {
                        candidates.push(probe);
                        candidates.len() - 1
                    })
            });
        let costs: Vec<_> = candidates
            .iter()
            .map(|c| (c.estimated_area, c.estimated_cycles))
            .collect();
        let order = trial_order(&costs, probe, instruction_cap);
        let default_dir = out.join("legal-baseline");
        let (mut default_metrics, _) = self.finish(isa, isa.base, hw, &model, &default_dir)?;
        let default_area = default_metrics["mapped_area"]
            .as_f64()
            .context("missing legal baseline area")?;
        let mut best = None;
        let reserved =
            (self.end.saturating_duration_since(Instant::now()) / 3).min(Duration::from_secs(90));
        let until = self.end - reserved;
        let baseline = if self.software_only {
            None
        } else {
            Some(board::measure(
                &out.join("gate-original"),
                &out.join("baseline.v"),
                &hw.lib,
                &out.join("application_original.elf"),
                &before,
                &isa.b,
                isa.base,
                self.limit,
                self.end,
            )?)
        };
        // Without gate replay, the instruction count itself is measured.
        let reference = baseline.unwrap_or(before.instructions);
        // Each executed word needs its own fetch, and the board's bus grants
        // at most one 32-bit fetch per cycle, so the instruction count bounds
        // gate cycles from below. Stop any rewrite whose count exceeds the cap.
        let bound = (reference as f64 * cap).floor() as u64;
        let mut proofs = 0;
        for (i, c) in order.into_iter().map(|i| &candidates[i]).enumerate() {
            if proofs == FINALISTS || Instant::now() >= until {
                break;
            }
            let trial = out.join(format!("candidate-{i}"));
            fs::create_dir_all(&trial)?;
            let job = Job {
                end: until,
                ..*self
            };
            let result = (|| {
                let after = Job {
                    limit: self.limit.min(bound),
                    ..job
                }
                .rewrite(isa, c.legal, &original, &before, &trial, None)
                .with_context(|| {
                    format!("software check with at most {bound} instructions under the cap")
                })?;
                // Software rejections above are cheap and keep the slot free.
                proofs += 1;
                let (mut metrics, certified) = job.finish(isa, c.legal, hw, &model, &trial)?;
                // The hardware proof holds whatever the software and gate
                // checks below decide, so later stricter trials may reuse it.
                let reused = model.register(&mut isa.b, &certified)?;
                metrics["certificate_added"] = json!(reused);
                let area = certified.area;
                ensure!(
                    area < default_area,
                    "candidate did not improve the mapped area of the legal baseline"
                );
                let new = if let Some(old) = baseline {
                    let new = board::measure(
                        &trial.join("gate-restricted"),
                        &trial.join("core_resynthesized.v"),
                        &hw.lib,
                        &trial.join("application_rewritten.elf"),
                        &before,
                        &isa.b,
                        c.legal,
                        self.limit,
                        until,
                    )?;
                    metrics["gate_cycles"] = json!({"original":old,"restricted":new});
                    new
                } else {
                    after.instructions
                };
                ensure!(
                    new as f64 <= reference as f64 * cap,
                    "measured candidate slowdown exceeds cap"
                );
                metrics["software"] = software(&original, &before, &after);
                Ok::<_, anyhow::Error>(((area, new), metrics))
            })();
            match result {
                Ok((score, metrics)) if best.as_ref().is_none_or(|(old, _, _, _)| score < *old) => {
                    best = Some((score, trial, c.policy.clone(), metrics))
                }
                Ok(_) => {}
                Err(e) => {
                    fs::write(trial.join("rejected.txt"), format!("{e:#}\n"))?;
                    eprintln!("Rejected RV candidate {i}: {e:#}");
                }
            }
        }
        let (trial, policy, mut metrics) = if let Some((_, trial, policy, metrics)) = best {
            (trial, policy, metrics)
        } else {
            let after = self.rewrite(isa, isa.base, &original, &before, &default_dir, None)?;
            default_metrics["software"] = software(&original, &before, &after);
            if let Some(cycles) = baseline {
                let actual = board::measure(
                    &default_dir.join("gate-restricted"),
                    &default_dir.join("core_resynthesized.v"),
                    &hw.lib,
                    &default_dir.join("application_rewritten.elf"),
                    &before,
                    &isa.b,
                    isa.base,
                    self.limit,
                    self.end,
                )?;
                ensure!(actual == cycles, "baseline contract changed cycle count");
                default_metrics["gate_cycles"] = json!({"original":cycles,"restricted":actual});
            }
            (default_dir, Policy::default(), default_metrics)
        };
        for file in fs::read_dir(&trial)? {
            let file = file?;
            if file.file_type()?.is_file() {
                fs::copy(file.path(), out.join(file.file_name()))?;
            }
        }
        metrics["legal_baseline_mapped_area"] = json!(default_area);
        metrics["max_slowdown"] = json!(cap);
        write(&out.join("restricted-isa.json"), &policy)?;
        write(&out.join("metrics.json"), &metrics)?;
        println!("{}", serde_json::to_string_pretty(&metrics)?);
        Ok(())
    }
}

/// Words every candidate must keep legal: the NOP that replaces dead
/// arithmetic, and every program word that `rewrite::emit` has no stub for.
/// In-place and STOKE replacements are not counted on, since they may fail.
fn required_words(program: &Program) -> Vec<u32> {
    let mut words: Vec<u32> = program
        .code
        .iter()
        .filter(|&(&pc, &word)| {
            pc >= program::EXTRA
                || !isa::decode(word).is_some_and(|op| rewrite::has_fallback(word, op))
        })
        .map(|(_, &word)| word)
        .chain([program::NOP])
        .collect();
    words.sort_unstable();
    words.dedup();
    words
}

/// Proof and mapping trials per optimization run.
const FINALISTS: usize = 3;

/// Order `(estimated area, estimated instructions)` designs for measured trials.
/// Infeasible designs are dropped. Designs over the absolute cap come last,
/// since estimates can be wrong. The probe is an under-cap whole-form policy
/// and goes first because field-heavy policies have less certain estimates.
fn trial_order(costs: &[(f64, u64)], probe: Option<usize>, cap: f64) -> Vec<usize> {
    let over = |i: usize| costs[i].1 as f64 > cap;
    let mut order: Vec<_> = (0..costs.len())
        .filter(|&i| costs[i].1 != u64::MAX)
        .collect();
    order.sort_by(|&a, &b| {
        (Some(a) != probe)
            .cmp(&(Some(b) != probe))
            .then(over(a).cmp(&over(b)))
            .then(costs[a].0.total_cmp(&costs[b].0))
            .then(costs[a].1.cmp(&costs[b].1))
    });
    order
}

/// Uses of one instruction word across the program.
#[derive(Default)]
struct Uses {
    sites: usize,
    visits: u64,
}

/// Lowering cost depends only on the word and on the registers dead after
/// the site, which `rewrite::emit` uses to drop spills. Each distinct pair
/// is priced once.
struct Profile {
    instructions: u64,
    words: usize,
    uses: BTreeMap<(u32, u32), Uses>,
}

impl Profile {
    fn new(code: &BTreeMap<u32, u32>, run: &machine::Run) -> Result<Self> {
        let dead = liveness::dead_after(code)?;
        let mut uses = BTreeMap::<_, Uses>::new();
        for (pc, &word) in code {
            let entry = uses.entry((word, dead[pc])).or_default();
            entry.sites += 1;
            entry.visits += run.visits.get(pc).copied().unwrap_or(0);
        }
        Ok(Self {
            instructions: run.instructions,
            words: code.len(),
            uses,
        })
    }
}

impl Feedback for Profile {
    fn estimate(&self, b: &Bdd, legal: Id) -> (u64, usize) {
        let mut instructions = self.instructions;
        let mut words = self.words;
        for (&(word, dead), uses) in &self.uses {
            if b.test(legal, word) {
                continue;
            }
            if isa::decode(word).is_some_and(|op| rewrite::in_place(word, op, b, legal).is_some()) {
                continue;
            }
            let Some(op) = isa::decode(word).filter(|op| rewrite::has_fallback(word, *op)) else {
                return (u64::MAX, usize::MAX);
            };
            // The stub's own recipe decides its cost, so a cheaper recipe
            // (for example MULH from MUL partial products) is priced as such.
            let Some(cost) = rewrite::expansion(word, op, dead, b, legal) else {
                return (u64::MAX, usize::MAX);
            };
            instructions =
                instructions.saturating_add(uses.visits.saturating_mul(cost.instructions));
            words += cost.words * uses.sites;
        }
        (instructions, words)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statemate_trials_start_under_the_cap() {
        let front = [
            (27385.416, 3380505),
            (27384.666, 3460461),
            (27383.916, 14056963),
        ];
        let cap = 1.2 * 3380505.;
        assert_eq!(trial_order(&front, None, cap), [1, 0, 2]);
        assert_eq!(trial_order(&front, Some(0), cap), [0, 1, 2]);
    }

    #[test]
    fn infeasible_designs_are_dropped_and_ties_prefer_fewer_instructions() {
        let front = [(1., u64::MAX), (3., 90), (3., 80), (2., 121), (4., 120)];
        assert_eq!(trial_order(&front, None, 120.), [2, 1, 4, 3]);
        assert_eq!(trial_order(&front[..1], Some(0), 120.), [0usize; 0]);
    }

    /// Rules that replace a basis recipe. The floor leaves them out.
    const ALTERNATIVES: [&str; 4] = ["bne-jump", "sub-not", "lui-constant", "slli-constant"];

    /// Union of the encodings of the rules `keep` accepts.
    fn rule_set(
        isa: &mut Isa,
        rules: &tailor_core::capability::RuleSet,
        keep: impl Fn(&str) -> bool,
    ) -> Id {
        let sets: Vec<Id> = rules
            .rules()
            .iter()
            .filter(|r| keep(&r.name))
            .flat_map(|r| r.encodings.iter().map(|e| e.set))
            .collect();
        sets.into_iter().fold(0, |acc, set| isa.b.or(acc, set))
    }

    /// Smallest legal set the basis rules accept: the union of their
    /// encodings, without the alternative recipes.
    fn rule_floor(isa: &mut Isa) -> (tailor_core::capability::RuleSet, Id) {
        let rules = isa::lowering_rules(&mut isa.b);
        let floor = rule_set(isa, &rules, |name| !ALTERNATIVES.contains(&name));
        (rules, floor)
    }

    #[test]
    fn lowering_rules_reject_a_policy_without_a_computed_store() -> Result<()> {
        let mut isa = isa::build(&Config::default())?;
        let (rules, floor) = rule_floor(&mut isa);
        assert!(rules.solve(&isa.b, isa.base).is_ok());
        assert!(rules.solve(&isa.b, isa.basis).is_ok());
        assert!(rules.solve(&isa.b, floor).is_ok());
        // Spills store through x2 only, so dropping that store is fatal even
        // when every other store stays legal.
        let sw_sp = isa.b.cube(0xf807f, 0x0001_2023);
        let without = isa.b.not(sw_sp);
        let legal = isa.b.and(isa.base, without);
        let missing = rules.solve(&isa.b, legal).unwrap_err();
        assert!(missing.missing.iter().any(|m| m.capability
            == tailor_core::capability::Capability::StoreComputed(
                tailor_core::capability::Width::Word
            )));
        // A store based on another register is not needed by the stubs.
        let sw_a0 = isa.b.cube(0xf807f, 0x0005_2023);
        let without = isa.b.not(sw_a0);
        let legal = isa.b.and(isa.base, without);
        assert!(rules.solve(&isa.b, legal).is_ok());
        Ok(())
    }

    /// The rules must cover every word a stub can emit: each fallback lowers
    /// using only the union of the rule encodings.
    #[test]
    fn every_fallback_lowers_within_the_rule_encodings() -> Result<()> {
        let mut isa = isa::build(&Config::default())?;
        let (_, floor) = rule_floor(&mut isa);
        fallbacks_lower_within(&isa, floor);
        Ok(())
    }

    /// Each alternative rule stands in for the basis rule it replaces: the
    /// solver accepts the swapped set, and every fallback then lowers using
    /// only its encodings. Without the alternative the set is rejected.
    #[test]
    fn alternative_rules_replace_their_basis_rule() -> Result<()> {
        let mut isa = isa::build(&Config::default())?;
        let rules = isa::lowering_rules(&mut isa.b);
        for (dropped, added) in [
            ("beq", "bne-jump"),
            ("xori-not", "sub-not"),
            ("", "lui-constant"),
            ("", "slli-constant"),
        ] {
            let basis = |name: &str| !ALTERNATIVES.contains(&name) && name != dropped;
            let without = rule_set(&mut isa, &rules, basis);
            let with = rule_set(&mut isa, &rules, |name| basis(name) || name == added);
            assert!(rules.solve(&isa.b, with).is_ok(), "{added}");
            if !dropped.is_empty() {
                assert!(rules.solve(&isa.b, without).is_err(), "{dropped}");
            }
            fallbacks_lower_within(&isa, with);
        }
        Ok(())
    }

    fn fallbacks_lower_within(isa: &Isa, floor: Id) {
        let regs = [(10, 11, 12), (2, 2, 14), (5, 31, 0), (0, 12, 10)];
        let mut words = vec![0x1234_5537, 0xfffff517, 0x8000_00b7];
        for (d, a, b) in regs {
            let (d, a, b) = (d << 7, a << 15, b << 20);
            for f in 0..8 {
                for high in [0, 0x20, 0x01] {
                    words.push(high << 25 | b | a | f << 12 | d | 0x33);
                }
                words.push(b | a | f << 12 | 0x0080_0063);
                for imm in [0x7ff, 0x800, 0x41f, 3] {
                    words.push(imm << 20 | a | f << 12 | d | 0x13);
                }
            }
        }
        let mut checked = 0;
        for word in words {
            let Some(op) = isa::decode(word) else {
                continue;
            };
            if !rewrite::has_fallback(word, op) || isa.b.test(floor, word) {
                continue;
            }
            assert!(
                rewrite::expansion(word, op, 0, &isa.b, floor).is_some(),
                "{op:?} {word:08x} needs a word outside the rules"
            );
            checked += 1;
        }
        assert!(checked > 100, "only {checked} words checked");
    }

    /// The estimate's word count equals the stub area `emit` builds, for
    /// policies that select the alternative recipes. STOKE is off (empty
    /// replay), so every illegal word is in place or a stub.
    #[test]
    fn estimated_words_equal_the_emitted_stubs() -> Result<()> {
        let mut isa = isa::build(&Config::default())?;
        // mulhu, mulh, mul, bne, beq x0, lui, slli 1, sub, divu, srai;
        // then the exit store.
        let words = [
            0x02c5b533, 0x02c59533, 0x02c58533, 0x00c59463, 0x00058463, 0x000507b7, 0x00159513,
            0x40c58533, 0x02c5d533, 0x4035d513, 0x0041a223,
        ];
        let code: BTreeMap<u32, u32> = (0..).map(|k| program::ENTRY + 4 * k).zip(words).collect();
        let run = machine::Run {
            instructions: 11,
            static_words: 11,
            visits: code.keys().map(|&pc| (pc, 1)).collect(),
            stdout: vec![],
            status: 0,
            data: vec![],
            regs: [0; 32],
        };
        let profile = Profile::new(&code, &run)?;
        let end = Instant::now() + Duration::from_secs(30);
        for exclude in [
            json!([{"form": "mulhu"}, {"form": "mulh"}, {"form": "lui"}, {"form": "bne"}]),
            json!([{"form": "mul"}, {"form": "mulhu"}, {"form": "divu"}, {"form": "srai"}]),
            json!([{"form": "beq"}, {"form": "slli"}, {"form": "sub"}, {"form": "lui"}]),
        ] {
            let policy = serde_json::from_value(json!({ "exclude": exclude }))?;
            let legal = isa.restrict(&policy)?;
            let (_, words) = profile.estimate(&isa.b, legal);
            let plan = rewrite::plan(
                &code,
                &isa.b,
                legal,
                Some(&rewrite::Replacements::new()),
                tailor_core::stoke_isa::Adapter::Native,
                end,
            )?;
            assert_eq!(words, code.len() + plan.stubs.len(), "{exclude}");
        }
        Ok(())
    }

    #[test]
    fn grouped_estimate_prices_every_site_and_visit() -> Result<()> {
        let mut isa = isa::build(&Config::default())?;
        let (mul, add) = (0x02c58533, 0x00c58533); // mul/add x10,x11,x12
        let lone = 0x02c5c533; // div x10,x11,x12
        let code = BTreeMap::from([(0, mul), (4, add), (8, mul), (12, lone), (16, mul)]);
        // The site at 16 is never executed but still needs a stub.
        let run = machine::Run {
            instructions: 1000,
            static_words: 5,
            visits: BTreeMap::from([(0, 7), (4, 900), (8, 5), (12, 3)]),
            stdout: vec![],
            status: 0,
            data: vec![],
            regs: [0; 32],
        };
        let profile = Profile::new(&code, &run)?;
        assert_eq!(profile.estimate(&isa.b, isa.base), (1000, 5));
        let policy =
            serde_json::from_value(json!({"exclude": [{"form": "mul"}, {"form": "div"}]}))?;
        let legal = isa.restrict(&policy)?;
        let size =
            |word| rewrite::expansion(word, isa::decode(word).unwrap(), 0, &isa.b, legal).unwrap();
        let (m, d) = (size(mul), size(lone));
        assert_eq!(
            profile.estimate(&isa.b, legal),
            (
                1000 + 12 * m.instructions + 3 * d.instructions,
                5 + 3 * m.words + d.words
            )
        );
        Ok(())
    }
}
