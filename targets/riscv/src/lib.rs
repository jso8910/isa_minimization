//! RISC-V target adapter. ISA extensions, ELF layout, and board conventions
//! live here. The shared engine owns policy, synthesis, equivalence, and GA.
mod board;
mod isa;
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

struct RiscvExecution;

impl ExecutionBackend for RiscvExecution {
    type Image = Program;
    type Execution = machine::Run;

    fn validate(&self, image: &Program, bdd: &Bdd, legal: Id) -> Result<()> {
        image.validate(bdd, legal)
    }

    fn execute(&self, image: &Program, limit: u64, end: Instant) -> Result<machine::Run> {
        machine::run(image, limit, end)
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
                    config: &config,
                };
                job.setup(&isa, &out, &policy)?;
                let original = program::compile(&config, &application, &out, end)?;
                let before =
                    RiscvExecution.execute_legal(&original, &isa.b, isa.base, args.limit, end)?;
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
                out,
            } => {
                let job = Job {
                    end,
                    limit: args.limit,
                    resource_proof_seconds: args.resource_proof_seconds,
                    software_only: args.no_rtl,
                    config: &config,
                };
                job.optimize(&mut isa, &hardware, &application, max_slowdown, seed, &out)?;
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

struct Job<'a> {
    config: &'a Config,
    limit: u64,
    end: Instant,
    software_only: bool,
    resource_proof_seconds: Option<u64>,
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
        let witnesses = rewrite::emit(original, &isa.b, legal, &result, replay, self.end)?;
        write(&out.join("rewrite-witnesses.json"), &witnesses)?;
        let rewritten = Program::load(&result)?;
        let after = RiscvExecution.execute(&rewritten, self.limit, self.end)?;
        ensure!(
            RiscvExecution.same(before, &after),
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
    ) -> Result<Value> {
        let (area, edits, trace, precision) =
            model.emit(out, &isa.b, legal, &hardware.lib, self.end)?;
        fs::write(
            out.join("instruction_legal.v"),
            pipeline::legality(&isa.b, legal),
        )?;
        Ok(
            json!({"baseline_mapped_area":model.baseline,"mapped_area":area,
            "estimated_area":model.estimate(&isa.b,legal),"pipeline_edits":edits.len(),
            "trace_edits":trace,"precision_edits":precision}),
        )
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
            let before =
                RiscvExecution.execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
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
        let mut metrics = hardware.finish(isa, legal, hw, &model, out)?;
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
            let before =
                RiscvExecution.execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
            let after = self.rewrite(
                isa,
                legal,
                &original,
                &before,
                &replay,
                Some(&read(&out.join("rewrite-witnesses.json"))?),
            )?;
            ensure!(
                fs::read(replay.join("application_rewritten.elf"))?
                    == fs::read(out.join("application_rewritten.elf"))?,
                "RV rewrite differs on replay"
            );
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
        out: &Path,
    ) -> Result<()> {
        ensure!(
            cap.is_finite() && cap >= 1.,
            "max slowdown must be finite and at least 1"
        );
        self.setup(isa, out, &Policy::default())?;
        let original = program::compile(self.config, input, out, self.end)?;
        let before =
            RiscvExecution.execute_legal(&original, &isa.b, isa.base, self.limit, self.end)?;
        check_benchmark(input, &before)?;
        let mut model = self.model(isa, hw, out)?;
        let anchor = isa.restrict(&isa.def.search.anchor.clone())?;
        if anchor != isa.base || !self.config.has_m() {
            model.propose(&mut isa.b, anchor, &hw.lib, self.discovery_deadline())?;
        }
        let mut feedback = Profile {
            program: &original,
            run: &before,
        };
        let until = self.end.min(Instant::now() + Duration::from_secs(5));
        let selected = search::run(
            isa,
            isa.basis,
            |b, l| model.estimate(b, l),
            &mut feedback,
            Some(cap),
            true,
            seed,
            until,
        )?;
        write(
            &out.join("search.json"),
            &json!({"evaluated":selected.evaluated,
            "generations":selected.generations,"front":selected.front,"form_probe":selected.form_probe}),
        )?;
        let mut candidates = selected.front;
        candidates.sort_by(|a, b| {
            a.estimated_area
                .total_cmp(&b.estimated_area)
                .then_with(|| a.estimated_cycles.cmp(&b.estimated_cycles))
        });
        let default_dir = out.join("legal-baseline");
        let mut default_metrics = self.finish(isa, isa.base, hw, &model, &default_dir)?;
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
        for (i, c) in candidates
            .iter()
            .filter(|c| c.legal != isa.base)
            .take(3)
            .enumerate()
        {
            if Instant::now() >= until {
                break;
            }
            let trial = out.join(format!("candidate-{i}"));
            fs::create_dir_all(&trial)?;
            let job = Job {
                end: until,
                ..*self
            };
            let result = (|| {
                let after = job.rewrite(isa, c.legal, &original, &before, &trial, None)?;
                let mut metrics = job.finish(isa, c.legal, hw, &model, &trial)?;
                let area = metrics["mapped_area"]
                    .as_f64()
                    .context("missing candidate area")?;
                ensure!(
                    area < default_area,
                    "candidate did not improve the mapped area of the legal baseline"
                );
                let (old, new) = if let Some(old) = baseline {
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
                    (old, new)
                } else {
                    (before.instructions, after.instructions)
                };
                ensure!(
                    new as f64 <= old as f64 * cap,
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

struct Profile<'a> {
    program: &'a Program,
    run: &'a machine::Run,
}

impl Feedback for Profile<'_> {
    fn estimate(&self, b: &Bdd, legal: Id) -> (u64, usize) {
        let mut instructions = self.run.instructions;
        let mut words = self.program.code.len();
        for (&pc, &word) in &self.program.code {
            if b.test(legal, word) {
                continue;
            }
            if isa::decode(word).is_some_and(|op| rewrite::in_place(word, op, b, legal).is_some()) {
                continue;
            }
            let count = self.run.visits.get(&pc).copied().unwrap_or(0);
            let Some(op) = isa::decode(word).filter(|op| rewrite::has_fallback(word, *op)) else {
                return (u64::MAX, usize::MAX);
            };
            let Some(static_words) = rewrite::expansion(word, op, b, legal) else {
                return (u64::MAX, usize::MAX);
            };
            let dynamic = match op {
                isa::Op::Mul => 100.max(static_words as u64 * 2),
                isa::Op::Mulh | isa::Op::Mulhsu | isa::Op::Mulhu => {
                    190.max(static_words as u64 * 3)
                }
                isa::Op::Div | isa::Op::Divu | isa::Op::Rem | isa::Op::Remu => {
                    325.max(static_words as u64 * 6)
                }
                isa::Op::Sll => static_words as u64 + 60,
                _ => static_words as u64,
            };
            instructions = instructions.saturating_add(count.saturating_mul(dynamic));
            words += static_words;
        }
        (instructions, words)
    }
}
