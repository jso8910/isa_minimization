//! Pipeline-specific artifacts and replay, shared with the normal CLI.
use super::{Binding, Certified, Mapping, Model, ProofMethod, board, map};
use crate::{Id, Isa, Job, arm, remaining, write};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, path::Path};

impl Job<'_> {
    pub fn pipeline(&self, dir: &Path, isa: &mut Isa) -> Result<Option<Model>> {
        let Some(path) = &self.cfg.pipeline_binding else {
            return Ok(None);
        };
        fs::create_dir_all(dir)?;
        let binding = Binding::load(path)?;
        let mapping = self.cfg.pipeline_mapping.unwrap_or_default();
        let model = Model::new(
            binding,
            &self.cfg.core,
            dir,
            &mut isa.b,
            isa.base,
            &self.cfg.lib,
            self.deadline,
            mapping,
        )?;
        write(&dir.join(super::MAPPING_FILE), &mapping)?;
        write(&dir.join(super::MANIFEST), &model.binding)?;
        Ok(Some(model))
    }

    /// Emit and prove a pipeline design. Pass the certificate to
    /// `Model::register` so that stricter policies can reuse the proof.
    pub fn pipeline_trial(
        &self,
        model: &Model,
        dir: &Path,
        isa: &Isa,
        legal: Id,
    ) -> Result<(Value, Certified)> {
        let certified = model.emit_certified(dir, &isa.b, legal, &self.cfg.lib, self.deadline)?;
        let edits = &certified.edits;
        let resources = edits.iter().filter(|e| e.removed().is_some()).count();
        let metrics = json!({
            "mapped_area":certified.area,"baseline_mapped_area":model.baseline,
            "estimated_area":model.estimate(&isa.b,legal),
            "eliminated_resources":resources,
            "tied_inputs":edits.len()-resources,
            "trace_tied_inputs":certified.traced,
            "precision_tied_inputs":certified.precision,
            "proof":certified.method
        });
        Ok((metrics, certified))
    }

    pub fn pipeline_gate(
        &self,
        binding: &Binding,
        dir: &Path,
        model: &Path,
        elf: &Path,
        reference: &arm::Run,
        isa: &Isa,
        legal: Id,
    ) -> Result<u64> {
        board::measure(
            binding,
            dir,
            model,
            &self.cfg.lib,
            elf,
            reference,
            &isa.b,
            legal,
            self.cfg.limit,
            matches!(&self.cfg.command, crate::Action::Optimize { .. }),
            self.deadline,
        )
    }

    pub fn pipeline_verify(
        &self,
        dir: &Path,
        isa: &Isa,
        legal: Id,
        reference: &arm::Run,
        metrics: &Value,
        software_only: bool,
        basis: bool,
    ) -> Result<()> {
        let (configured, design) = self.pipeline_replay_input(dir)?;
        if !software_only {
            self.pipeline_replay_hardware(dir, isa, legal, metrics, &design, &configured)?;
        } else if !self.cfg.no_rtl {
            map(
                &design,
                &[],
                dir,
                "baseline",
                &self.cfg.lib,
                self.deadline,
                Mapping::load(dir)?,
            )?;
        }
        if !self.cfg.no_rtl {
            let baseline = dir.join("baseline.v");
            let original = self.pipeline_gate(
                &configured,
                &dir.join("gate-original"),
                &baseline,
                &dir.join("application_original.elf"),
                reference,
                isa,
                isa.base,
            )?;
            let mapped = if software_only {
                &baseline
            } else {
                &dir.join("remapped.v")
            };
            let original_elf = dir.join("application_original.elf");
            let rewritten_elf = dir.join("application_rewritten.elf");
            let rewritten = if legal == isa.base
                && fs::read(&baseline)? == fs::read(mapped)?
                && board::same_image(&original_elf, &rewritten_elf)?
            {
                original
            } else {
                self.pipeline_gate(
                    &configured,
                    &dir.join("gate-replay"),
                    mapped,
                    &rewritten_elf,
                    reference,
                    isa,
                    legal,
                )?
            };
            if let Some(cap) = metrics["max_slowdown"].as_f64() {
                ensure!(
                    rewritten as f64 <= cap * original as f64,
                    "measured pipeline slowdown exceeds cap"
                );
            }
            if let Some(c) = metrics.get("gate_cycles") {
                ensure!(
                    c["original"] == original && c["restricted"] == rewritten,
                    "pipeline cycle measurements differ on replay"
                );
            }
        }
        eprintln!("Pipeline legality, execution and replay passed.");
        crate::verification(dir, !software_only, true, !self.cfg.no_rtl, basis)
    }

    fn pipeline_replay_input(&self, dir: &Path) -> Result<(Binding, super::Design)> {
        let stored = Binding::load(&dir.join(super::MANIFEST))?;
        let configured = Binding::load(
            self.cfg
                .pipeline_binding
                .as_deref()
                .context("pass --pipeline-binding with the original binding")?,
        )?;
        ensure!(
            stored == configured,
            "pipeline binding differs from saved run"
        );
        let design = super::Design::load(&self.cfg.core, &configured)?;
        Ok((configured, design))
    }

    pub fn pipeline_verify_specialization(
        &self,
        dir: &Path,
        isa: &Isa,
        legal: Id,
        basis: bool,
    ) -> Result<()> {
        let (binding, design) = self.pipeline_replay_input(dir)?;
        let metrics = serde_json::from_slice(&fs::read(dir.join("metrics.json"))?)?;
        self.pipeline_replay_hardware(dir, isa, legal, &metrics, &design, &binding)?;
        println!("Pipeline logic proof, protected controls and remapping passed.");
        crate::verification(dir, true, false, false, basis)
    }

    fn pipeline_replay_hardware(
        &self,
        dir: &Path,
        isa: &Isa,
        legal: Id,
        metrics: &Value,
        design: &super::Design,
        binding: &Binding,
    ) -> Result<()> {
        let edits: Vec<super::Edit> =
            serde_json::from_slice(&fs::read(dir.join("pipeline-edits.json"))?)?;
        let expected = design.abstracted(&edits)?;
        let saved: Value = serde_json::from_slice(&fs::read(dir.join("core_specialized.json"))?)?;
        ensure!(
            expected == saved,
            "specialized design differs from certified edits"
        );
        let rebuilt = dir.join("replayed-source.v");
        super::source(dir, &edits, &rebuilt, self.deadline)?;
        ensure!(
            fs::read(&rebuilt)? == fs::read(dir.join("core_specialized.v"))?,
            "pipeline Verilog differs from reproducible source"
        );
        let method: ProofMethod = match fs::read(dir.join("pipeline-proof.json")) {
            Ok(bytes) => serde_json::from_slice(&bytes)?,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => ProofMethod::default(),
            Err(err) => return Err(err.into()),
        };
        method.certify(design, binding, &edits, &isa.b, legal, dir, self.deadline)?;
        let mapping = Mapping::load(dir)?;
        ensure!(
            self.cfg
                .pipeline_mapping
                .is_none_or(|requested| requested == mapping),
            "--pipeline-mapping differs from the saved mode"
        );
        let mapped = map(
            design,
            &edits,
            dir,
            "remapped",
            &self.cfg.lib,
            self.deadline,
            mapping,
        )?;
        ensure!(
            fs::read(dir.join("remapped.v"))? == fs::read(dir.join("core_resynthesized.v"))?,
            "pipeline remapping differs"
        );
        let baseline = map(
            design,
            &[],
            dir,
            "baseline",
            &self.cfg.lib,
            self.deadline,
            mapping,
        )?;
        super::check_partition(
            &dir.join("baseline-mapped.json"),
            &dir.join("remapped-mapped.json"),
            &binding.module,
            design.protected_count() != 0,
        )?;
        let hw = metrics.get("hardware").unwrap_or(metrics);
        ensure!(
            hw["mapped_area"].as_f64() == Some(mapped)
                && metrics["baseline_mapped_area"].as_f64() == Some(baseline),
            "saved pipeline area differs from matched remapping"
        );
        Ok(())
    }

    pub fn pipeline_specialize(
        &self,
        out: &Path,
        isa: &mut Isa,
        legal: Id,
        application: Option<&Path>,
    ) -> Result<Value> {
        ensure!(
            self.cfg.max_slowdown.is_none() || (application.is_some() && !self.cfg.no_rtl),
            "a pipeline cycle cap requires --application and gate simulation"
        );
        let software = application
            .map(|input| self.rewrite_application(input, isa, legal))
            .transpose()?;
        let mut model = self
            .pipeline(out, isa)?
            .context("pipeline binding missing")?;
        // Leave room for both mapped ELF runs after discovering and checking edits.
        let hardware_job = Job {
            cfg: self.cfg,
            started: self.started,
            deadline: if software.is_some() && !self.cfg.no_rtl {
                self.deadline - std::time::Duration::from_secs((self.cfg.budget / 3).min(120))
            } else {
                self.deadline
            },
        };
        let hw = hardware_job.pipeline_discovery(&mut model, isa, legal, out)?;
        let Some((original, software)) = software else {
            return Ok(hw);
        };
        let mut metrics = json!({
            "baseline_mapped_area": model.baseline,
            "max_slowdown": self.cfg.max_slowdown,
            "hardware": hw,
            "software": software
        });
        if !self.cfg.no_rtl {
            let before = self.pipeline_gate(
                &model.binding,
                &out.join("gate-original"),
                &out.join("baseline.v"),
                &out.join("application_original.elf"),
                &original,
                isa,
                isa.base,
            )?;
            let after = self.pipeline_gate(
                &model.binding,
                &out.join("gate-specialized"),
                &out.join("core_resynthesized.v"),
                &out.join("application_rewritten.elf"),
                &original,
                isa,
                legal,
            )?;
            if let Some(cap) = self.cfg.max_slowdown {
                ensure!(
                    after as f64 <= cap * before as f64,
                    "measured pipeline slowdown exceeds cap"
                );
            }
            metrics["gate_cycles"] = json!({"original": before, "restricted": after});
        }
        Ok(metrics)
    }

    fn pipeline_discovery(
        &self,
        model: &mut Model,
        isa: &mut Isa,
        legal: Id,
        dir: &Path,
    ) -> Result<Value> {
        // Leave part of the total budget for mapping and a quiet proof of
        // the original if this tentative deletion does not pass.
        let until = std::time::Instant::now()
            + std::time::Duration::from_secs((remaining(self.deadline)? / 3).clamp(1, 60));
        model.propose(&mut isa.b, legal, &self.cfg.lib, until)?;
        Ok(self.pipeline_trial(model, dir, isa, legal)?.0)
    }
}
