//! Per-attempt history and logical-window completion reports.

use std::{fs, path::Path};

use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub(crate) enum AttemptStage {
    #[default]
    Initial,
    LongerNoSpill,
    Spill,
    SpillLegalization,
}

#[derive(Clone, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
pub(crate) struct CacheUsage {
    pub lookups: usize,
    pub candidates: usize,
    pub isa_rejections: usize,
    pub proof_checks: usize,
    pub proof_rejections: usize,
    pub proof_errors: usize,
    pub hits: usize,
    pub searches: usize,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct AttemptReport {
    pub number: usize,
    pub stage: AttemptStage,
    pub saved_registers: usize,
    pub timeout_seconds: u32,
    pub candidate_size: usize,
    pub minimum_scratch_registers: u32,
    pub elapsed_ms: u64,
    pub succeeded: bool,
    pub error: Option<String>,
    pub input: std::path::PathBuf,
    pub output: std::path::PathBuf,
    pub cache: CacheUsage,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct WindowReport {
    pub instruction_index: usize,
    pub source_file: std::path::PathBuf,
    pub source_line: usize,
    pub input_instructions: usize,
    pub succeeded: bool,
    pub elapsed_ms: u64,
    pub selected_attempt: Option<usize>,
    pub cache_used: bool,
    pub attempts: Vec<AttemptReport>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub(crate) struct RewriteReport {
    pub instruction_index: usize,
    pub source_file: std::path::PathBuf,
    pub source_line: usize,
    pub input_instructions: usize,
    pub succeeded: bool,
    pub cache_used: bool,
    pub split: bool,
    pub isolated_instructions: usize,
    pub elapsed_ms: u64,
    pub windows: Vec<WindowReport>,
}

#[derive(Clone, Debug, Default, Deserialize, Serialize, PartialEq, Eq)]
pub(crate) struct Totals {
    pub attempts: usize,
    pub searches: usize,
    pub cache_lookups: usize,
    pub cache_hits: usize,
    pub cache_candidates: usize,
    pub cache_isa_rejections: usize,
    pub cache_proof_checks: usize,
    pub cache_proof_rejections: usize,
    pub cache_proof_errors: usize,
    pub longer_retries: usize,
    pub spill_attempts: usize,
    pub spill_legalization_attempts: usize,
    pub max_saved_registers: usize,
}

impl Totals {
    pub(crate) fn include(&mut self, window: &WindowReport) {
        for attempt in &window.attempts {
            self.attempts += 1;
            self.searches += attempt.cache.searches;
            self.cache_lookups += attempt.cache.lookups;
            self.cache_hits += attempt.cache.hits;
            self.cache_candidates += attempt.cache.candidates;
            self.cache_isa_rejections += attempt.cache.isa_rejections;
            self.cache_proof_checks += attempt.cache.proof_checks;
            self.cache_proof_rejections += attempt.cache.proof_rejections;
            self.cache_proof_errors += attempt.cache.proof_errors;
            self.longer_retries += usize::from(attempt.stage == AttemptStage::LongerNoSpill);
            self.spill_attempts += usize::from(attempt.stage == AttemptStage::Spill);
            self.spill_legalization_attempts +=
                usize::from(attempt.stage == AttemptStage::SpillLegalization);
            self.max_saved_registers = self.max_saved_registers.max(attempt.saved_registers);
        }
    }

    fn fields(&self) -> String {
        let cache = if self.cache_hits > 0 && self.searches > 0 {
            "mixed"
        } else if self.cache_hits > 0 {
            "hit"
        } else if self.cache_lookups > 0 {
            "miss"
        } else {
            "disabled"
        };
        format!(
            "attempts={} searches={} cache={} cache_hits={}/{} longer_retries={} spill_attempts={} max_spilled={}",
            self.attempts,
            self.searches,
            cache,
            self.cache_hits,
            self.cache_lookups,
            self.longer_retries,
            self.spill_attempts,
            self.max_saved_registers,
        )
    }
}

impl RewriteReport {
    pub(crate) fn totals(&self) -> Totals {
        let mut totals = Totals::default();
        for window in &self.windows {
            totals.include(window);
        }
        totals
    }

    pub(crate) fn success_line(&self) -> String {
        let totals = self.totals();
        let route = if self.split {
            "split"
        } else if totals.spill_attempts > 0 {
            "spill"
        } else if totals.longer_retries > 0 {
            "longer_no_spill"
        } else {
            "initial"
        };
        let completed = self
            .windows
            .iter()
            .filter(|window| window.succeeded)
            .count();
        format!(
            "GreenThumb rewrite succeeded at {}:{}. [block={} route={} cache_used={} {} isolated={}/{} elapsed={:.2}s]",
            self.source_file.display(),
            self.source_line,
            self.instruction_index,
            route,
            self.cache_used,
            totals.fields(),
            if self.split { completed } else { 0 },
            self.isolated_instructions,
            self.elapsed_ms as f64 / 1000.0,
        )
    }
}

impl WindowReport {
    pub(crate) fn selected_cache_use(
        attempts: &[AttemptReport],
        succeeded: bool,
    ) -> (Option<usize>, bool) {
        if !succeeded {
            return (None, false);
        }
        let selected = attempts
            .iter()
            .rposition(|attempt| attempt.stage != AttemptStage::SpillLegalization);
        match selected {
            Some(index) => (
                Some(attempts[index].number),
                attempts[index..]
                    .iter()
                    .any(|attempt| attempt.succeeded && attempt.cache.hits > 0),
            ),
            None => (None, false),
        }
    }

    pub(crate) fn isolated_success_line(&self) -> String {
        let mut totals = Totals::default();
        totals.include(self);
        format!(
            "GreenThumb rewrite succeeded at {}:{}. [instruction={} scope=isolated cache_used={} {} elapsed={:.2}s]",
            self.source_file.display(),
            self.source_line,
            self.instruction_index,
            self.cache_used,
            totals.fields(),
            self.elapsed_ms as f64 / 1000.0,
        )
    }
}

pub(crate) fn write_report(path: &Path, report: &impl Serialize) {
    let result = serde_json::to_vec_pretty(report)
        .map_err(|err| err.to_string())
        .and_then(|json| fs::write(path, json).map_err(|err| err.to_string()));
    if let Err(reason) = result {
        eprintln!(
            "Could not write rewrite metrics to {}: {reason}",
            path.display()
        );
    }
}

pub(crate) fn read_report<T: serde::de::DeserializeOwned>(path: &Path) -> Option<T> {
    serde_json::from_slice(&fs::read(path).ok()?).ok()
}

#[derive(Serialize)]
pub(crate) struct RunReport {
    pub version: u32,
    pub elapsed_ms: u64,
    pub succeeded: usize,
    pub failed: usize,
    pub split_blocks: usize,
    pub cache_rewrites: usize,
    pub totals: Totals,
    pub blocks: Vec<RewriteReport>,
}

impl RunReport {
    pub(crate) fn new(blocks: Vec<RewriteReport>, elapsed_ms: u64) -> Self {
        let mut totals = Totals::default();
        for block in &blocks {
            for window in &block.windows {
                totals.include(window);
            }
        }
        Self {
            version: 1,
            elapsed_ms,
            succeeded: blocks.iter().filter(|block| block.succeeded).count(),
            failed: blocks.iter().filter(|block| !block.succeeded).count(),
            split_blocks: blocks.iter().filter(|block| block.split).count(),
            cache_rewrites: blocks
                .iter()
                .filter(|block| block.succeeded && block.cache_used)
                .count(),
            totals,
            blocks,
        }
    }

    pub(crate) fn summary_line(&self) -> String {
        format!(
            "Rewrite summary: succeeded={} failed={} split_blocks={} cache_rewrites={} {} elapsed={:.2}s",
            self.succeeded,
            self.failed,
            self.split_blocks,
            self.cache_rewrites,
            self.totals.fields(),
            self.elapsed_ms as f64 / 1000.0,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(crate) fn attempt(
        number: usize,
        stage: AttemptStage,
        saved: usize,
        cache_hit: bool,
    ) -> AttemptReport {
        AttemptReport {
            number,
            stage,
            saved_registers: saved,
            timeout_seconds: if stage == AttemptStage::LongerNoSpill {
                180
            } else {
                60
            },
            candidate_size: 8,
            minimum_scratch_registers: 2,
            elapsed_ms: 10,
            succeeded: true,
            error: None,
            input: "input.s".into(),
            output: "out".into(),
            cache: CacheUsage {
                lookups: 1,
                candidates: usize::from(cache_hit),
                proof_checks: usize::from(cache_hit),
                hits: usize::from(cache_hit),
                searches: usize::from(!cache_hit),
                ..Default::default()
            },
        }
    }

    pub(crate) fn window(
        index: usize,
        succeeded: bool,
        attempts: Vec<AttemptReport>,
    ) -> WindowReport {
        let (selected_attempt, cache_used) = WindowReport::selected_cache_use(&attempts, succeeded);
        WindowReport {
            instruction_index: index,
            source_file: "main.s".into(),
            source_line: index + 1,
            input_instructions: 1,
            succeeded,
            elapsed_ms: 10,
            selected_attempt,
            cache_used,
            attempts,
        }
    }

    #[test]
    fn split_completion_reports_cache_use_and_parent_fallback_depth() {
        let report = RewriteReport {
            instruction_index: 253,
            source_file: "main.s".into(),
            source_line: 1198,
            input_instructions: 4,
            succeeded: true,
            cache_used: true,
            split: true,
            isolated_instructions: 2,
            elapsed_ms: 240,
            windows: vec![
                window(
                    253,
                    false,
                    vec![
                        attempt(1, AttemptStage::Initial, 0, false),
                        attempt(2, AttemptStage::LongerNoSpill, 0, false),
                        attempt(3, AttemptStage::Spill, 1, false),
                        attempt(4, AttemptStage::Spill, 2, false),
                        attempt(5, AttemptStage::Spill, 3, false),
                    ],
                ),
                window(253, true, vec![attempt(1, AttemptStage::Initial, 0, true)]),
                window(255, true, vec![attempt(1, AttemptStage::Initial, 0, true)]),
            ],
        };
        let line = report.success_line();
        for expected in [
            "GreenThumb rewrite succeeded at main.s:1198.",
            "route=split",
            "cache_used=true",
            "attempts=7",
            "searches=5",
            "cache_hits=2/7",
            "max_spilled=3",
            "isolated=2/2",
        ] {
            assert!(line.contains(expected), "missing {expected}: {line}");
        }
        let json = serde_json::to_string(&report).unwrap();
        let restored: RewriteReport = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.totals(), report.totals());
        let run = RunReport::new(vec![report], 300);
        assert_eq!(run.cache_rewrites, 1);
        assert_eq!(run.totals.cache_hits, 2);
    }

    #[test]
    fn discarded_cache_hits_do_not_claim_the_final_rewrite_used_the_cache() {
        let mut attempts = vec![
            attempt(1, AttemptStage::Spill, 1, true),
            attempt(2, AttemptStage::SpillLegalization, 0, true),
            attempt(3, AttemptStage::SpillLegalization, 0, false),
            attempt(4, AttemptStage::Spill, 2, false),
        ];
        attempts[2].succeeded = false;
        let final_window = window(1, true, attempts.clone());
        assert_eq!(final_window.selected_attempt, Some(4));
        assert!(!final_window.cache_used);
        let mut totals = Totals::default();
        totals.include(&final_window);
        assert_eq!(
            totals.cache_hits, 2,
            "history still counts the abandoned hits"
        );
        assert!(!window(1, false, attempts).cache_used);
    }
}
