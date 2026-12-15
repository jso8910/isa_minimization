pub mod bdd;
pub mod bit;
pub mod candidate_io;
pub mod capability;
pub mod core_definition;
pub mod decoded_program;
pub mod effect_analysis;
pub mod evaluator;
pub mod field_policy;
pub mod genome;
pub mod instruction_semantics;
pub mod isa;
pub mod isa_specification;
pub mod liveness;
pub mod lowering;
pub mod parser;
pub mod pipeline;
pub mod search;
pub mod semantic_matching;
pub mod stdcell_library;
pub mod stoke;
pub mod stoke_isa;
pub mod target;

use anyhow::{Result, ensure};
use std::{fs, path::Path, time::Instant};

pub fn write(path: &Path, value: &impl serde::Serialize) -> Result<()> {
    fs::write(path, serde_json::to_string_pretty(value)?)?;
    Ok(())
}

pub fn remaining(deadline: Instant) -> Result<u64> {
    let seconds = deadline.saturating_duration_since(Instant::now()).as_secs();
    ensure!(seconds > 0, "time budget exhausted");
    Ok(seconds)
}
