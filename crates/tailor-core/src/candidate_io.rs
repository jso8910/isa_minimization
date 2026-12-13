//! JSON interchange for a complete ISA candidate.

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    path::Path,
};

use serde::{Deserialize, Serialize};

use crate::{
    bit::{Bit, BitPattern},
    instruction_semantics::FieldName,
    isa_specification::{FieldUses, ISA, MergeMode},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ISACandidate {
    pub valid_field_uses: HashMap<FieldName, FieldUses>,
    /// Key: instruction name. Value: set of form names
    pub active_forms: HashMap<String, HashSet<String>>,
}

impl ISACandidate {
    /// Generates an ISACandidate which supports all functions of an ISA
    pub fn max_isa(isa: &ISA) -> Self {
        let mut valid_field_uses = HashMap::new();
        let mut active_forms = HashMap::new();
        for instruction in isa.instructions.iter() {
            active_forms.insert(instruction.name.clone(), HashSet::new());
            let instr_forms = active_forms
                .get_mut(&instruction.name)
                .expect("Just added item to hashmap, but it isn't there!");
            for form in instruction.forms.iter() {
                instr_forms.insert(form.name.clone());
                for field in form.fields.iter() {
                    let Some(name) = field.name.clone() else {
                        continue;
                    };
                    if valid_field_uses.contains_key(&name) {
                        continue;
                    }
                    match field.merge_mode {
                        MergeMode::Uses => {
                            valid_field_uses.insert(
                                name.clone(),
                                FieldUses::Uses {
                                    name,
                                    patterns: HashSet::from([field.pattern.clone()]),
                                    len: field.pattern.len(),
                                },
                            );
                        }
                        MergeMode::VariableBits => {
                            valid_field_uses.insert(
                                name.clone(),
                                FieldUses::VariableBits {
                                    name,
                                    pattern: Some(field.pattern.clone()),
                                    len: field.pattern.len(),
                                },
                            );
                        }
                    }
                }
            }
        }
        Self {
            valid_field_uses,
            active_forms,
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct CandidateFile {
    active_forms: BTreeMap<String, Vec<String>>,
    field_uses: BTreeMap<String, FieldFile>,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum FieldFile {
    Uses { patterns: Vec<String> },
    VariableBits { pattern: Option<String> },
}

pub fn read_candidate(path: &Path, isa: &ISA) -> Result<ISACandidate, String> {
    let contents = fs::read_to_string(path).map_err(|err| format!("{}: {err}", path.display()))?;
    let file: CandidateFile =
        serde_json::from_str(&contents).map_err(|err| format!("{}: {err}", path.display()))?;
    candidate_from_file(file, isa)
}

pub fn write_max_candidate(path: &Path, isa: &ISA) -> Result<(), String> {
    write_candidate(path, &ISACandidate::max_isa(isa))
}

pub fn write_candidate(path: &Path, candidate: &ISACandidate) -> Result<(), String> {
    let active_forms = candidate
        .active_forms
        .iter()
        .map(|(name, forms)| {
            let mut forms: Vec<_> = forms.iter().cloned().collect();
            forms.sort();
            (name.clone(), forms)
        })
        .collect();
    let field_uses = candidate
        .valid_field_uses
        .iter()
        .map(|(name, uses)| {
            let value = match uses {
                FieldUses::Uses { patterns, .. } => {
                    let mut patterns: Vec<_> = patterns.iter().map(pattern_string).collect();
                    patterns.sort();
                    FieldFile::Uses { patterns }
                }
                FieldUses::VariableBits { pattern, .. } => FieldFile::VariableBits {
                    pattern: pattern.as_ref().map(pattern_string),
                },
            };
            (name.clone(), value)
        })
        .collect();
    let file = CandidateFile {
        active_forms,
        field_uses,
    };
    let json = serde_json::to_string_pretty(&file).map_err(|err| err.to_string())?;
    fs::write(path, format!("{json}\n")).map_err(|err| format!("{}: {err}", path.display()))
}

fn candidate_from_file(file: CandidateFile, isa: &ISA) -> Result<ISACandidate, String> {
    let expected_instructions: HashMap<_, HashSet<_>> = isa
        .instructions
        .iter()
        .map(|instruction| {
            (
                instruction.name.clone(),
                instruction
                    .forms
                    .iter()
                    .map(|form| form.name.clone())
                    .collect(),
            )
        })
        .collect();
    let mut expected_fields = HashMap::new();
    for instruction in &isa.instructions {
        for form in &instruction.forms {
            for field in &form.fields {
                if let Some(name) = &field.name {
                    match expected_fields
                        .insert(name.clone(), (field.merge_mode, field.pattern.len()))
                    {
                        Some(previous) if previous != (field.merge_mode, field.pattern.len()) => {
                            return Err(format!("ISA field {name} has inconsistent definitions"));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    if file.active_forms.len() != expected_instructions.len()
        || file
            .active_forms
            .keys()
            .any(|name| !expected_instructions.contains_key(name))
    {
        return Err("active_forms must contain exactly the ISA instruction names".into());
    }
    if file.field_uses.len() != expected_fields.len()
        || file
            .field_uses
            .keys()
            .any(|name| !expected_fields.contains_key(name))
    {
        return Err("field_uses must contain exactly the ISA field names".into());
    }

    let mut active_forms = HashMap::new();
    for (name, forms) in file.active_forms {
        let set: HashSet<_> = forms.iter().cloned().collect();
        if set.len() != forms.len() || !set.is_subset(&expected_instructions[&name]) {
            return Err(format!("{name}: duplicate or unknown form"));
        }
        active_forms.insert(name, set);
    }
    let mut valid_field_uses = HashMap::new();
    for (name, value) in file.field_uses {
        let (mode, len) = expected_fields[&name];
        let uses = match (mode, value) {
            (MergeMode::Uses, FieldFile::Uses { patterns }) => FieldUses::Uses {
                name: name.clone(),
                patterns: patterns
                    .into_iter()
                    .map(|pattern| parse_pattern(&name, &pattern, len))
                    .collect::<Result<HashSet<_>, _>>()?,
                len,
            },
            (MergeMode::VariableBits, FieldFile::VariableBits { pattern }) => {
                FieldUses::VariableBits {
                    name: name.clone(),
                    pattern: pattern
                        .map(|pattern| parse_pattern(&name, &pattern, len))
                        .transpose()?,
                    len,
                }
            }
            _ => return Err(format!("{name}: field kind does not match the ISA")),
        };
        valid_field_uses.insert(name, uses);
    }
    let candidate = ISACandidate {
        active_forms,
        valid_field_uses,
    };
    let max = ISACandidate::max_isa(isa);
    for instruction in &isa.instructions {
        for form in &instruction.forms {
            if form.unrestrictable {
                if !candidate.active_forms[&instruction.name].contains(&form.name)
                    || form
                        .fields_to_encodings(&candidate.valid_field_uses)
                        .into_iter()
                        .collect::<HashSet<_>>()
                        != form
                            .fields_to_encodings(&max.valid_field_uses)
                            .into_iter()
                            .collect::<HashSet<_>>()
                {
                    return Err(format!(
                        "{}/{} is unrestrictable",
                        instruction.name, form.name
                    ));
                }
            }
        }
    }
    Ok(candidate)
}

fn parse_pattern(name: &str, pattern: &str, len: usize) -> Result<BitPattern, String> {
    if pattern.len() != len
        || !pattern
            .bytes()
            .all(|byte| matches!(byte, b'0' | b'1' | b'x'))
    {
        return Err(format!(
            "{name}: expected a {len}-bit pattern containing only 0, 1, x"
        ));
    }
    Ok(BitPattern::parse(pattern))
}

fn pattern_string(pattern: &BitPattern) -> String {
    pattern
        .bits
        .iter()
        .map(|bit| match bit {
            Bit::Low => '0',
            Bit::High => '1',
            Bit::Var => 'x',
            Bit::Test => 'x',
        })
        .collect()
}
