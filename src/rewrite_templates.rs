//! Register-parametric recipes learned exclusively from proven GreenThumb results.
//! Cache entries are hints: every instantiation must pass candidate checks and a new proof.

use std::{
    collections::{BTreeMap, HashMap, HashSet},
    fs,
    path::PathBuf,
    sync::{LazyLock, Mutex},
};

use regex::{Captures, Regex};
use serde::{Deserialize, Serialize};

static REGISTER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\b(?:r(?:1[0-5]|[0-9])|sp|lr|pc|ip|fp|sl|sb)\b").unwrap());
static PARAMETER: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\{([rt])(\d+)\}").unwrap());

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Template {
    source: String,
    replacement: String,
    temporaries: usize,
    proof: PathBuf,
}

#[derive(Default, Serialize, Deserialize)]
struct CacheFile {
    version: u32,
    templates: Vec<Template>,
}

pub(crate) struct RewriteTemplates {
    file: PathBuf,
    templates: Mutex<BTreeMap<String, Vec<Template>>>,
}

fn register_id(token: &str) -> u8 {
    match token {
        "sp" => 13,
        "lr" => 14,
        "pc" => 15,
        "ip" => 12,
        "fp" => 11,
        "sl" => 10,
        "sb" => 9,
        _ => token[1..].parse().unwrap(),
    }
}

fn clean(assembly: &str) -> String {
    assembly
        .lines()
        .map(|line| {
            line.split('@')
                .next()
                .unwrap()
                .split("//")
                .next()
                .unwrap()
                .trim()
                .to_ascii_lowercase()
        })
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

// Registers are bound in first-use order. Repeated registers retain their aliasing;
// different physical registers never collapse into the same parameter. SP/PC stay fixed.
fn source_pattern(assembly: &str) -> (String, Vec<u8>) {
    let mut registers = Vec::new();
    let pattern = REGISTER
        .replace_all(&clean(assembly), |caps: &Captures<'_>| {
            let register = register_id(&caps[0]);
            if matches!(register, 13 | 15) {
                return format!("r{register}");
            }
            let index = registers
                .iter()
                .position(|value| *value == register)
                .unwrap_or_else(|| {
                    registers.push(register);
                    registers.len() - 1
                });
            format!("{{r{index}}}")
        })
        .into_owned();
    let pattern = pattern
        .lines()
        .map(|line| {
            line.chars()
                .filter(|ch| !ch.is_whitespace())
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join("\n");
    (pattern, registers)
}

impl RewriteTemplates {
    pub(crate) fn len(&self) -> usize {
        self.templates.lock().unwrap().values().map(Vec::len).sum()
    }

    pub(crate) fn open(file: PathBuf) -> Self {
        let mut templates: BTreeMap<String, Vec<Template>> = BTreeMap::new();
        if let Ok(contents) = fs::read_to_string(&file) {
            if let Ok(saved) = serde_json::from_str::<CacheFile>(&contents) {
                if saved.version == 1 {
                    for template in saved.templates {
                        templates
                            .entry(template.source.clone())
                            .or_default()
                            .push(template);
                    }
                }
            }
        }
        Self {
            file,
            templates: Mutex::new(templates),
        }
    }

    /// Only call with an output that GreenThumb proved correct, never a handwritten
    /// scratch replacement or a speculative candidate from a failed search.
    pub(crate) fn learn(
        &self,
        source: &str,
        replacement: &str,
        proof: PathBuf,
    ) -> Result<(), String> {
        let (source, registers) = source_pattern(source);
        if source.is_empty() {
            return Ok(());
        }
        let bindings = registers
            .iter()
            .enumerate()
            .map(|(index, reg)| (*reg, index))
            .collect::<HashMap<_, _>>();
        let mut temporaries = Vec::new();
        let replacement = REGISTER
            .replace_all(&clean(replacement), |caps: &Captures<'_>| {
                let reg = register_id(&caps[0]);
                if matches!(reg, 13 | 15) {
                    return format!("r{reg}");
                }
                if let Some(index) = bindings.get(&reg) {
                    return format!("{{r{index}}}");
                }
                let index = temporaries
                    .iter()
                    .position(|value| *value == reg)
                    .unwrap_or_else(|| {
                        temporaries.push(reg);
                        temporaries.len() - 1
                    });
                format!("{{t{index}}}")
            })
            .into_owned();
        let template = Template {
            source: source.clone(),
            replacement,
            temporaries: temporaries.len(),
            proof,
        };
        let mut cache = self.templates.lock().unwrap();
        let entries = cache.entry(source).or_default();
        if entries
            .iter()
            .any(|entry| entry.replacement == template.replacement)
        {
            return Ok(());
        }
        entries.push(template);
        let saved = CacheFile {
            version: 1,
            templates: cache.values().flatten().cloned().collect(),
        };
        let json = serde_json::to_vec_pretty(&saved).map_err(|err| err.to_string())?;
        if let Some(parent) = self.file.parent() {
            fs::create_dir_all(parent).map_err(|err| err.to_string())?;
        }
        let temporary = self
            .file
            .with_extension(format!("{}.tmp", std::process::id()));
        fs::write(&temporary, json).map_err(|err| err.to_string())?;
        fs::rename(temporary, &self.file).map_err(|err| err.to_string())
    }

    pub(crate) fn instantiate(&self, source: &str, live_gprs: &HashSet<u8>) -> Vec<String> {
        let (pattern, registers) = source_pattern(source);
        // Snapshot under the lock; assembly checks and solver work must never hold it.
        let entries = self
            .templates
            .lock()
            .unwrap()
            .get(&pattern)
            .cloned()
            .unwrap_or_default();
        let free = (0..15)
            .filter(|reg| *reg != 13 && !registers.contains(reg) && !live_gprs.contains(reg))
            .collect::<Vec<_>>();
        entries
            .into_iter()
            .filter_map(|entry| {
                if entry.temporaries > free.len() {
                    return None;
                }
                let mut valid = true;
                let instantiated = PARAMETER
                    .replace_all(&entry.replacement, |caps: &Captures<'_>| {
                        let index = caps[2].parse::<usize>().unwrap_or(usize::MAX);
                        let register = if &caps[1] == "r" {
                            registers.get(index)
                        } else {
                            free.get(index)
                        };
                        match register {
                            Some(register) => format!("r{register}"),
                            None => {
                                valid = false;
                                String::new()
                            }
                        }
                    })
                    .into_owned();
                valid.then_some(instantiated)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Fixture {
        root: PathBuf,
        cache: RewriteTemplates,
    }
    impl Fixture {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let root = std::env::temp_dir().join(format!(
                "learned-templates-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir_all(&root).unwrap();
            Self {
                cache: RewriteTemplates::open(root.join("templates.json")),
                root,
            }
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn register_patterns_preserve_aliasing_conditions_immediates_and_special_registers() {
        assert_eq!(
            source_pattern("MVN ip, r6 @ comment").0,
            source_pattern("mvn r8,r9").0
        );
        assert_eq!(
            source_pattern("eor r1,r1,r2").0,
            source_pattern("eor r8,r8,r9").0
        );
        assert_ne!(
            source_pattern("eor r1,r1,r2").0,
            source_pattern("eor r8,r9,r9").0
        );
        assert_ne!(source_pattern("mov r1,#1").0, source_pattern("mov r2,#2").0);
        assert_ne!(
            source_pattern("moveq r1,r2").0,
            source_pattern("movne r1,r2").0
        );
        assert_ne!(
            source_pattern("add r0,sp,#4").0,
            source_pattern("add r0,r3,#4").0
        );
        assert_eq!(
            source_pattern("mov pc,lr").0,
            source_pattern("mov r15,r14").0
        );
    }

    #[test]
    fn learned_result_is_parameterized_persisted_and_instantiated_with_new_registers() {
        let fixture = Fixture::new();
        // Simulated GreenThumb output; production learning has exactly one post-proof entry point.
        fixture
            .cache
            .learn(
                "mvn r12,r6",
                "mvn r12,#0\nsub r12,r12,r6\n",
                fixture.root.join("proof"),
            )
            .unwrap();
        let saved = fs::read_to_string(&fixture.cache.file).unwrap();
        assert!(saved.contains("{r0}"));
        assert!(saved.contains("{r1}"));
        let reloaded = RewriteTemplates::open(fixture.cache.file.clone());
        assert_eq!(
            reloaded.instantiate("mvn r8,r9", &HashSet::new()),
            vec!["mvn r8,#0\nsub r8,r8,r9"]
        );
        assert!(
            reloaded
                .instantiate("mvn r8,r8", &HashSet::new())
                .is_empty()
        );
    }

    #[test]
    fn temporary_registers_are_distinct_dead_and_never_sp_or_pc() {
        let fixture = Fixture::new();
        fixture
            .cache
            .learn(
                "mvn r12,r6",
                "mvn r7,#0\nsub r12,r7,r6\nstr r7,[sp,#-4]",
                fixture.root.join("proof"),
            )
            .unwrap();
        let live = (0..16).filter(|reg| *reg != 3).collect();
        assert_eq!(
            fixture.cache.instantiate("mvn r8,r9", &live),
            vec!["mvn r3,#0\nsub r8,r3,r9\nstr r3,[r13,#-4]"]
        );
        assert!(
            fixture
                .cache
                .instantiate("mvn r8,r9", &(0..16).collect())
                .is_empty()
        );
    }

    #[test]
    fn concurrent_learning_does_not_lose_entries_or_corrupt_the_persistent_cache() {
        let fixture = Fixture::new();
        std::thread::scope(|scope| {
            for index in 0..16 {
                let fixture = &fixture;
                scope.spawn(move || {
                    fixture
                        .cache
                        .learn(
                            &format!("add r0,r1,#{index}"),
                            &format!("body r0,r1,#{index}"),
                            fixture.root.join(index.to_string()),
                        )
                        .unwrap();
                });
            }
        });
        let reloaded = RewriteTemplates::open(fixture.cache.file.clone());
        for index in 0..16 {
            assert_eq!(
                reloaded.instantiate(&format!("add r8,r9,#{index}"), &HashSet::new()),
                vec![format!("body r8,r9,#{index}")]
            );
        }
    }
}
