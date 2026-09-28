use std::{
    collections::{HashMap, HashSet},
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[allow(dead_code)]
#[path = "scratch_replacements.rs"]
pub mod scratch_replacements;

use self::scratch_replacements::ScratchReplacementProcessor;
use colored::*;
use glob::{MatchOptions, glob_with};
use isa_minimization::{
    bit::Bit,
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA},
    program_rewrite::{LabelAllocator, ProgramRewriteUtil},
};
use regex::Regex;

#[derive(Clone)]
struct FileLocation {
    pub file: PathBuf,
    pub line_num: usize,
}

pub struct Arm32Rewrite {
    label_allocator: LabelAllocator,
    scratch_processor: ScratchReplacementProcessor,
    stdlib_source: PathBuf,
    labels: HashMap<String, FileLocation>,
    locations: Vec<FileLocation>,
    macro_expansion_ids: HashSet<usize>,
    source_cache: HashMap<PathBuf, Vec<String>>,
    workdir: PathBuf,
}

impl Arm32Rewrite {
    pub fn new(stdlib_source: impl Into<PathBuf>, workdir: impl Into<PathBuf>) -> Self {
        Self {
            label_allocator: LabelAllocator::new("tailor"),
            scratch_processor: ScratchReplacementProcessor::load_default()
                .expect("failed to load ARM32 scratch replacement templates"),
            stdlib_source: stdlib_source.into(),
            labels: HashMap::new(),
            locations: Vec::new(),
            macro_expansion_ids: HashSet::new(),
            source_cache: HashMap::new(),
            workdir: workdir.into(),
        }
    }
}

impl ProgramRewriteUtil for Arm32Rewrite {
    fn workdir(&self) -> &PathBuf {
        &self.workdir
    }

    fn label_allocator(&mut self) -> &mut LabelAllocator {
        &mut self.label_allocator
    }

    fn library_files(&self) -> Vec<PathBuf> {
        println!("{}", "Building newlib".green());
        fs::create_dir_all(&self.workdir).expect("create rewrite workdir");
        let build_dir = self.workdir.join("build-newlib");
        let baseline_dir = self.workdir.join("newlib-assembly-baseline");
        let cached_archive = build_dir.join("arm-none-eabi/newlib/libc.a");
        let legacy_dirty_cache = cached_archive.is_file()
            && !baseline_dir.is_dir()
            && library_assembly_has_source_markers(&build_dir);
        if !cached_archive.is_file() || legacy_dirty_cache {
            let newlib_dir = self.workdir.join("newlib");
            if !newlib_dir.exists() {
                run_checked(
                    Command::new("cp")
                        .arg("-a")
                        .arg(&self.stdlib_source)
                        .arg(&newlib_dir),
                    "copy newlib into the rewrite workdir",
                );
            }
            // Apply the existing startup patch only to the copied newlib source.
            let patch_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("examples/arm32/newlib-no-mode-stack-init.patch");
            apply_workdir_patch(&newlib_dir, &patch_path);
            let build_script =
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/arm32/newlib-build.sh");
            let install_dir = self.workdir.join("newlib-install");
            run_checked(
                Command::new(build_script)
                    .arg(&newlib_dir)
                    .arg(&build_dir)
                    .arg(&install_dir),
                "build newlib",
            );
        }
        // Cached workdirs may contain an older archive. Remove its ARM monitor syscall
        // members so the nontrapping libnosys implementations resolve at link time.
        let libc_archive = build_dir.join("arm-none-eabi/newlib/libc.a");
        let archive_listing = run_checked(
            Command::new("arm-none-eabi-ar").arg("t").arg(&libc_archive),
            "list newlib C archive",
        );
        let archive_members: HashSet<_> = String::from_utf8_lossy(&archive_listing)
            .lines()
            .map(str::to_owned)
            .collect();
        let monitor_members = ["libc_a-libcfunc.o", "libc_a-trap.o", "libc_a-syscalls.o"]
            .into_iter()
            .filter(|member| archive_members.contains(*member))
            .collect::<Vec<_>>();
        if !monitor_members.is_empty() {
            run_checked(
                Command::new("arm-none-eabi-ar")
                    .arg("d")
                    .arg(&libc_archive)
                    .args(&monitor_members),
                "remove ARM monitor syscall objects from workdir archive",
            );
        }
        // The existing patch covers libgloss/arm/crt0.S. Generate the linked startup from
        // that source rather than newlib/libc/sys/arm/crt0.S, which lacks the patch.
        let patched_startup = build_dir.join("arm-none-eabi/libgloss/arm/patched-crt0.s");
        let mut preprocess = Command::new("arm-none-eabi-gcc");
        preprocess
            .arg("-mcpu=arm7tdmi")
            .arg("-marm")
            .arg("-DNO_MODE_STACK_INIT")
            .arg("-E")
            .arg("-x")
            .arg("assembler-with-cpp")
            .arg("-I")
            .arg(build_dir.join("arm-none-eabi/newlib"))
            .arg("-I")
            .arg(self.stdlib_source.join("libgloss/arm"))
            .arg("-I")
            .arg(self.stdlib_source.join("include"))
            .arg(self.stdlib_source.join("libgloss/arm/crt0.S"))
            .arg("-o")
            .arg(&patched_startup);
        run_checked(&mut preprocess, "preprocess patched ARM32 startup");
        let options = MatchOptions {
            case_sensitive: true,
            require_literal_separator: true,
            require_literal_leading_dot: false,
        };
        let mut files = glob_with(&format!("{}/**/*.s", build_dir.display()), options)
            .expect("glob generated newlib assembly")
            .map(|entry| entry.expect("read generated newlib assembly path"))
            .collect::<Vec<_>>();
        files.sort();
        restore_or_snapshot_library_assembly(&build_dir, &baseline_dir, &files);
        println!("{}", "Newlib successfully built!".green());
        files
    }

    /// Compiles a program to workdir/out/main.s using build_script
    fn compile_program_to_asm(&self, mut build_script: Command) -> PathBuf {
        // Run compile-program.sh script
        let status = build_script
            .arg(&self.workdir)
            .stdout(Stdio::null())
            .status()
            .expect("Failed to execute C program build script!");

        if !status.success() {
            panic!(
                "Program compilation script failed with exit code: {}",
                status
            );
        }

        let assembly = self.workdir.join("out").join("main.s");
        // Bare-metal newlib expects these optional legacy hooks even for plain C programs.
        let mut contents = fs::read_to_string(&assembly).expect("read compiled program assembly");
        contents
            .push_str("\n.text\n.global _init\n_init:\n\tbx lr\n.global _fini\n_fini:\n\tbx lr\n");
        fs::write(&assembly, contents).expect("write bare-metal init/fini hooks");
        assembly
    }

    fn asm_preproc(&mut self, assembly_path: &PathBuf, library_files: &Vec<PathBuf>) {
        self.labels.clear();
        self.locations.clear();
        self.macro_expansion_ids.clear();
        self.source_cache.clear();
        let mut files = vec![assembly_path.clone()];
        files.extend(library_files.iter().cloned());
        files.sort();
        files.dedup();
        for file in files {
            let contents = fs::read_to_string(&file)
                .unwrap_or_else(|err| panic!("read assembly {}: {err}", file.display()));
            let macro_emits = assembly_macro_emissions(&contents);
            let mut output = Vec::new();
            let mut executable = false;
            let mut in_macro = false;
            for line in contents.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with(".global __tailor_src_")
                    || (trimmed.starts_with("__tailor_src_") && trimmed.ends_with(':'))
                {
                    continue;
                }
                if trimmed.starts_with(".macro") {
                    in_macro = true;
                }
                if trimmed.starts_with(".endm") {
                    in_macro = false;
                }
                if trimmed == ".text" || trimmed.starts_with(".text ") {
                    executable = true;
                } else if trimmed.starts_with(".section") || trimmed.starts_with(".pushsection") {
                    executable = trimmed.contains(".text") || trimmed.contains("\"ax\"");
                } else if trimmed == ".data" || trimmed == ".bss" || trimmed == ".rodata" {
                    executable = false;
                }
                let first_token = trimmed.split_whitespace().next().unwrap_or("");
                let zero_byte_macro = macro_emits.get(first_token).is_some_and(|emits| !*emits);
                if executable && !in_macro && !zero_byte_macro && is_assembly_instruction(trimmed) {
                    let id = self.locations.len();
                    let name = format!("__tailor_src_{id}");
                    output.push(format!("	.global {name}"));
                    output.push(format!("{name}:"));
                    let location = FileLocation {
                        file: file.clone(),
                        line_num: output.len(),
                    };
                    self.labels.insert(name, location.clone());
                    self.locations.push(location);
                    if macro_emits.get(first_token).copied().unwrap_or(false)
                        || trimmed.contains(';')
                    {
                        self.macro_expansion_ids.insert(id);
                    }
                }
                output.push(line.to_owned());
            }
            let rewritten = format!("{}\n", output.join("\n"));
            fs::write(&file, rewritten)
                .unwrap_or_else(|err| panic!("write labeled assembly {}: {err}", file.display()));
            self.source_cache.insert(file, output);
        }
    }

    fn write_live_out_info(
        &self,
        live_out_regs: &std::collections::HashSet<
            isa_minimization::isa_specification::ArchitecturalRegister,
        >,
        info_file: &PathBuf,
    ) {
        let flags_are_live = live_out_regs
            .iter()
            .any(|register| (16..=19).contains(&register.identifier));

        let mut live_out_regs = live_out_regs
            .iter()
            .filter_map(|register| {
                if register.identifier <= 15 {
                    Some(register.identifier)
                } else if (16..=19).contains(&register.identifier) {
                    None
                } else {
                    panic!(
                        "Unsupported ARM live-out register identifier: {}",
                        register.identifier
                    );
                }
            })
            .collect::<Vec<_>>();
        live_out_regs.sort_unstable();
        live_out_regs.dedup();

        let mut live_out_tokens = live_out_regs
            .iter()
            .map(|register| register.to_string())
            .collect::<Vec<_>>();
        if flags_are_live {
            live_out_tokens.push("flag".to_string());
        }

        let live_out_info = live_out_tokens.join(",");

        if let Some(parent) = info_file.parent() {
            fs::create_dir_all(parent).unwrap_or_else(|e| {
                panic!(
                    "Failed to create info file parent directory {}: {}",
                    parent.to_string_lossy(),
                    e
                )
            });
        }

        fs::write(info_file, format!("{live_out_info}\n")).unwrap_or_else(|e| {
            panic!(
                "Failed to write live-out info to {}: {}",
                info_file.to_string_lossy(),
                e
            )
        });
    }

    fn scratch_replacement(
        &mut self,
        instruction: &isa_minimization::isa_specification::DecodedInstruction,
        candidate: &isa_minimization::isa_optimization::ISACandidate,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
    ) -> Option<String> {
        self.scratch_processor.replacement(
            instruction,
            scratchable_regs,
            candidate,
            &mut self.label_allocator,
        )
    }

    fn replace_assembly(
        &self,
        basic_block: &isa_minimization::program_analysis::BasicBlock,
        rewrite: String,
        _assembly_path: &PathBuf,
    ) {
        let locations = basic_block
            .instructions
            .iter()
            .map(|instruction| self.location(instruction.assembly_line).clone())
            .collect::<Vec<_>>();
        let first = locations.first().expect("rewrite group must be nonempty");
        assert!(locations.iter().all(|location| location.file == first.file));
        assert!(
            locations
                .windows(2)
                .all(|pair| pair[0].line_num < pair[1].line_num)
        );
        let mut lines = read_source_lines(&first.file);
        for location in locations.iter().skip(1) {
            lines[location.line_num].clear();
        }
        lines[first.line_num] = rewrite;
        write_source_lines(&first.file, &lines);
    }

    fn replace_assembly_line(&self, line_num: usize, rewrite: String, _assembly_path: &PathBuf) {
        let location = self.location(line_num);
        let mut lines = read_source_lines(&location.file);
        lines[location.line_num] = rewrite;
        write_source_lines(&location.file, &lines);
    }

    fn assembly_postprocess(&self, assembly_path: &PathBuf) {
        assert!(
            assembly_path.is_file(),
            "missing program assembly: {}",
            assembly_path.display()
        );
    }

    fn assemble_and_link(&self, program_asm: &PathBuf, library_files: &Vec<PathBuf>) -> PathBuf {
        let target = self.workdir.join("build-newlib/arm-none-eabi");
        let archives = [
            target.join("newlib/libc.a"),
            target.join("newlib/libm.a"),
            target.join("libgloss/libnosys/libnosys.a"),
        ];
        let mut sources_by_stem: HashMap<String, Vec<PathBuf>> = HashMap::new();
        for source in library_files {
            if source.with_extension("o").is_file() {
                let stem = source
                    .file_stem()
                    .expect("assembly stem")
                    .to_string_lossy()
                    .to_string();
                sources_by_stem
                    .entry(stem)
                    .or_default()
                    .push(source.clone());
            }
        }
        for archive in &archives {
            let listing = run_checked(
                Command::new("arm-none-eabi-ar").arg("t").arg(archive),
                "list newlib archive members",
            );
            let mut changed_objects = Vec::new();
            for member in String::from_utf8_lossy(&listing).lines() {
                let Some(stem) = member.strip_suffix(".o") else {
                    continue;
                };
                let Some(candidates) = sources_by_stem.get(stem) else {
                    continue;
                };
                let source = if candidates.len() == 1 {
                    &candidates[0]
                } else {
                    let member_bytes = run_checked(
                        Command::new("arm-none-eabi-ar")
                            .arg("p")
                            .arg(archive)
                            .arg(member),
                        "inspect duplicate archive member",
                    );
                    candidates
                        .iter()
                        .find(|source| {
                            fs::read(source.with_extension("o"))
                                .is_ok_and(|bytes| bytes == member_bytes)
                        })
                        .unwrap_or_else(|| {
                            panic!(
                                "cannot map {member} in {} to saved assembly",
                                archive.display()
                            )
                        })
                };
                let object = source.with_extension("o");
                assemble_source(source, &object);
                changed_objects.push(object);
            }
            if !changed_objects.is_empty() {
                let mut command = Command::new("arm-none-eabi-ar");
                command.arg("rcs").arg(archive).args(&changed_objects);
                run_checked(&mut command, "update newlib archive from labeled assembly");
            }
        }
        let startup_source = library_files
            .iter()
            .find(|path| path.ends_with("libgloss/arm/patched-crt0.s"))
            .expect("newlib startup assembly is missing");
        let startup_object = target.join("newlib/crt0.o");
        assemble_source(startup_source, &startup_object);
        let program_object = self.workdir.join("out/main.o");
        assemble_source(program_asm, &program_object);
        let final_elf = self.workdir.join("out/main.elf");
        let map_file = self.workdir.join("out/main.map");
        let mut linker = Command::new("arm-none-eabi-gcc");
        linker
            .arg("-mcpu=arm7tdmi")
            .arg("-marm")
            .arg("-mfloat-abi=soft")
            .arg("-nostdlib")
            .arg("-Wl,--gc-sections")
            .arg("-Wl,-e,_start")
            .arg(format!("-Wl,-Map={}", map_file.display()))
            .arg("-o")
            .arg(&final_elf)
            .arg(&startup_object)
            .arg(&program_object)
            .arg("-Wl,--start-group")
            .args(&archives)
            .arg("-lgcc")
            .arg("-Wl,--end-group");
        run_checked(&mut linker, "link ARM32 program and newlib");
        final_elf
    }

    fn preserve_baseline_elf(&self, elf_file: &PathBuf) {
        fs::copy(elf_file, self.workdir.join("out/main.baseline.elf"))
            .expect("preserve baseline ARM32 ELF for cycle comparison");
    }

    fn linked_image_size(&self, elf_file: &PathBuf) -> u64 {
        let output = run_checked(
            Command::new("arm-none-eabi-size").arg("-B").arg(elf_file),
            "measure linked ARM32 binary",
        );
        let report = String::from_utf8_lossy(&output);
        let values = report
            .lines()
            .nth(1)
            .unwrap_or_else(|| panic!("missing ARM32 size values for {}", elf_file.display()));
        let mut columns = values.split_whitespace();
        let text = columns
            .next()
            .and_then(|value| value.parse::<u64>().ok())
            .unwrap_or_else(|| panic!("invalid text size for {}: {values}", elf_file.display()));
        let data = columns
            .next()
            .and_then(|value| value.parse::<u64>().ok())
            .unwrap_or_else(|| panic!("invalid data size for {}: {values}", elf_file.display()));
        text.checked_add(data)
            .expect("linked ARM32 image size overflow")
    }

    fn adjust_analysis(
        &self,
        analysis: &mut isa_minimization::program_analysis::ProgramAnalysis<'_>,
    ) {
        for block in &mut analysis.program {
            let Some(last) = block.instructions.last() else {
                continue;
            };
            if last.name == "branch_ops_bx"
                && last
                    .field_value("rn_addr")
                    .is_some_and(|value| value.bits == [Bit::High, Bit::High, Bit::High, Bit::Low])
            {
                // ARM procedure returns preserve callee-saved registers and SP. r0/r1 carry
                // return values; caller-saved registers and NZCV are free after the return.
                block
                    .live_out_regs
                    .retain(|register| matches!(register.identifier, 0 | 1 | 4..=11 | 13));
                block.next_blocks.clear();
            }
        }
    }

    fn source_line(&self, line_id: usize) -> String {
        let location = self.location(line_id);
        self.source_cache[&location.file][location.line_num].clone()
    }

    fn source_location(&self, line_id: usize) -> (PathBuf, usize) {
        let location = self.location(line_id);
        (location.file.clone(), location.line_num)
    }

    fn validate_rewrite(&self, rewrite: &str) -> Result<(), String> {
        let assembly = self.workdir.join("out/greenthumb-validate.s");
        let object = self.workdir.join("out/greenthumb-validate.o");
        fs::write(&assembly, format!(".arm\n{rewrite}")).map_err(|err| err.to_string())?;
        let output = Command::new("arm-none-eabi-as")
            .arg("-mcpu=arm7tdmi")
            .arg("-o")
            .arg(&object)
            .arg(&assembly)
            .output()
            .map_err(|err| err.to_string())?;
        if output.status.success() {
            Ok(())
        } else {
            Err(String::from_utf8_lossy(&output.stderr).into_owned())
        }
    }

    fn read_elf(&self, elf_file: &PathBuf, isa: &ISA) -> Vec<DecodedInstruction> {
        let symbols = run_checked(
            Command::new("arm-none-eabi-nm").arg("-an").arg(elf_file),
            "read source marker symbols",
        );
        let mut marker_by_address = HashMap::new();
        let symbol_re = Regex::new(r"^([0-9a-fA-F]+)\s+\w\s+__tailor_src_(\d+)$").unwrap();
        for line in String::from_utf8_lossy(&symbols).lines() {
            if let Some(captures) = symbol_re.captures(line) {
                let address = usize::from_str_radix(&captures[1], 16).unwrap();
                let id: usize = captures[2].parse().unwrap();
                assert!(id < self.locations.len(), "unknown source marker {id}");
                assert!(
                    marker_by_address.insert(address, id).is_none(),
                    "ambiguous assembly mapping at {address:#x}"
                );
            }
        }
        let disassembly = run_checked(
            Command::new("arm-none-eabi-objdump")
                .arg("-d")
                .arg("--show-raw-insn")
                .arg(elf_file),
            "disassemble linked ARM32 ELF",
        );
        let instruction_re = Regex::new(r"^\s*([0-9a-fA-F]+):\s+([0-9a-fA-F]{8})\s+(\S+)").unwrap();
        let mut program = Vec::new();
        let mut previous_instruction = None::<(usize, usize)>;
        for line in String::from_utf8_lossy(&disassembly).lines() {
            let Some(captures) = instruction_re.captures(line) else {
                continue;
            };
            let address = usize::from_str_radix(&captures[1], 16).unwrap();
            let mnemonic = &captures[3];
            // Literal pools are data in executable sections. A marked source line must
            // still be decoded, even when objdump prints its word as a directive.
            if mnemonic.starts_with('.') && !marker_by_address.contains_key(&address) {
                continue;
            }
            let id = if let Some(id) = marker_by_address.get(&address) {
                *id
            } else if let Some((previous_address, previous_id)) = previous_instruction {
                if address == previous_address + 4
                    && self.macro_expansion_ids.contains(&previous_id)
                {
                    previous_id
                } else {
                    panic!("unmapped linked instruction at {address:#x}: {line}");
                }
            } else {
                panic!("unmapped linked instruction at {address:#x}: {line}");
            };
            let word = u32::from_str_radix(&captures[2], 16).unwrap();
            let bits: Vec<Bit> = (0..32)
                .rev()
                .map(|index| {
                    if word & (1 << index) != 0 {
                        Bit::High
                    } else {
                        Bit::Low
                    }
                })
                .collect();
            let mut decoded = isa
                .instructions
                .iter()
                .find_map(|instruction| instruction.find_match(&bits))
                .unwrap_or_else(|| {
                    panic!("cannot decode linked instruction at {address:#x}: {line}")
                });
            decoded.mem_addr = address;
            decoded.assembly_line = id;
            if self.macro_expansion_ids.contains(&id) {
                decoded.static_instruction = true;
                decoded.scratch_rewriteable = false;
            }
            program.push(decoded);
            previous_instruction = Some((address, id));
        }
        program.sort_by_key(|instruction| instruction.mem_addr);
        assert!(
            program
                .windows(2)
                .all(|pair| pair[0].mem_addr < pair[1].mem_addr),
            "duplicate linked instruction addresses"
        );
        program
    }
}

impl Arm32Rewrite {
    fn location(&self, line_id: usize) -> &FileLocation {
        self.locations
            .get(line_id)
            .unwrap_or_else(|| panic!("unknown assembly source identifier {line_id}"))
    }
}
fn library_assembly_has_source_markers(build_dir: &Path) -> bool {
    let options = MatchOptions {
        case_sensitive: true,
        require_literal_separator: true,
        require_literal_leading_dot: false,
    };
    glob_with(&format!("{}/**/*.s", build_dir.display()), options)
        .expect("glob cached newlib assembly")
        .any(|entry| {
            let path = entry.expect("read cached newlib assembly path");
            fs::read_to_string(&path)
                .unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
                .contains("__tailor_src_")
        })
}

pub(crate) fn restore_or_snapshot_library_assembly(
    build_dir: &Path,
    baseline_dir: &Path,
    files: &[PathBuf],
) {
    let restoring = baseline_dir.is_dir();
    let staging = baseline_dir.with_extension("snapshot-in-progress");
    if !restoring {
        if staging.exists() {
            fs::remove_dir_all(&staging).expect("remove incomplete newlib assembly snapshot");
        }
        fs::create_dir_all(&staging).expect("create newlib assembly snapshot");
    }
    for file in files {
        let relative = file
            .strip_prefix(build_dir)
            .expect("newlib assembly must be in build directory");
        let saved = if restoring {
            baseline_dir.join(relative)
        } else {
            staging.join(relative)
        };
        if restoring {
            assert!(
                saved.is_file(),
                "missing pristine newlib assembly {}",
                saved.display()
            );
            fs::copy(&saved, file)
                .unwrap_or_else(|err| panic!("restore {}: {err}", file.display()));
        } else {
            fs::create_dir_all(saved.parent().expect("saved assembly has parent"))
                .expect("create newlib assembly snapshot directory");
            fs::copy(file, &saved)
                .unwrap_or_else(|err| panic!("snapshot {}: {err}", file.display()));
        }
    }
    if !restoring {
        fs::rename(&staging, baseline_dir).expect("publish newlib assembly snapshot");
    }
}

fn assembly_macro_emissions(contents: &str) -> HashMap<String, bool> {
    let mut macros = HashMap::new();
    let mut current = None::<String>;
    for line in contents.lines() {
        let trimmed = line.trim();
        if let Some(name) = trimmed
            .strip_prefix(".macro ")
            .and_then(|rest| rest.split_whitespace().next())
        {
            current = Some(name.to_owned());
            macros.insert(name.to_owned(), false);
        } else if trimmed.starts_with(".endm") {
            current = None;
        } else if let Some(name) = &current {
            if is_assembly_instruction(trimmed) {
                macros.insert(name.clone(), true);
            }
        }
    }
    macros
}

fn is_assembly_instruction(line: &str) -> bool {
    line.chars()
        .next()
        .is_some_and(|ch| ch.is_ascii_alphabetic())
        && !line.ends_with(':')
        && !line.contains(':')
}

fn read_source_lines(path: &Path) -> Vec<String> {
    fs::read_to_string(path)
        .unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
        .lines()
        .map(str::to_owned)
        .collect()
}

fn write_source_lines(path: &Path, lines: &[String]) {
    fs::write(path, format!("{}\n", lines.join("\n")))
        .unwrap_or_else(|err| panic!("write {}: {err}", path.display()));
}

fn assemble_source(source: &Path, object: &Path) {
    let mut command = Command::new("arm-none-eabi-gcc");
    command
        .arg("-mcpu=arm7tdmi")
        .arg("-marm")
        .arg("-mfloat-abi=soft")
        .arg("-c")
        .arg("-x")
        .arg("assembler")
        .arg(source)
        .arg("-o")
        .arg(object);
    run_checked(&mut command, &format!("assemble {}", source.display()));
}

fn apply_workdir_patch(source_dir: &Path, patch_path: &Path) {
    let run_patch = |reverse: bool, dry_run: bool| {
        let patch_file = File::open(patch_path)
            .unwrap_or_else(|err| panic!("open {}: {err}", patch_path.display()));
        let mut command = Command::new("patch");
        command
            .arg("--batch")
            .arg("--silent")
            .arg("-d")
            .arg(source_dir)
            .arg("-p1");
        if reverse {
            command.arg("--reverse");
        } else {
            command.arg("--forward");
        }
        if dry_run {
            command.arg("--dry-run");
        }
        command
            .stdin(Stdio::from(patch_file))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .expect("run workdir patch")
    };
    if run_patch(false, true).success() {
        assert!(
            run_patch(false, false).success(),
            "failed to apply {} to {}",
            patch_path.display(),
            source_dir.display()
        );
    } else {
        assert!(
            run_patch(true, true).success(),
            "{} neither applies nor is already applied in {}",
            patch_path.display(),
            source_dir.display()
        );
    }
}

fn run_checked(command: &mut Command, context: &str) -> Vec<u8> {
    let output = command
        .output()
        .unwrap_or_else(|err| panic!("{context}: {err}"));
    if !output.status.success() {
        panic!(
            "{context} failed with {}\nstdout:\n{}\nstderr:\n{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    output.stdout
}
