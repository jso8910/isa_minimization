use std::{
    collections::{HashMap, HashSet},
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

#[allow(dead_code)]
#[path = "scratch_replacements.rs"]
pub mod scratch_replacements;

use self::scratch_replacements::ScratchReplacementProcessor;
use colored::*;
use glob::{MatchOptions, glob_with};
use isa_minimization::{
    bit::Bit,
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA, StackDirection},
    program_analysis::BasicBlock,
    program_rewrite::{LabelAllocator, ProgramRewriteUtil, ScratchSpillPlan},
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

struct RewriteCheckDir {
    path: PathBuf,
}

impl RewriteCheckDir {
    fn new(workdir: &Path) -> Result<Self, String> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = workdir.join("out/rewrite-checks").join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        fs::create_dir_all(&path).map_err(|err| err.to_string())?;
        Ok(Self { path })
    }
}

impl Drop for RewriteCheckDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

impl Arm32Rewrite {
    fn assemble_rewrite(&self, rewrite: &str, dir: &Path) -> Result<PathBuf, String> {
        let assembly = dir.join("rewrite.s");
        let object = dir.join("rewrite.o");
        fs::write(&assembly, format!(".arm\n{rewrite}")).map_err(|err| err.to_string())?;
        let output = Command::new("arm-none-eabi-as")
            .arg("-mcpu=arm7tdmi")
            .arg("-o")
            .arg(&object)
            .arg(&assembly)
            .output()
            .map_err(|err| err.to_string())?;
        if output.status.success() {
            Ok(object)
        } else {
            Err(String::from_utf8_lossy(&output.stderr).into_owned())
        }
    }
}

// Unknown tokens are an error. Memory equivalence is always required by the
// symbolic checker, including when the liveness file omits the memory token.
fn live_mask(info: &Path) -> Result<u32, String> {
    let mut mask = 0;
    for tok in fs::read_to_string(info)
        .map_err(|e| e.to_string())?
        .trim()
        .split(',')
    {
        let r = match tok.trim() {
            "memory" | "" => continue,
            "n" => 16,
            "z" => 17,
            "c" => 18,
            "v" => 19,
            s => s
                .parse::<u32>()
                .ok()
                .filter(|&r| r < 16)
                .ok_or_else(|| format!("bad live-out {s}"))?,
        };
        mask |= 1 << r;
    }
    Ok(mask)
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
            let contents =
                repair_literal_load_ranges(&contents, &self.workdir, &mut self.label_allocator);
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
        let mut registers = live_out_regs
            .iter()
            .map(|register| register.identifier)
            .collect::<Vec<_>>();
        registers.sort_unstable();
        registers.dedup();
        let live_out_tokens = registers
            .into_iter()
            .map(|identifier| match identifier {
                0..=15 => identifier.to_string(),
                16 => "n".to_string(),
                17 => "z".to_string(),
                18 => "c".to_string(),
                19 => "v".to_string(),
                _ => panic!("Unsupported ARM live-out register identifier: {identifier}"),
            })
            .collect::<Vec<_>>();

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
        let check = RewriteCheckDir::new(&self.workdir)?;
        self.assemble_rewrite(rewrite, &check.path).map(|_| ())
    }

    fn supports_rewrite_templates(&self) -> bool {
        true
    }

    fn synthesize(
        &self,
        input: &PathBuf,
        info: &PathBuf,
        isa: &ISA,
        candidate: &isa_minimization::isa_optimization::ISACandidate,
        output: &PathBuf,
        seconds: u32,
    ) -> Result<Option<String>, String> {
        use isa_minimization::{arm32::stoke_arm, bdd::Bdd, field_policy};
        use std::time::{Duration, Instant};
        let src =
            self.decode_rewrite(&fs::read_to_string(input).map_err(|e| e.to_string())?, isa)?;
        if src.is_empty() || src.len() > 4 {
            return Ok(None);
        }
        let words: Vec<_> = src
            .iter()
            .map(|i| {
                i.bits
                    .iter()
                    .fold(0u32, |w, b| (w << 1) | u32::from(*b == Bit::High))
            })
            .collect();
        let live = live_mask(info)?;
        let mut b = Bdd::new();
        let allowed = field_policy::compile(
            &mut b,
            &field_policy::fields(isa, candidate).map_err(|e| e.to_string())?,
        );
        let result = stoke_arm::solve(
            &words,
            live,
            &|w| b.test(allowed, w),
            16384,
            42 + u64::from(seconds) + u64::from(live),
            Instant::now() + Duration::from_secs(seconds.into()),
        );
        let Some(body) = result.best else {
            return Ok(None);
        };
        // Print symbolic register names so the existing template cache can
        // generalize bindings. The caller reassembles and re-proves the text.
        let binary = output.join("body.bin");
        fs::write(
            &binary,
            body.iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<u8>>(),
        )
        .map_err(|e| e.to_string())?;
        let dis = Command::new("arm-none-eabi-objdump")
            .args([
                "-D",
                "-b",
                "binary",
                "-m",
                "arm",
                "-M",
                "reg-names-raw",
                "--no-show-raw-insn",
            ])
            .arg(&binary)
            .output()
            .map_err(|e| e.to_string())?;
        if !dis.status.success() {
            return Err(String::from_utf8_lossy(&dis.stderr).into_owned());
        }
        let lines: Vec<_> = String::from_utf8_lossy(&dis.stdout)
            .lines()
            .filter_map(|line| {
                let (pc, code) = line.trim().split_once(':')?;
                u32::from_str_radix(pc, 16).ok()?;
                Some(code.split('@').next()?.trim().to_string())
            })
            .collect();
        if lines.len() != body.len() {
            return Err("incomplete disassembly".into());
        }
        Ok(Some(lines.join("\n")))
    }

    fn prove_rewrite(
        &self,
        input: &PathBuf,
        replacement: &str,
        info: &PathBuf,
        isa: &ISA,
        dir: &PathBuf,
        _stack_scratch: bool,
    ) -> Result<bool, String> {
        use isa_minimization::{
            semantic_matching::{BddEquality, Z3EquivalenceManager},
            superoptimization::Program,
        };
        let decode = |text: &str| -> Result<Program, String> {
            let ins = self.decode_rewrite(text, isa)?;
            if ins.is_empty()
                || ins.iter().any(|i| {
                    i.branch_instruction.is_some()
                        || i.fields.iter().any(|f| {
                            (f.is_register_read || f.is_register_write)
                                && f.value.len() == 4
                                && f.value.to_int() == 15
                        })
                })
            {
                return Err("control flow or PC-relative template".into());
            }
            let len = ins.len();
            Ok(Program::from_instructions(ins, len))
        };
        let a = decode(&fs::read_to_string(input).map_err(|e| e.to_string())?)?;
        let b = decode(replacement)?;
        let live = live_mask(info)?;
        let regs = isa
            .registers
            .iter()
            .filter(|r| live & (1 << r.identifier) != 0)
            .cloned()
            .collect();
        let mut proof =
            Z3EquivalenceManager::from_instructions_with_live_out_registers(&a, &b, isa, regs);
        let result = proof.try_compare(std::time::Duration::from_secs(1));
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let status = match result {
            Some(BddEquality::Equal) => "proved",
            Some(_) => "counterexample",
            None => "unknown",
        };
        fs::write(dir.join("result.txt"), status).map_err(|e| e.to_string())?;
        Ok(status == "proved")
    }

    fn scratch_spill_plans(&self, block: &BasicBlock, isa: &ISA) -> Vec<ScratchSpillPlan> {
        // The body executes with a lower SP, so only wrap straight-line blocks
        // which do not refer to SP or PC. Operand fields also catch predicated
        // destinations, which are deliberately absent from consumed_registers.
        if isa.sp.register.identifier != 13 || isa.sp.direction != StackDirection::Downwards {
            return Vec::new();
        }
        let mut used = block
            .read_regs
            .union(&block.consumed_registers)
            .map(|register| register.identifier)
            .collect::<HashSet<_>>();
        for instruction in &block.instructions {
            if instruction.branch_instruction.is_some() {
                return Vec::new();
            }
            for field in &instruction.fields {
                if field.is_register_read || field.is_register_write {
                    used.insert(field.value.to_int() as u8);
                }
            }
            if let Some(reglist) = instruction.field_value("block_reglist") {
                for register in 0..16 {
                    if reglist.to_int() & (1 << register) != 0 {
                        used.insert(register);
                    }
                }
            }
        }
        if used.contains(&13) || used.contains(&15) {
            return Vec::new();
        }
        let eligible = |register: &&ArchitecturalRegister| {
            register.identifier_width == 4
                && register.width == 32
                && register.identifier < 15
                && register.identifier != 13
                && !used.contains(&register.identifier)
        };
        let free_count = isa
            .registers
            .iter()
            .filter(eligible)
            .filter(|register| !block.live_out_regs.contains(register))
            .count();
        let mut borrowable = isa
            .registers
            .iter()
            .filter(eligible)
            .filter(|register| block.live_out_regs.contains(register))
            .copied()
            .collect::<Vec<_>>();
        borrowable.sort_unstable_by_key(|register| std::cmp::Reverse(register.identifier));
        let first_count = (isa_minimization::constants::REWRITE_MIN_SCRATCH_REGS as usize)
            .saturating_sub(free_count)
            .max(1);
        (first_count..=borrowable.len())
            .map(|count| {
                let registers = borrowable[..count].to_vec();
                // Expand push/pop directly into scalar writeback transfers.
                // This avoids requiring ADD/SUB immediates for frame allocation.
                // Push an even word count to keep SP aligned for the body. An
                // odd count uses a duplicate save as padding; restoring it twice
                // is harmless. All saved slots are at/above the body's SP, so
                // STOKE's below-SP scratch writes cannot overwrite them.
                let mut pushed = registers.clone();
                if count % 2 != 0 {
                    pushed.push(registers[0]);
                }
                let prologue = pushed
                    .iter()
                    .map(|register| format!("str r{}, [r13, #-4]!", register.identifier))
                    .collect();
                let epilogue = pushed
                    .iter()
                    .rev()
                    .map(|register| format!("ldr r{}, [r13], #4", register.identifier))
                    .collect();
                ScratchSpillPlan {
                    registers,
                    scratch_register_count: (free_count + count) as u32,
                    prologue,
                    epilogue,
                }
            })
            .collect()
    }

    fn decode_rewrite(&self, rewrite: &str, isa: &ISA) -> Result<Vec<DecodedInstruction>, String> {
        let check = RewriteCheckDir::new(&self.workdir)?;
        let object = self.assemble_rewrite(rewrite, &check.path)?;
        let binary = check.path.join("rewrite.bin");
        let output = Command::new("arm-none-eabi-objcopy")
            .args(["-O", "binary", "-j", ".text"])
            .arg(&object)
            .arg(&binary)
            .output()
            .map_err(|err| err.to_string())?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned());
        }
        let bytes = fs::read(binary).map_err(|err| err.to_string())?;
        if bytes.len() % 4 != 0 {
            return Err("ARM32 rewrite has a partial instruction".into());
        }
        bytes
            .chunks_exact(4)
            .map(|bytes| {
                let word = u32::from_le_bytes(bytes.try_into().expect("four-byte instruction"));
                let bits = (0..32)
                    .rev()
                    .map(|index| {
                        if word & (1 << index) == 0 {
                            Bit::Low
                        } else {
                            Bit::High
                        }
                    })
                    .collect::<Vec<_>>();
                isa.instructions
                    .iter()
                    .find_map(|instruction| instruction.find_match(&bits))
                    .map(|mut instruction| {
                        preserve_pc_dependent_instruction(&mut instruction);
                        instruction
                    })
                    .ok_or_else(|| format!("cannot decode ARM32 rewrite instruction {word:#010x}"))
            })
            .collect()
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
            preserve_pc_dependent_instruction(&mut decoded);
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

/// PC reads depend on the instruction's position, even when the destination
/// is an ordinary GPR. In particular, `mov{cond} lr, pc; bx{cond} Rm` must
/// remain adjacent: inserting a spill epilogue between them breaks the return
/// address. Isolating the PC read lets the preceding block spill independently.
pub(crate) fn preserve_pc_dependent_instruction(instruction: &mut DecodedInstruction) {
    if instruction
        .fields
        .iter()
        .any(|field| field.is_register_read && field.value.len() == 4 && field.value.to_int() == 15)
    {
        instruction.static_instruction = true;
        instruction.scratch_rewriteable = false;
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

/// Expansion can move a compiler-emitted literal pool out of a load's immediate range.
/// Ask the assembler which loads overflow instead of estimating sizes of macros/directives.
/// Repair before source labeling so the branch around each new pool is analyzed and mapped.
fn repair_literal_load_ranges(
    contents: &str,
    workdir: &Path,
    labels: &mut LabelAllocator,
) -> String {
    let load_re =
        Regex::new(r"^\s*(ldr[a-z]*)\s+([a-zA-Z0-9]+)\s*,\s*(\.L[\w.$]+)\s*(?:@.*)?$").unwrap();
    if !contents.lines().any(|line| load_re.is_match(line)) {
        return contents.to_owned();
    }
    let label_re = Regex::new(r"^\s*(\.L[\w.$]+):\s*(.*)$").unwrap();
    let word_re = Regex::new(r"^\s*\.(?:long|word|4byte)\s+([^@,]+)(?:@.*)?$").unwrap();
    let token_re = Regex::new(r"[a-zA-Z_.$][\w.$]*").unwrap();
    let mut lines = contents.lines().map(str::to_owned).collect::<Vec<_>>();
    let mut constants = HashMap::new();
    let mut executable = false;
    for (index, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed == ".text" || trimmed.starts_with(".text ") {
            executable = true;
        } else if trimmed.starts_with(".section") || trimmed.starts_with(".pushsection") {
            executable = trimmed.contains(".text") || trimmed.contains("\"ax\"");
        } else if trimmed == ".data" || trimmed == ".bss" || trimmed == ".rodata" {
            executable = false;
        }
        let Some(label) = label_re.captures(line).filter(|_| executable) else {
            continue;
        };
        let word = if label[2].is_empty() || label[2].starts_with('@') {
            lines[index + 1..]
                .iter()
                .map(String::as_str)
                .find(|line| !line.trim().is_empty() && !line.trim().starts_with('@'))
                .unwrap_or("")
        } else {
            &label[2]
        };
        if let Some(word) = word_re.captures(word) {
            // A standalone '.' in the original expression refers to the old pool address.
            let expression = token_re.replace_all(word[1].trim(), |token: &regex::Captures<'_>| {
                if &token[0] == "." {
                    label[1].to_owned()
                } else {
                    token[0].to_owned()
                }
            });
            constants.insert(label[1].to_owned(), format!("\t.word {expression}"));
        }
    }
    if constants.is_empty() {
        return contents.to_owned();
    }
    let probe_dir = workdir.join("out");
    fs::create_dir_all(&probe_dir).expect("create literal range probe directory");
    let probe_source = probe_dir.join("literal-range-probe.s");
    let probe_object = probe_dir.join("literal-range-probe.o");
    let error_re = Regex::new(&format!(
        r"(?m)^{}:(\d+):(?:\d+:)? Error: bad immediate value for offset",
        regex::escape(&probe_source.to_string_lossy()),
    ))
    .unwrap();
    loop {
        write_source_lines(&probe_source, &lines);
        let output = assembly_command(&probe_source, &probe_object)
            .output()
            .expect("check ARM32 literal ranges");
        let mut repairs = Vec::new();
        for error in error_re.captures_iter(&String::from_utf8_lossy(&output.stderr)) {
            let index = error[1].parse::<usize>().unwrap() - 1;
            let Some(load) = lines.get(index).and_then(|line| load_re.captures(line)) else {
                continue;
            };
            let Some(word) = constants.get(&load[3]) else {
                continue;
            };
            let mut fresh_label = |kind| loop {
                let name = labels.fresh(kind);
                if !contents.contains(&name) {
                    break name;
                }
            };
            let literal = fresh_label("literal");
            let resume = fresh_label("literal_resume");
            repairs.push((
                index,
                format!(
                    "\t{} {}, {literal}\n\tb {resume}\n\t.p2align 2\n{literal}:\n{word}\n{resume}:",
                    &load[1], &load[2],
                ),
            ));
        }
        if repairs.is_empty() {
            break;
        }
        repairs.sort_unstable_by_key(|(index, _)| std::cmp::Reverse(*index));
        repairs.dedup_by_key(|(index, _)| *index);
        for (index, replacement) in repairs {
            lines.splice(index..=index, replacement.lines().map(str::to_owned));
        }
        // New islands can push another load over its limit. Repeat until no repair is needed.
    }
    let _ = fs::remove_file(probe_source);
    let _ = fs::remove_file(probe_object);
    format!("{}\n", lines.join("\n"))
}

fn assembly_command(source: &Path, object: &Path) -> Command {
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
    command
}

fn assemble_source(source: &Path, object: &Path) {
    run_checked(
        &mut assembly_command(source, object),
        &format!("assemble {}", source.display()),
    );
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
