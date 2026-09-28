use std::{
    collections::HashSet,
    env,
    ffi::OsString,
    fs,
    path::{Component, PathBuf},
    process::Command,
};

use crate::{
    constants::{
        GREENTHUMB_CANDIDATE_SIZE, GREENTHUMB_CORES, GREENTHUMB_MIN_SCRATCH_REGS,
        GREENTHUMB_PERFORMANCE_COST_OPT, GREENTHUMB_PERFORMANCE_COST_SYN,
        GREENTHUMB_REWRITE_MODE_FLAG, GREENTHUMB_SEARCH_MODE_FLAG, GREENTHUMB_TIMEOUT_SECONDS,
    },
    greenthumb_restrictions::{GreenthumbRestrictionOptions, GreenthumbRestrictionSet},
    isa_optimization::ISACandidate,
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA, StackDirection},
    program_analysis::{BasicBlock, ProgramAnalysis},
};

pub trait ProgramRewriteUtil {
    fn workdir(&self) -> &PathBuf;

    /// Traits cannot require concrete fields, so implementers expose their allocator here.
    fn label_allocator(&mut self) -> &mut LabelAllocator;

    /// Returns paths to all library (eg C standard library, startup code, etc.) assembly .s files
    fn library_files(&self) -> Vec<PathBuf>;

    /// Compiles a program to an assembly file using a build script. The assembly file should be
    /// outputted at workdir()/out/main.s, and the obj/elf file should be at workdir()/out/main.o.
    /// The command will be called by adding a final argument at the end of the command, workdir(),
    /// so there should be room for that command line argument to decide where the files end up.
    fn compile_program_to_asm(&self, build_script: Command) -> PathBuf;

    /// Pre-processing to modify the assembly file for analysis. For example, you may
    /// want to add labels before every line so you can more easily identify what line and file an
    /// instruction came from.
    /// This function can be run multiple times, so this should be taken into account. If you add
    /// labels before each line, for example, you will likely want to have an easy way to remove all
    /// of these labels at the start of this function.
    fn asm_preproc(&mut self, assembly_path: &PathBuf, library_files: &Vec<PathBuf>);

    /// Write live-out register info in the format which Greenthumb is expecting (ISA specific)
    fn write_live_out_info(
        &self,
        live_out_regs: &HashSet<ArchitecturalRegister>,
        info_file: &PathBuf,
    );

    /// Some instructions cannot be fixed by straight-line replacements. For example, MUL, MULL,
    /// MLA, etc. So, this function takes, as input, any instruction, and outputs an assembly string
    /// which contains whatever loops or control flow is necessary to replicate an instruction.
    fn scratch_replacement(
        &mut self,
        instruction: &DecodedInstruction,
        candidate: &ISACandidate,
        scratchable_regs: &HashSet<ArchitecturalRegister>,
    ) -> Option<String>;

    /// Replaces a basic block with its rewrite. The rewrite should
    /// contain valid assembly syntax outputted by Greenthumb.
    fn replace_assembly(&self, basic_block: &BasicBlock, rewrite: String, assembly_path: &PathBuf);

    /// Replaces a single line of assembly with a valid rewrite
    fn replace_assembly_line(&self, line_num: usize, rewrite: String, assembly_path: &PathBuf);

    /// Post-processing run on assembly file before final compilation. For example, in ARM,
    /// if your pre-processing in `compile_program` involves changing all ldr, rd, =value
    /// pseudo-instructions to static literal pool instructions, you might want to check in the
    /// post-processing step if there is a legal immediate move you can replace the memory access
    /// with.
    fn assembly_postprocess(&self, assembly_path: &PathBuf);

    /// Assembles and links the main program and library files, returning the resulting final ELF file.
    fn assemble_and_link(&self, program_asm: &PathBuf, library_files: &Vec<PathBuf>) -> PathBuf;

    /// Returns the loadable text and initialized-data size of a linked binary.
    fn linked_image_size(&self, elf_file: &PathBuf) -> u64;
    /// Save the original ELF before later assemble/link passes reuse its path.
    fn preserve_baseline_elf(&self, _elf_file: &PathBuf) {}

    /// Returns the mapped source text for a decoded instruction's assembly_line identifier.
    fn source_line(&self, line_id: usize) -> String;

    /// Returns the assembly file and zero-based line for a source identifier.
    fn source_location(&self, line_id: usize) -> (PathBuf, usize);

    /// ISA-specific control-flow and calling-convention adjustment before liveness propagation.
    fn adjust_analysis(&self, _analysis: &mut ProgramAnalysis<'_>) {}

    /// Checks that the optimizer's text can be assembled for the target architecture.
    fn validate_rewrite(&self, _rewrite: &str) -> Result<(), String> {
        Ok(())
    }

    /// Reads every linked executable instruction, including pulled-in library code.
    fn read_elf(&self, elf_file: &PathBuf, isa: &ISA) -> Vec<DecodedInstruction>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RewriteGrouping {
    BasicBlocks,
    Instructions(usize),
}

/// Compiles and rewrites a program for a given ISA modification, outputting the final ELF file.
///
/// # Arguments
/// * `build_script` - A partially formed Command for a build script which takes one additional
///   argument (the workdir where the files will be outputted). This script should place an assembly
///   file in the location expected by your implementation of `compile_program_to_asm`, or otherwise
///   communicate where its file is to that function.
/// * `candidate` - the ISA candidate which the program is to be rewritten under.
/// * `isa` - the base ISA
/// * `rewrite_util` - Your implementation of the ISA-specific functions needed to compile, rewrite,
///   etc.
pub fn rewrite_program<'a, T: ProgramRewriteUtil>(
    build_script: Command,
    candidate: ISACandidate,
    isa: &'a ISA,
    mut rewrite_util: T,
    grouping: RewriteGrouping,
) -> PathBuf {
    let library_files = rewrite_util.library_files();
    let assembly_path = rewrite_util.compile_program_to_asm(build_script);

    rewrite_util.asm_preproc(&assembly_path, &library_files);

    let mut elf_file_prerewrite = rewrite_util.assemble_and_link(&assembly_path, &library_files);
    let original_binary_size = rewrite_util.linked_image_size(&elf_file_prerewrite);
    rewrite_util.preserve_baseline_elf(&elf_file_prerewrite);
    let mut program = rewrite_util.read_elf(&elf_file_prerewrite, isa);

    let mut seen_scratch_programs = HashSet::new();
    // Scratch replacements can be recursive, potentially, so we want to keep running until there
    // are no longer any relevant scratch replacements.
    loop {
        let signature = program
            .iter()
            .map(|instruction| instruction.bits.clone())
            .collect::<Vec<_>>();
        assert!(
            seen_scratch_programs.insert(signature),
            "scratch replacements did not make progress near ELF address {:?}",
            program.first().map(|instruction| instruction.mem_addr)
        );
        // Scratch replacements can expand to assembly which itself needs a scratch replacement, so
        // keep assembling and decoding until the current program has no scratchable instructions.
        let mut scratch_analysis =
            ProgramAnalysis::from_program_split_every_instruction(program.clone(), isa);
        rewrite_util.adjust_analysis(&mut scratch_analysis);
        scratch_analysis.compute_liveliness();

        let mut replacements = Vec::new();
        for block in scratch_analysis.program.iter() {
            let instruction = block
                .instructions
                .first()
                .expect("instruction-split analysis should produce non-empty blocks");

            if candidate.supports_instruction(instruction) {
                continue;
            }

            let scratchable_regs = isa
                .registers
                .iter()
                .filter(|register| !block.live_out_regs.contains(register))
                .cloned()
                .collect();
            if let Some(rewrite) =
                rewrite_util.scratch_replacement(instruction, &candidate, &scratchable_regs)
            {
                replacements.push((instruction.assembly_line, rewrite));
            }
        }

        if replacements.is_empty() {
            break;
        }

        // Apply from the end of the file upward so multi-line replacements do not invalidate the
        // assembly_line values decoded for instructions earlier in this pass.
        replacements.sort_unstable_by(|(left_line, _), (right_line, _)| right_line.cmp(left_line));

        for (line_num, rewrite) in replacements {
            rewrite_util.replace_assembly_line(line_num, rewrite, &assembly_path);
        }

        // Re-run preprocessing so newly inserted scratch assembly receives line labels before the
        // next decode pass.
        rewrite_util.asm_preproc(&assembly_path, &library_files);
        elf_file_prerewrite = rewrite_util.assemble_and_link(&assembly_path, &library_files);
        program = rewrite_util.read_elf(&elf_file_prerewrite, isa);
    }

    // Linked functions and archive members may be adjacent in address space but reside in
    // different source files. Never submit or replace a span across that boundary.
    let mut source_boundaries = HashSet::new();
    for index in 1..program.len() {
        let previous = rewrite_util.source_location(program[index - 1].assembly_line);
        let current = rewrite_util.source_location(program[index].assembly_line);
        if previous.0 != current.0
            || previous.1 >= current.1
            || program[index - 1].mem_addr + program[index - 1].bits.len().div_ceil(8)
                != program[index].mem_addr
        {
            source_boundaries.insert(index);
        }
    }
    let mut program_analysis = match grouping {
        RewriteGrouping::BasicBlocks => {
            ProgramAnalysis::from_program_with_extra_boundaries(program, isa, source_boundaries)
        }
        RewriteGrouping::Instructions(max_len) => {
            ProgramAnalysis::from_program_in_windows(program, isa, max_len, source_boundaries)
        }
    };
    rewrite_util.adjust_analysis(&mut program_analysis);
    program_analysis.compute_liveliness();
    let mut block_replacements = Vec::new();

    for block in program_analysis.program {
        // Static instructions may not be included in GreenThumb block rewrites. Unsupported
        // scratch-rewriteable static instructions should already have been expanded above.
        if block
            .instructions
            .iter()
            .any(|instr| instr.static_instruction)
        {
            // If all is correct, this block should be of length 1
            assert_eq!(block.instructions.len(), 1);

            // The block should also not need a rewrite
            assert!(
                block
                    .instructions
                    .iter()
                    .all(|instr| candidate.supports_instruction(instr)),
                "unsupported immutable instruction {} / {} at {:#x}, source {:?}",
                block.instructions[0].name,
                block.instructions[0].form.name,
                block.instructions[0].mem_addr,
                rewrite_util.source_location(block.instructions[0].assembly_line)
            );

            continue;
        }

        let needs_rewrite = block
            .instructions
            .iter()
            .any(|instr| !candidate.supports_instruction(instr));

        if !needs_rewrite {
            continue;
        }

        let case_dir = rewrite_util
            .workdir()
            .join(format!("block_{}", block.start_instruction_idx));
        let input_s = case_dir.join("input.s");
        let info = case_dir.join("input.s.info");
        let restrict = case_dir.join("restrict.rkt");
        let output_dir = case_dir.join("out");

        fs::create_dir_all(&case_dir)
            .unwrap_or_else(|err| panic!("failed to create rewrite case dir {case_dir:?}: {err}"));

        let block_asm = block
            .instructions
            .iter()
            .map(|instr| rewrite_util.source_line(instr.assembly_line))
            .collect::<Vec<_>>()
            .join("\n");

        fs::write(&input_s, format!("{block_asm}\n")).unwrap_or_else(|e| panic!("{e}"));

        rewrite_util.write_live_out_info(&block.live_out_regs, &info);

        let restrictions = GreenthumbRestrictionSet::from_candidate(
            isa,
            &candidate,
            &GreenthumbRestrictionOptions {
                exclude_branches: true,
                ..Default::default()
            },
        );
        fs::write(&restrict, restrictions.to_racket_default_deny())
            .unwrap_or_else(|err| panic!("failed to write restriction file {restrict:?}: {err}"));
        let search_size = block
            .instructions
            .len()
            .saturating_mul(2)
            .clamp(2, GREENTHUMB_CANDIDATE_SIZE);
        let origin = rewrite_util.source_location(block.instructions[0].assembly_line);
        let rewrite_path =
            run_greenthumb(isa, &input_s, &restrict, &output_dir, search_size, &origin);
        let rewrite = fs::read_to_string(&rewrite_path)
            .unwrap_or_else(|err| panic!("failed to read rewrite {rewrite_path:?}: {err}"));
        rewrite_util
            .validate_rewrite(&rewrite)
            .unwrap_or_else(|reason| {
                panic!(
                    "GreenThumb rewrite at {}:{} cannot assemble for the target: {reason}",
                    origin.0.display(),
                    origin.1 + 1
                )
            });

        block_replacements.push((block, rewrite));
    }

    block_replacements.sort_by(|(left, _), (right, _)| {
        let left = rewrite_util.source_location(left.instructions[0].assembly_line);
        let right = rewrite_util.source_location(right.instructions[0].assembly_line);
        left.0.cmp(&right.0).then_with(|| right.1.cmp(&left.1))
    });
    for (block, rewrite) in block_replacements {
        rewrite_util.replace_assembly(&block, rewrite, &assembly_path);
    }

    rewrite_util.assembly_postprocess(&assembly_path);
    rewrite_util.asm_preproc(&assembly_path, &library_files);
    let final_elf = rewrite_util.assemble_and_link(&assembly_path, &library_files);
    for instruction in rewrite_util.read_elf(&final_elf, isa) {
        assert!(
            candidate.supports_instruction(&instruction),
            "final ELF contains excluded instruction {} / {} at {:#x}, source {:?}",
            instruction.name,
            instruction.form.name,
            instruction.mem_addr,
            rewrite_util.source_location(instruction.assembly_line)
        );
    }
    let final_binary_size = rewrite_util.linked_image_size(&final_elf);
    let change = i128::from(final_binary_size) - i128::from(original_binary_size);
    let percent = if original_binary_size == 0 {
        0.0
    } else {
        change as f64 * 100.0 / original_binary_size as f64
    };
    println!(
        "Linked binary size (text+data): {original_binary_size} -> {final_binary_size} bytes ({change:+} bytes, {percent:+.2}%)"
    );
    final_elf
}

pub fn run_greenthumb(
    isa: &ISA,
    input_s: &PathBuf,
    restrict: &PathBuf,
    output_dir: &PathBuf,
    search_size: usize,
    origin: &(PathBuf, usize),
) -> PathBuf {
    if output_dir.exists() {
        fs::remove_dir_all(output_dir).unwrap_or_else(|err| {
            panic!("failed to clear prior GreenThumb output dir {output_dir:?}: {err}")
        });
    }
    fs::create_dir_all(output_dir).unwrap_or_else(|err| {
        panic!("failed to create GreenThumb output dir {output_dir:?}: {err}")
    });

    let input_s = input_s
        .canonicalize()
        .unwrap_or_else(|err| panic!("failed to resolve GreenThumb input {input_s:?}: {err}"));
    let restrict = restrict.canonicalize().unwrap_or_else(|err| {
        panic!("failed to resolve GreenThumb restriction file {restrict:?}: {err}")
    });
    let output_dir = output_dir.canonicalize().unwrap_or_else(|err| {
        panic!("failed to resolve GreenThumb output dir {output_dir:?}: {err}")
    });

    // GreenThumb stat% derives its metadata directory by splitting a path on "/";
    // an absolute path loses the root component. Supply a path relative to our cwd.
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut greenthumb_output = PathBuf::new();
    for _ in manifest_dir
        .components()
        .filter(|part| matches!(part, Component::Normal(_)))
    {
        greenthumb_output.push("..");
    }
    greenthumb_output.push(output_dir.strip_prefix("/").expect("absolute output dir"));

    let stack_direction = match isa.sp.direction {
        StackDirection::Upwards => "upwards",
        StackDirection::Downwards => "downwards",
    };

    let output = Command::new("racket")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("PATH", greenthumb_path())
        .arg("greenthumb/arm/optimize.rkt")
        .arg(GREENTHUMB_SEARCH_MODE_FLAG)
        .arg(GREENTHUMB_REWRITE_MODE_FLAG)
        .arg("--solver")
        .arg("z3")
        .arg("-c")
        .arg(GREENTHUMB_CORES.to_string())
        .arg("-t")
        .arg(GREENTHUMB_TIMEOUT_SECONDS.to_string())
        .arg("-n")
        .arg(search_size.to_string())
        .arg("-d")
        .arg(&greenthumb_output)
        .arg("--restrict")
        .arg(&restrict)
        .arg("--stack-pointer-reg")
        .arg(isa.sp.register.identifier.to_string())
        .arg("--stack-scratch-size")
        .arg(isa.sp.stack_size.to_string())
        .arg("--stack-direction")
        .arg(stack_direction)
        .arg("--min-scratch-regs")
        .arg(GREENTHUMB_MIN_SCRATCH_REGS.to_string())
        .arg("--performance-cost-syn")
        .arg(GREENTHUMB_PERFORMANCE_COST_SYN.to_string())
        .arg("--performance-cost-opt")
        .arg(GREENTHUMB_PERFORMANCE_COST_OPT.to_string())
        .arg(&input_s)
        .output()
        .unwrap_or_else(|err| panic!("failed to run GreenThumb optimizer: {err}"));

    if !output.status.success() {
        panic!(
            "GreenThumb optimizer failed for {}:{} with status {}\nstdout:\n{}\nstderr:\n{}",
            origin.0.display(),
            origin.1 + 1,
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    let best_s = output_dir.join("best.s");
    if !best_s.exists() {
        panic!(
            "GreenThumb optimizer completed for {}:{} but did not produce {best_s:?}\nstdout:\n{}\nstderr:\n{}",
            origin.0.display(),
            origin.1 + 1,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // `optimize.rkt` writes `best.s` after optimization returns, so the file alone only proves that
    // GreenThumb produced some printable program. `stat.rkt` writes `best.info` from
    // `update-best-correct`, which is the point where the search has identified a correct candidate.
    // For program rewriting we require that stronger signal; replacing assembly with fallback output
    // would silently leave an invalid block in place under the restricted ISA.
    let proof_files: Vec<_> = fs::read_dir(&output_dir)
        .unwrap_or_else(|err| panic!("failed to list GreenThumb output {output_dir:?}: {err}"))
        .map(|entry| entry.expect("GreenThumb output entry").path())
        .filter(|path| path.is_dir())
        .map(|path| path.join("best.info"))
        .filter(|path| path.is_file())
        .collect();
    assert!(
        !proof_files.is_empty(),
        "GreenThumb produced {best_s:?} for {}:{}, but no worker wrote best.info; no proven rewrite was found\nstdout:\n{}\nstderr:\n{}",
        origin.0.display(),
        origin.1 + 1,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let best_info = &proof_files[0];
    let best_info_contents = fs::read_to_string(best_info)
        .unwrap_or_else(|err| panic!("failed to read GreenThumb proof {best_info:?}: {err}"));

    let mut lines = best_info_contents.lines();
    let cost = lines.next().and_then(|line| line.parse::<u64>().ok());
    let len = lines.next().and_then(|line| line.parse::<u64>().ok());
    if cost.is_none() || len.is_none() {
        panic!(
            "GreenThumb rewrite metadata in {best_info:?} was malformed: {best_info_contents:?}"
        );
    }

    best_s
}

fn greenthumb_path() -> OsString {
    let mut paths = Vec::new();
    if let Some(home) = env::var_os("HOME") {
        paths.push(PathBuf::from(home).join("racket/bin"));
    }
    if let Some(existing) = env::var_os("PATH") {
        paths.extend(env::split_paths(&existing));
    }
    env::join_paths(paths).expect("failed to construct PATH for GreenThumb")
}

pub struct LabelAllocator {
    prefix: String,
    next: usize,
}

impl LabelAllocator {
    pub fn new(prefix: impl Into<String>) -> Self {
        Self {
            prefix: prefix.into(),
            next: 0,
        }
    }

    pub fn fresh(&mut self, hint: &str) -> String {
        let label = format!(".L{}_{}_{}", self.prefix, hint, self.next);
        self.next += 1;
        label
    }
}
