use std::{collections::HashSet, fs, path::PathBuf, process::Command, time::Instant};

use colored::Colorize;
use rayon::prelude::*;

use crate::{
    constants::{
        REWRITE_CANDIDATE_SIZE, REWRITE_MAX_SPILLED_REGS, REWRITE_MIN_SCRATCH_REGS,
        REWRITE_NO_SPILL_RETRY_TIMEOUT_SECONDS, REWRITE_TIMEOUT_SECONDS, THREAD_COUNT,
    },
    isa_optimization::ISACandidate,
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA},
    program_analysis::{BasicBlock, ProgramAnalysis},
    rewrite_metrics::{
        AttemptReport, AttemptStage, CacheUsage, RewriteReport, RunReport, WindowReport,
        read_report, write_report,
    },
    rewrite_templates::RewriteTemplates,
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

    /// Write live-out register info in the format which STOKE is expecting (ISA specific)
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
    /// contain valid assembly syntax outputted by STOKE.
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

    /// Plans for borrowing live-through registers without changing the block's operands.
    /// Each plan must preserve flags, restore SP and the borrowed registers, and keep
    /// its save slots outside the optimizer's SP-relative scratch area.
    fn scratch_spill_plans(&self, _block: &BasicBlock, _isa: &ISA) -> Vec<ScratchSpillPlan> {
        Vec::new()
    }

    /// Decode standalone assembly to check replacements against the candidate.
    fn decode_rewrite(
        &self,
        _rewrite: &str,
        _isa: &ISA,
    ) -> Result<Vec<DecodedInstruction>, String> {
        Err("standalone rewrite decoding is unavailable".into())
    }

    /// Opt in only when register-parametric ARM assembly and fresh proof are supported.
    fn supports_rewrite_templates(&self) -> bool {
        false
    }

    /// ISA-specific search adapter. None means no verified replacement.
    fn synthesize(
        &self,
        _input: &PathBuf,
        _info: &PathBuf,
        _isa: &ISA,
        _candidate: &ISACandidate,
        _output: &PathBuf,
        _seconds: u32,
    ) -> Result<Option<String>, String> {
        Ok(None)
    }

    /// Prove a learned recipe in this concrete source, liveness, and stack context.
    fn prove_rewrite(
        &self,
        _input: &PathBuf,
        _replacement: &str,
        _info: &PathBuf,
        _isa: &ISA,
        _dir: &PathBuf,
        _stack_scratch: bool,
    ) -> Result<bool, String> {
        Ok(false)
    }

    /// Reads every linked executable instruction, including pulled-in library code.
    fn read_elf(&self, elf_file: &PathBuf, isa: &ISA) -> Vec<DecodedInstruction>;
}

#[derive(Debug, Clone)]
pub struct ScratchSpillPlan {
    pub registers: Vec<ArchitecturalRegister>,
    /// Total unused GPRs after spilling, including registers already dead.
    pub scratch_register_count: u32,
    pub prologue: Vec<String>,
    pub epilogue: Vec<String>,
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
pub fn rewrite_program<'a, T: ProgramRewriteUtil + Sync>(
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
            report_rewrite_success(&rewrite_util.source_location(line_num), "Scratch");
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
    let mut rewrite_blocks = Vec::new();

    for block in &program_analysis.program {
        // Static instructions may not be included in STOKE block rewrites. Unsupported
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

        rewrite_blocks.push(block);
    }

    let cache_file = rewrite_util.workdir().join("stoke_templates.json");
    let templates = RewriteTemplates::open(cache_file.clone());
    eprintln!(
        "Rewrite cache: loaded_templates={} file={}",
        templates.len(),
        cache_file.display()
    );
    // All workers read the same immutable source and liveness snapshot. A completed job,
    // including a job that splits, stages exactly one replacement for its original window.
    let started = Instant::now();
    let results = run_rewrite_jobs(&rewrite_blocks, *THREAD_COUNT as usize, |block| {
        let rewrite = rewrite_block_or_instructions(
            &rewrite_util,
            isa,
            &candidate,
            block,
            &mut |part, case_dir, size| {
                search_rewrite_block(
                    &rewrite_util,
                    isa,
                    &candidate,
                    part,
                    case_dir,
                    size,
                    &templates,
                    part.instructions.len() != block.instructions.len(),
                )
            },
        )?;
        Ok(rewrite)
    });
    let reports = rewrite_blocks
        .iter()
        .filter_map(|block| {
            read_report::<RewriteReport>(&rewrite_util.workdir().join(format!(
                "block_{}/rewrite_metrics.json",
                block.start_instruction_idx
            )))
        })
        .collect();
    let metrics = RunReport::new(reports, started.elapsed().as_millis() as u64);
    write_report(
        &rewrite_util.workdir().join("rewrite_metrics.json"),
        &metrics,
    );
    eprintln!("{}", metrics.summary_line());
    let mut block_replacements = results.unwrap_or_else(|err| panic!("{}", err.message));

    block_replacements.sort_by(|(left, _), (right, _)| {
        let left = rewrite_util.source_location(left.instructions[0].assembly_line);
        let right = rewrite_util.source_location(right.instructions[0].assembly_line);
        left.0.cmp(&right.0).then_with(|| right.1.cmp(&left.1))
    });
    for (block, rewrite) in block_replacements {
        rewrite_util.replace_assembly(block, rewrite, &assembly_path);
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

// Completion order never affects ownership of source windows. Wait for the complete
// batch before returning any edits, even if one job fails while others are splitting.
fn run_rewrite_jobs<'a>(
    blocks: &[&'a BasicBlock],
    workers: usize,
    run: impl Fn(&BasicBlock) -> Result<String, SearchFailure> + Sync,
) -> Result<Vec<(&'a BasicBlock, String)>, SearchFailure> {
    if blocks.is_empty() {
        return Ok(Vec::new());
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(workers.max(1).min(blocks.len()))
        .build()
        .map_err(|err| SearchFailure::from(err.to_string()))?;
    let results = pool.install(|| {
        blocks
            .par_iter()
            .map(|&block| run(block).map(|rewrite| (block, rewrite)))
            .collect::<Vec<_>>()
    });
    results.into_iter().collect()
}

/// Exhaust ordinary retries before isolating each unsupported instruction. Seed the split
/// window with its globally computed live-outs, including successor and calling-convention needs.
fn rewrite_block_or_instructions<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    block: &BasicBlock,
    search: &mut impl FnMut(&BasicBlock, &PathBuf, usize) -> Result<String, SearchFailure>,
) -> Result<String, SearchFailure> {
    let started = Instant::now();
    let case_dir = util
        .workdir()
        .join(format!("block_{}", block.start_instruction_idx));
    fs::create_dir_all(&case_dir)?;
    let old_report = case_dir.join("rewrite_metrics.json");
    if old_report.exists() {
        fs::remove_file(old_report)?;
    }
    let mut split = false;
    let mut searched_dirs = Vec::new();
    let origin = util.source_location(block.instructions[0].assembly_line);
    let result = rewrite_block_or_instructions_inner(
        util,
        isa,
        candidate,
        block,
        &mut |part, dir, size| {
            let metrics = dir.join("search_metrics.json");
            if metrics.exists() {
                fs::remove_file(metrics)?;
            }
            searched_dirs.push(dir.clone());
            search(part, dir, size)
        },
        &mut split,
    )
    .and_then(|rewrite| {
        util.validate_rewrite(&rewrite).map_err(|reason| {
            SearchFailure::from(format!(
                "STOKE rewrite at {}:{} cannot assemble for the target: {reason}",
                origin.0.display(),
                origin.1 + 1,
            ))
        })?;
        Ok(rewrite)
    });
    let windows: Vec<WindowReport> = searched_dirs
        .iter()
        .filter_map(|dir| read_report(&dir.join("search_metrics.json")))
        .collect();
    let report = RewriteReport {
        instruction_index: block.start_instruction_idx,
        source_file: origin.0,
        source_line: origin.1 + 1,
        input_instructions: block.instructions.len(),
        succeeded: result.is_ok(),
        cache_used: result.is_ok() && windows.iter().any(|window| window.cache_used),
        split,
        isolated_instructions: if split {
            block
                .instructions
                .iter()
                .filter(|instruction| !candidate.supports_instruction(instruction))
                .count()
        } else {
            0
        },
        elapsed_ms: started.elapsed().as_millis() as u64,
        windows,
    };
    write_report(&case_dir.join("rewrite_metrics.json"), &report);
    if report.succeeded {
        eprintln!("{}", report.success_line().cyan());
    }
    result
}

fn rewrite_block_or_instructions_inner<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    block: &BasicBlock,
    search: &mut impl FnMut(&BasicBlock, &PathBuf, usize) -> Result<String, SearchFailure>,
    split: &mut bool,
) -> Result<String, SearchFailure> {
    let case_dir = util
        .workdir()
        .join(format!("block_{}", block.start_instruction_idx));
    let size = block
        .instructions
        .len()
        .saturating_mul(2)
        .clamp(2, REWRITE_CANDIDATE_SIZE);
    let failure = match search(block, &case_dir, size) {
        Ok(rewrite) => return Ok(rewrite),
        Err(failure) if failure.retry_with_spills && block.instructions.len() > 1 => failure,
        Err(failure) => return Err(failure),
    };

    let origin = util.source_location(block.instructions[0].assembly_line);
    *split = true;
    eprintln!(
        "STOKE exhausted block retries at {}:{}; retrying each unsupported instruction separately.",
        origin.0.display(),
        origin.1 + 1
    );
    // The parent window has no immutable instructions or control-flow boundaries. Propagating
    // its global live-out set through the split instructions gives the internal boundaries the
    // full program context, without building and solving another whole-program singleton CFG.
    let mut singletons =
        ProgramAnalysis::from_program_split_every_instruction(block.instructions.clone(), isa);
    singletons
        .program
        .last_mut()
        .expect("nonempty rewrite window")
        .live_out_regs
        .extend(block.live_out_regs.iter().copied());
    singletons.compute_liveliness();
    let split_dir = case_dir.join("split_retry");
    if split_dir.exists() {
        fs::remove_dir_all(&split_dir)?;
    }
    fs::create_dir_all(&split_dir)?;
    let mut pieces = Vec::new();
    for singleton in &mut singletons.program {
        singleton.start_instruction_idx += block.start_instruction_idx;
        let index = singleton.start_instruction_idx;
        let instruction = &singleton.instructions[0];
        if candidate.supports_instruction(instruction) {
            pieces.push(util.source_line(instruction.assembly_line));
            continue;
        }
        let dir = split_dir.join(format!("instruction_{index}"));
        // Inherit the parent window's normal search length instead of starting every isolated
        // instruction with the maximum random program length. Splitting does not recurse.
        let rewrite = search(singleton, &dir, size).map_err(|err| {
            let origin = util.source_location(instruction.assembly_line);
            SearchFailure {
                retry_with_spills: err.retry_with_spills,
                message: format!(
                    "{}\nInstruction fallback failed at {}:{} (instruction {index}).\n{}",
                    failure.message,
                    origin.0.display(),
                    origin.1 + 1,
                    err.message
                ),
            }
        })?;
        pieces.push(rewrite);
    }
    let rewrite = format!("{}\n", pieces.join("\n"));
    ensure_candidate_supported(util, isa, candidate, &rewrite)?;
    // Only stage a complete replacement. A failed later singleton must never leave a partial
    // replacement in the source assembly; the caller applies all staged blocks together.
    fs::write(split_dir.join("wrapped.s"), &rewrite)?;
    Ok(rewrite)
}

fn search_rewrite_block<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    block: &BasicBlock,
    case_dir: &PathBuf,
    search_size: usize,
    templates: &RewriteTemplates,
    isolated: bool,
) -> Result<String, SearchFailure> {
    let started = Instant::now();
    fs::create_dir_all(case_dir)?;
    let input = case_dir.join("input.s");
    let assembly = block
        .instructions
        .iter()
        .map(|instruction| util.source_line(instruction.assembly_line))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&input, format!("{assembly}\n"))?;
    util.write_live_out_info(&block.live_out_regs, &case_dir.join("input.s.info"));
    let origin = util.source_location(block.instructions[0].assembly_line);
    let mut attempts = Vec::new();
    let result = rewrite_with_scratch_spills(
        util,
        isa,
        candidate,
        block,
        &input,
        &case_dir.join("out"),
        search_size,
        &origin,
        &mut |input, output, size, resources| {
            let started = Instant::now();
            let mut cache = CacheUsage::default();
            let result = cached_search(
                util,
                isa,
                candidate,
                templates,
                input,
                output,
                size,
                resources,
                &origin,
                &mut cache,
                &mut |input, output, size, resources| {
                    search_assembly(util, isa, candidate, input, output, size, resources)
                },
            );
            let report = AttemptReport {
                number: attempts.len() + 1,
                stage: resources.stage,
                saved_registers: resources.saved_registers,
                timeout_seconds: resources.timeout_seconds,
                candidate_size: size,
                minimum_scratch_registers: resources.min_scratch_regs,
                elapsed_ms: started.elapsed().as_millis() as u64,
                succeeded: result.is_ok(),
                error: result
                    .as_ref()
                    .err()
                    .map(|err| err.message.lines().next().unwrap_or("").to_string()),
                input: input.clone(),
                output: output.clone(),
                cache,
            };
            fs::create_dir_all(output)?;
            write_report(&output.join("attempt_metrics.json"), &report);
            attempts.push(report);
            result
        },
    )
    .and_then(|rewrite| {
        if isolated {
            util.validate_rewrite(&rewrite)?;
        }
        Ok(rewrite)
    });
    let (selected_attempt, cache_used) =
        WindowReport::selected_cache_use(&attempts, result.is_ok());
    let report = WindowReport {
        instruction_index: block.start_instruction_idx,
        source_file: origin.0,
        source_line: origin.1 + 1,
        input_instructions: block.instructions.len(),
        succeeded: result.is_ok(),
        selected_attempt,
        cache_used,
        elapsed_ms: started.elapsed().as_millis() as u64,
        attempts,
    };
    write_report(&case_dir.join("search_metrics.json"), &report);
    if isolated && report.succeeded {
        eprintln!("{}", report.isolated_success_line().cyan());
    }
    result
}

fn cached_search<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    templates: &RewriteTemplates,
    input: &PathBuf,
    output: &PathBuf,
    size: usize,
    resources: SearchResources,
    origin: &(PathBuf, usize),
    usage: &mut CacheUsage,
    search: &mut impl FnMut(
        &PathBuf,
        &PathBuf,
        usize,
        SearchResources,
    ) -> Result<PathBuf, SearchFailure>,
) -> Result<PathBuf, SearchFailure> {
    if !util.supports_rewrite_templates() {
        usage.searches += 1;
        return search(input, output, size, resources);
    }
    usage.lookups += 1;
    let source = fs::read_to_string(input)?;
    let info = input.with_extension("s.info");
    let live_gprs = fs::read_to_string(&info)?
        .trim()
        .split(',')
        .filter_map(|token| token.trim().parse::<u8>().ok())
        .collect();
    for (index, replacement) in templates
        .instantiate(&source, &live_gprs)
        .iter()
        .enumerate()
    {
        usage.candidates += 1;
        // A different register binding can violate encoding restrictions; a different
        // live-out set can invalidate a previous proof. Check both on every hit.
        if ensure_candidate_supported(util, isa, candidate, replacement).is_err() {
            usage.isa_rejections += 1;
            continue;
        }
        let dir = output
            .with_extension("template_checks")
            .join(index.to_string());
        usage.proof_checks += 1;
        match util.prove_rewrite(
            input,
            replacement,
            &info,
            isa,
            &dir,
            resources.allow_stack_scratch,
        ) {
            Ok(true) => {
                if output.exists() {
                    fs::remove_dir_all(output)?;
                }
                fs::create_dir_all(output)?;
                let best = output.join("best.s");
                fs::write(&best, replacement)?;
                fs::write(
                    output.join("cache_hit.txt"),
                    format!("Fresh proof: {}\n", dir.display()),
                )?;
                usage.hits += 1;
                return Ok(best);
            }
            Ok(false) => usage.proof_rejections += 1,
            Err(reason) => {
                usage.proof_errors += 1;
                eprintln!(
                    "Cached rewrite proof unavailable at {}:{}: {reason}; continuing search.",
                    origin.0.display(),
                    origin.1 + 1
                );
            }
        }
    }
    usage.searches += 1;
    let best = search(input, output, size, resources)?;
    // Learn only after the assembled words pass the fresh proof.
    let replacement = fs::read_to_string(&best)?;
    if let Err(reason) = templates.learn(&source, &replacement, output.clone()) {
        eprintln!("Could not persist learned rewrite template: {reason}");
    }
    Ok(best)
}

#[derive(Debug)]
struct SearchFailure {
    retry_with_spills: bool,
    message: String,
}

impl From<String> for SearchFailure {
    fn from(message: String) -> Self {
        Self {
            retry_with_spills: false,
            message,
        }
    }
}

impl From<std::io::Error> for SearchFailure {
    fn from(error: std::io::Error) -> Self {
        error.to_string().into()
    }
}

#[derive(Clone, Copy)]
struct SearchResources {
    min_scratch_regs: u32,
    allow_stack_scratch: bool,
    timeout_seconds: u32,
    stage: AttemptStage,
    saved_registers: usize,
}

impl Default for SearchResources {
    fn default() -> Self {
        Self {
            min_scratch_regs: REWRITE_MIN_SCRATCH_REGS,
            allow_stack_scratch: true,
            timeout_seconds: REWRITE_TIMEOUT_SECONDS,
            stage: AttemptStage::Initial,
            saved_registers: 0,
        }
    }
}

// A solver timeout or unsuccessful walk is a miss, never a proof. Preserve the
// existing split and spill machinery so each retry has its own live-out set.
fn search_assembly<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    input: &PathBuf,
    output: &PathBuf,
    _size: usize,
    resources: SearchResources,
) -> Result<PathBuf, SearchFailure> {
    fs::create_dir_all(output)?;
    let info = input.with_extension("s.info");
    let text = util
        .synthesize(
            input,
            &info,
            isa,
            candidate,
            output,
            resources.timeout_seconds,
        )?
        .ok_or_else(|| SearchFailure {
            retry_with_spills: true,
            message: "STOKE found no verified replacement".into(),
        })?;
    ensure_candidate_supported(util, isa, candidate, &text)?;
    // Re-decode what will actually be assembled. A disassembly alias or
    // assembler substitution must not invalidate the proof of the raw words.
    if !util.prove_rewrite(input, &text, &info, isa, &output.join("proof"), false)? {
        return Err(String::from("assembled STOKE output failed verification").into());
    }
    let best = output.join("best.s");
    fs::write(&best, text)?;
    Ok(best)
}

fn reports_scratch_shortage(message: &str) -> bool {
    message.contains("compressed machine config has only")
        || message.contains("scratch register(s), but only")
}

/// Give search failures without a reported register shortage a longer fresh
/// attempt before borrowing progressively more registers. Other errors stay fatal.
fn rewrite_with_scratch_spills<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    block: &BasicBlock,
    input: &PathBuf,
    output: &PathBuf,
    search_size: usize,
    origin: &(PathBuf, usize),
    run: &mut impl FnMut(&PathBuf, &PathBuf, usize, SearchResources) -> Result<PathBuf, SearchFailure>,
) -> Result<String, SearchFailure> {
    let failure = match run(input, output, search_size, SearchResources::default()) {
        Ok(path) => return fs::read_to_string(path).map_err(SearchFailure::from),
        Err(failure) if failure.retry_with_spills => failure,
        Err(failure) => return Err(failure),
    };
    let mut last_failure = failure.message;
    if !reports_scratch_shortage(&last_failure) {
        eprintln!(
            "STOKE found no rewrite at {}:{} without reporting a scratch-register shortage; retrying without spills for {} seconds.",
            origin.0.display(),
            origin.1 + 1,
            REWRITE_NO_SPILL_RETRY_TIMEOUT_SECONDS
        );
        // A separate output directory preserves the first attempt's logs and
        // starts a fresh search with the original input and live-out constraints.
        let retry_output = input
            .parent()
            .expect("rewrite case directory")
            .join("no_spill_retry");
        match run(
            input,
            &retry_output,
            search_size,
            SearchResources {
                timeout_seconds: REWRITE_NO_SPILL_RETRY_TIMEOUT_SECONDS,
                stage: AttemptStage::LongerNoSpill,
                ..Default::default()
            },
        ) {
            Ok(path) => return fs::read_to_string(path).map_err(SearchFailure::from),
            Err(failure) if failure.retry_with_spills => last_failure = failure.message,
            Err(failure) => return Err(failure),
        }
    }
    let plans = util
        .scratch_spill_plans(block, isa)
        .into_iter()
        .filter(|plan| plan.registers.len() <= REWRITE_MAX_SPILLED_REGS)
        .collect::<Vec<_>>();
    if plans.is_empty() {
        return Err(SearchFailure {
            retry_with_spills: true,
            message: format!(
                "{last_failure}\nNo safe scratch-register spill plan is available within the {REWRITE_MAX_SPILLED_REGS}-register spill limit."
            ),
        });
    }
    for (index, plan) in plans.iter().enumerate() {
        eprintln!(
            "STOKE found no rewrite at {}:{}; retrying with {} stack-saved scratch register(s).",
            origin.0.display(),
            origin.1 + 1,
            plan.registers.len()
        );
        let case_dir = input
            .parent()
            .expect("rewrite case directory")
            .join(format!("spill_retry_{}", index + 1));
        fs::create_dir_all(&case_dir).map_err(|err| err.to_string())?;
        let retry_input = case_dir.join("input.s");
        fs::copy(input, &retry_input).map_err(|err| err.to_string())?;
        let mut live_out = block.live_out_regs.clone();
        for register in &plan.registers {
            live_out.remove(register);
        }
        // SP must survive even if the original block had no later use of it:
        // the epilogue still needs the frame base.
        live_out.insert(isa.sp.register);
        util.write_live_out_info(&live_out, &case_dir.join("input.s.info"));
        let path = match run(
            &retry_input,
            &case_dir.join("out"),
            search_size,
            SearchResources {
                min_scratch_regs: plan.scratch_register_count,
                stage: AttemptStage::Spill,
                saved_registers: plan.registers.len(),
                ..Default::default()
            },
        ) {
            Ok(path) => path,
            Err(failure) if failure.retry_with_spills => {
                last_failure = failure.message;
                continue;
            }
            Err(failure) => return Err(failure),
        };
        let inner = fs::read_to_string(path).map_err(SearchFailure::from)?;
        let prologue = match legalize_spill_sequence(
            util,
            isa,
            candidate,
            &plan.prologue,
            &case_dir.join("save"),
            run,
        ) {
            Ok(sequence) => sequence,
            Err(failure) if failure.retry_with_spills => {
                last_failure = failure.message;
                continue;
            }
            Err(failure) => return Err(failure),
        };
        let epilogue = match legalize_spill_sequence(
            util,
            isa,
            candidate,
            &plan.epilogue,
            &case_dir.join("restore"),
            run,
        ) {
            Ok(sequence) => sequence,
            Err(failure) if failure.retry_with_spills => {
                last_failure = failure.message;
                continue;
            }
            Err(failure) => return Err(failure),
        };
        let rewrite = format!("{prologue}\n{inner}\n{epilogue}\n");
        ensure_candidate_supported(util, isa, candidate, &rewrite)?;
        fs::write(case_dir.join("wrapped.s"), &rewrite).map_err(|err| err.to_string())?;
        return Ok(rewrite);
    }
    Err(SearchFailure {
        retry_with_spills: true,
        message: format!(
            "{last_failure}\nSTOKE exhausted the safe scratch-register spill retries (limit: {REWRITE_MAX_SPILLED_REGS} saved registers)."
        ),
    })
}

fn ensure_candidate_supported<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    assembly: &str,
) -> Result<(), String> {
    for instruction in util.decode_rewrite(assembly, isa)? {
        if !candidate.supports_instruction(&instruction) {
            return Err(format!(
                "rewrite contains excluded instruction {} / {}",
                instruction.name, instruction.form.name
            ));
        }
    }
    Ok(())
}

fn legalize_spill_sequence<T: ProgramRewriteUtil>(
    util: &T,
    isa: &ISA,
    candidate: &ISACandidate,
    sequence: &[String],
    case_dir: &PathBuf,
    run: &mut impl FnMut(&PathBuf, &PathBuf, usize, SearchResources) -> Result<PathBuf, SearchFailure>,
) -> Result<String, SearchFailure> {
    let mut legalized = Vec::new();
    for (index, instruction) in sequence.iter().enumerate() {
        if ensure_candidate_supported(util, isa, candidate, instruction).is_ok() {
            legalized.push(instruction.clone());
            continue;
        }
        // Legalize restricted scalar saves/restores using the same search and
        // proof requirement as normal rewrites. Preserve every register, NZCV,
        // and memory; never recursively borrow another register here. Disable
        // candidate-only stack writes too: a pure SP adjustment must remain
        // pure, rather than using a writeback store as a substitute.
        let dir = case_dir.join(index.to_string());
        fs::create_dir_all(&dir).map_err(|err| err.to_string())?;
        let input = dir.join("input.s");
        fs::write(&input, format!("{instruction}\n")).map_err(|err| err.to_string())?;
        let info = dir.join("input.s.info");
        util.write_live_out_info(&isa.registers.iter().copied().collect(), &info);
        let live = fs::read_to_string(&info).map_err(|err| err.to_string())?;
        fs::write(&info, format!("{},memory\n", live.trim())).map_err(|err| err.to_string())?;
        // A scalar spill instruction usually needs only a short expansion.
        // Starting with twelve random instructions makes all-register-live
        // SP adjustments needlessly hard to synthesize. Keep the full budget
        // available, but increase the search length only after a failed search.
        let mut last_failure = None;
        for size in (2..=REWRITE_CANDIDATE_SIZE).step_by(2) {
            eprintln!(
                "Legalizing spill instruction `{instruction}` with up to {size} instructions."
            );
            let path = match run(
                &input,
                &dir.join(format!("out_{size}")),
                size,
                SearchResources {
                    min_scratch_regs: 0,
                    allow_stack_scratch: false,
                    stage: AttemptStage::SpillLegalization,
                    ..Default::default()
                },
            ) {
                Ok(path) => path,
                Err(failure) if failure.retry_with_spills => {
                    last_failure = Some(failure);
                    continue;
                }
                Err(failure) => return Err(failure),
            };
            let rewrite = fs::read_to_string(path).map_err(|err| err.to_string())?;
            ensure_candidate_supported(util, isa, candidate, &rewrite)?;
            legalized.push(rewrite);
            last_failure = None;
            break;
        }
        if let Some(failure) = last_failure {
            return Err(failure);
        }
    }
    Ok(legalized.join("\n"))
}

fn report_rewrite_success(origin: &(PathBuf, usize), kind: &str) {
    eprintln!(
        "{}",
        format!(
            "{kind} rewrite succeeded at {}:{}.",
            origin.0.display(),
            origin.1 + 1
        )
        .cyan()
    );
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

#[cfg(test)]
#[path = "program_rewrite_tests.rs"]
mod tests;
