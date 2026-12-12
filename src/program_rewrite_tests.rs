use super::*;
use crate::isa_specification::{InstructionForm, StackPointer};
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

#[allow(dead_code)]
#[path = "../examples/arm32/isa.rs"]
mod arm32;

fn gpr(identifier: u8) -> ArchitecturalRegister {
    ArchitecturalRegister {
        identifier,
        identifier_width: 4,
        width: 32,
    }
}

fn instruction(name: &str) -> DecodedInstruction {
    DecodedInstruction {
        name: name.into(),
        form: InstructionForm::new("base"),
        bits: Vec::new(),
        fields: Vec::new(),
        branch_instruction: None,
        mem_addr: 0,
        static_instruction: false,
        scratch_rewriteable: false,
        assembly_line: 0,
    }
}

struct TestUtil {
    root: PathBuf,
    labels: LabelAllocator,
    plans: Vec<ScratchSpillPlan>,
    source: Vec<(String, DecodedInstruction)>,
    terminal_live_out: Option<HashSet<ArchitecturalRegister>>,
    template_proof: Option<bool>,
    proof_checks: std::sync::Mutex<Vec<String>>,
}

impl ProgramRewriteUtil for TestUtil {
    fn workdir(&self) -> &PathBuf {
        &self.root
    }
    fn label_allocator(&mut self) -> &mut LabelAllocator {
        &mut self.labels
    }
    fn write_live_out_info(&self, registers: &HashSet<ArchitecturalRegister>, path: &PathBuf) {
        let mut ids = registers
            .iter()
            .map(|reg| reg.identifier)
            .collect::<Vec<_>>();
        ids.sort_unstable();
        fs::write(
            path,
            ids.iter().map(u8::to_string).collect::<Vec<_>>().join(","),
        )
        .unwrap();
    }
    fn scratch_spill_plans(&self, _: &BasicBlock, _: &ISA) -> Vec<ScratchSpillPlan> {
        self.plans.clone()
    }
    fn decode_rewrite(&self, assembly: &str, _: &ISA) -> Result<Vec<DecodedInstruction>, String> {
        Ok(assembly
            .lines()
            .filter(|line| !line.trim().is_empty())
            .map(|line| {
                self.source
                    .iter()
                    .find(|(source, _)| source == line)
                    .map(|(_, decoded)| decoded.clone())
                    .unwrap_or_else(|| instruction(line.split_whitespace().next().unwrap()))
            })
            .collect())
    }
    fn adjust_analysis(&self, analysis: &mut ProgramAnalysis<'_>) {
        if let Some(live) = &self.terminal_live_out {
            let last = analysis.program.last_mut().unwrap();
            last.live_out_regs = live.clone();
            last.next_blocks.clear();
        }
    }

    fn supports_rewrite_templates(&self) -> bool {
        self.template_proof.is_some()
    }
    fn prove_rewrite(
        &self,
        _: &PathBuf,
        replacement: &str,
        info: &PathBuf,
        _: &ISA,
        _: &PathBuf,
        _: bool,
    ) -> Result<bool, String> {
        self.proof_checks.lock().unwrap().push(format!(
            "{replacement}|{}",
            fs::read_to_string(info).unwrap()
        ));
        Ok(self.template_proof.unwrap_or(false))
    }
    fn library_files(&self) -> Vec<PathBuf> {
        unimplemented!()
    }
    fn compile_program_to_asm(&self, _: Command) -> PathBuf {
        unimplemented!()
    }
    fn asm_preproc(&mut self, _: &PathBuf, _: &Vec<PathBuf>) {
        unimplemented!()
    }
    fn scratch_replacement(
        &mut self,
        _: &DecodedInstruction,
        _: &ISACandidate,
        _: &HashSet<ArchitecturalRegister>,
    ) -> Option<String> {
        unimplemented!()
    }
    fn replace_assembly(&self, _: &BasicBlock, _: String, _: &PathBuf) {
        unimplemented!()
    }
    fn replace_assembly_line(&self, _: usize, _: String, _: &PathBuf) {
        unimplemented!()
    }
    fn assembly_postprocess(&self, _: &PathBuf) {
        unimplemented!()
    }
    fn assemble_and_link(&self, _: &PathBuf, _: &Vec<PathBuf>) -> PathBuf {
        unimplemented!()
    }
    fn linked_image_size(&self, _: &PathBuf) -> u64 {
        unimplemented!()
    }
    fn source_line(&self, line: usize) -> String {
        self.source[line].0.clone()
    }
    fn source_location(&self, line: usize) -> (PathBuf, usize) {
        (self.root.join("main.s"), line)
    }
    fn read_elf(&self, _: &PathBuf, _: &ISA) -> Vec<DecodedInstruction> {
        unimplemented!()
    }
}

struct Fixture {
    util: TestUtil,
    isa: ISA,
    candidate: ISACandidate,
    block: BasicBlock,
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = env::temp_dir().join(format!(
            "rewrite-spills-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("input.s"), "original\n").unwrap();
        let registers = (0..16)
            .map(gpr)
            .chain((16..20).map(|identifier| ArchitecturalRegister {
                identifier,
                identifier_width: 5,
                width: 1,
            }))
            .collect::<Vec<_>>();
        let block = BasicBlock {
            start_instruction_idx: 0,
            instructions: vec![instruction("original")],
            live_in_regs: HashSet::new(),
            read_regs: HashSet::new(),
            consumed_registers: HashSet::new(),
            live_out_regs: registers
                .iter()
                .copied()
                .filter(|reg| reg.identifier != 13 && reg.identifier != 3)
                .collect(),
            next_blocks: vec![],
        };
        Self {
            util: TestUtil {
                root,
                labels: LabelAllocator::new("test"),
                source: Vec::new(),
                terminal_live_out: None,
                template_proof: None,
                proof_checks: std::sync::Mutex::new(Vec::new()),
                plans: vec![
                    ScratchSpillPlan {
                        registers: vec![gpr(14)],
                        scratch_register_count: 2,
                        prologue: vec!["save".into()],
                        epilogue: vec!["restore".into()],
                    },
                    ScratchSpillPlan {
                        registers: vec![gpr(14), gpr(12)],
                        scratch_register_count: 3,
                        prologue: vec!["save_two".into()],
                        epilogue: vec!["restore_two".into()],
                    },
                ],
            },
            isa: ISA {
                registers,
                instructions: vec![],
                sp: StackPointer {
                    register: gpr(13),
                    stack_size: 32,
                    direction: StackDirection::Downwards,
                },
                pc: gpr(15),
            },
            candidate: ISACandidate {
                valid_field_uses: HashMap::new(),
                active_forms: ["save", "restore", "save_two", "restore_two", "body"]
                    .into_iter()
                    .map(|name| (name.into(), HashSet::from(["base".into()])))
                    .collect(),
            },
            block,
        }
    }

    fn run(
        &self,
        runner: &mut impl FnMut(
            &PathBuf,
            &PathBuf,
            usize,
            GreenthumbResources,
        ) -> Result<PathBuf, GreenthumbFailure>,
    ) -> Result<String, String> {
        rewrite_with_scratch_spills(
            &self.util,
            &self.isa,
            &self.candidate,
            &self.block,
            &self.util.root.join("input.s"),
            &self.util.root.join("out"),
            4,
            &(PathBuf::from("main.s"), 10),
            runner,
        )
        .map_err(|failure| failure.message)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.util.root).unwrap();
    }
}

fn scratch_shortage_failure() -> GreenthumbFailure {
    GreenthumbFailure {
        retry_with_spills: true,
        message: "WARNING: compress-state-space: requested 2 scratch register(s), but only 0 non-PC ARM register(s) are free; continuing with 0.".into(),
    }
}

fn search_failure() -> GreenthumbFailure {
    GreenthumbFailure {
        retry_with_spills: true,
        message: "parallel-driver: no candidate satisfying ARM32 ISA restrictions was found for window 0..2".into(),
    }
}

fn result(output: &PathBuf, text: &str) -> Result<PathBuf, GreenthumbFailure> {
    fs::create_dir_all(output).unwrap();
    let path = output.join("best.s");
    fs::write(&path, text).unwrap();
    Ok(path)
}

#[test]
fn successful_search_does_not_spill() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |_, output, _, _| {
            calls += 1;
            result(output, "body\n")
        })
        .unwrap();
    assert_eq!(calls, 1);
    assert_eq!(rewrite, "body\n");
    assert!(!fixture.util.root.join("spill_retry_1").exists());
}

#[test]
fn search_without_shortage_gets_a_longer_fresh_attempt_before_spilling() {
    let fixture = Fixture::new();
    let original_input = fixture.util.root.join("input.s");
    let info = original_input.with_extension("s.info");
    fs::write(&info, "original live-out constraints\n").unwrap();
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |input, output, size, resources| {
            calls += 1;
            assert_eq!(input, &original_input);
            assert_eq!(size, 4);
            assert_eq!(resources.min_scratch_regs, GREENTHUMB_MIN_SCRATCH_REGS);
            assert!(resources.allow_stack_scratch);
            assert_eq!(
                fs::read_to_string(&info).unwrap(),
                "original live-out constraints\n"
            );
            match calls {
                1 => {
                    assert_eq!(resources.timeout_seconds, 60);
                    assert_eq!(output, &fixture.util.root.join("out"));
                    fs::create_dir_all(output).unwrap();
                    fs::write(output.join("stdout.log"), "initial search log").unwrap();
                    Err(search_failure())
                }
                2 => {
                    assert_eq!(resources.timeout_seconds, 180);
                    assert_eq!(output, &fixture.util.root.join("no_spill_retry"));
                    result(output, "body\n")
                }
                _ => panic!("should succeed before spilling"),
            }
        })
        .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(rewrite, "body\n");
    assert_eq!(
        fs::read_to_string(fixture.util.root.join("out/stdout.log")).unwrap(),
        "initial search log"
    );
    assert!(!fixture.util.root.join("spill_retry_1").exists());
}

#[test]
fn exhausted_longer_search_then_spills_with_the_normal_budget() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |_, output, _, resources| {
            calls += 1;
            assert_eq!(resources.timeout_seconds, if calls == 2 { 180 } else { 60 });
            match calls {
                1 | 2 => Err(search_failure()),
                3 => {
                    assert_eq!(output, &fixture.util.root.join("spill_retry_1/out"));
                    result(output, "body")
                }
                _ => panic!("unexpected search"),
            }
        })
        .unwrap();
    assert_eq!(calls, 3);
    assert!(rewrite.starts_with("save\n"));

    calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(search_failure())
        })
        .unwrap_err();
    assert_eq!(
        calls, 4,
        "one initial search, one longer search, two spill plans"
    );
    assert!(failure.contains("exhausted"));
}

#[test]
fn longer_search_is_attempted_even_without_a_safe_spill_plan() {
    let mut fixture = Fixture::new();
    fixture.util.plans.clear();
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(search_failure())
        })
        .unwrap_err();
    assert_eq!(calls, 2);
    assert!(failure.contains("No safe scratch-register spill plan"));
}

#[test]
fn fatal_error_in_longer_search_does_not_trigger_spills() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            match calls {
                1 => Err(search_failure()),
                2 => Err(GreenthumbFailure {
                    retry_with_spills: false,
                    message: "parser error".into(),
                }),
                _ => panic!("fatal errors must stop the retries"),
            }
        })
        .unwrap_err();
    assert_eq!(calls, 2);
    assert_eq!(failure, "parser error");
}

#[test]
fn failed_search_retries_with_only_borrowed_registers_relaxed_and_sp_live() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |input, output, size, resources| {
            calls += 1;
            assert_eq!(size, 4);
            assert_eq!(resources.timeout_seconds, 60);
            if calls == 1 {
                return Err(scratch_shortage_failure());
            }
            assert_eq!(fs::read_to_string(input).unwrap(), "original\n");
            let info = fs::read_to_string(input.with_extension("s.info")).unwrap();
            let ids = info
                .split(',')
                .map(|id| id.parse::<u8>().unwrap())
                .collect::<HashSet<_>>();
            assert!(
                ids.contains(&13),
                "the epilogue needs SP even if it was dead"
            );
            assert!(!ids.contains(&14));
            assert!(ids.contains(&12));
            result(output, "body\n")
        })
        .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(rewrite, "save\nbody\n\nrestore\n");
    assert_eq!(
        fs::read_to_string(fixture.util.root.join("spill_retry_1/wrapped.s")).unwrap(),
        rewrite
    );
}

#[test]
fn failed_retry_borrows_more_registers_and_exhaustion_is_bounded() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |_, output, _, scratch_count| {
            calls += 1;
            assert_eq!(
                scratch_count.min_scratch_regs,
                if calls < 3 { 2 } else { 3 }
            );
            if calls < 3 {
                Err(scratch_shortage_failure())
            } else {
                result(output, "body")
            }
        })
        .unwrap();
    assert!(rewrite.starts_with("save_two\n"));
    assert_eq!(calls, 3);
    calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(scratch_shortage_failure())
        })
        .unwrap_err();
    assert_eq!(calls, 3);
    assert!(failure.contains("exhausted"));
}

#[test]
fn optimizer_errors_are_not_treated_as_register_pressure() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(GreenthumbFailure {
                retry_with_spills: false,
                message: "parser error".into(),
            })
        })
        .unwrap_err();
    assert_eq!(failure, "parser error");
    assert_eq!(calls, 1);
}

#[test]
fn driver_search_failure_is_retryable_even_without_a_scratch_warning() {
    assert!(is_retryable_greenthumb_failure(
        "parallel-driver: no candidate satisfying ARM32 ISA restrictions was found for window 0..1"
    ));
    assert!(is_retryable_greenthumb_failure(
        "analyze-args: compressed machine config has only 0 scratch register(s), but 2 requested"
    ));
    assert!(reports_scratch_shortage(
        "analyze-args: compressed machine config has only 0 scratch register(s), but 2 requested"
    ));
    assert!(reports_scratch_shortage(
        &scratch_shortage_failure().message
    ));
    assert!(!reports_scratch_shortage(&search_failure().message));
    assert!(!is_retryable_greenthumb_failure(
        "arm-parser: unexpected token"
    ));
}

#[test]
fn restricted_save_is_synthesized_with_full_register_and_memory_preservation() {
    let mut fixture = Fixture::new();
    fixture.util.plans[0].prologue = vec!["restricted_save".into()];
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |input, output, size, scratch_count| {
            calls += 1;
            match calls {
                1 => Err(scratch_shortage_failure()),
                2 => result(output, "body"),
                3 => {
                    assert_eq!(size, 2, "scalar legalization starts with a short expansion");
                    assert_eq!(scratch_count.min_scratch_regs, 0);
                    assert!(
                        !scratch_count.allow_stack_scratch,
                        "scalar legalization preserves all memory"
                    );
                    assert_eq!(fs::read_to_string(input).unwrap(), "restricted_save\n");
                    assert_eq!(
                        fs::read_to_string(input.with_extension("s.info")).unwrap(),
                        "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,memory\n"
                    );
                    result(output, "save")
                }
                _ => panic!("unexpected search"),
            }
        })
        .unwrap();
    assert_eq!(calls, 3);
    assert!(rewrite.starts_with("save\n"));
}

#[test]
fn scalar_spill_legalization_increases_search_length_after_failure() {
    let mut fixture = Fixture::new();
    fixture.util.plans[0].prologue = vec!["restricted_save".into()];
    let mut calls = 0;
    let mut sizes = Vec::new();
    let rewrite = fixture
        .run(&mut |_, output, size, _| {
            calls += 1;
            sizes.push(size);
            match calls {
                1 | 3 => Err(scratch_shortage_failure()),
                2 => result(output, "body"),
                4 => result(output, "save"),
                _ => panic!("unexpected search"),
            }
        })
        .unwrap();
    assert_eq!(sizes, vec![4, 4, 2, 4]);
    assert!(rewrite.starts_with("save\n"));
}

#[test]
fn excluded_instruction_in_proven_inner_rewrite_is_rejected() {
    let fixture = Fixture::new();
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, output, _, _| {
            calls += 1;
            if calls == 1 {
                Err(scratch_shortage_failure())
            } else {
                result(output, "excluded")
            }
        })
        .unwrap_err();
    assert!(failure.contains("excluded instruction excluded"));
}

#[test]
fn unsafe_blocks_do_not_retry() {
    let mut fixture = Fixture::new();
    fixture.util.plans.clear();
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(scratch_shortage_failure())
        })
        .unwrap_err();
    assert_eq!(calls, 1);
    assert!(failure.contains("No safe scratch-register spill plan"));
}

// Includes a legal prefix, two adjacent illegal instructions, and uses in a successor
// window. The ADD/ADC chain makes carry live across both legal and illegal instructions.
fn split_fixture() -> Fixture {
    let mut fixture = Fixture::new();
    fixture.isa.instructions = arm32::instructions();
    let words = [
        0xe3a00000_u32, // mov r0, #0 (separate prefix window)
        0xe09c8004,     // adds r8, r12, r4 (illegal)
        0xe3a04000,     // mov r4, #0
        0xe2a44000,     // adc r4, r4, #0 (illegal)
        0xe2a66000,     // adc r6, r6, #0 (illegal, adjacent)
        0xe1a04804,     // mov r4, r4, lsl #16
        0xe1a00008,     // mov r0, r8 (successor window)
        0xe0800004,     // add r0, r0, r4
        0xe0800006,     // add r0, r0, r6
        0xeafffffe,     // b .
    ];
    let lines = [
        "mov r0, #0",
        "adds r8, r12, r4",
        "mov r4, #0",
        "adc r4, r4, #0",
        "adc r6, r6, #0",
        "mov r4, r4, lsl #16",
        "mov r0, r8",
        "add r0, r0, r4",
        "add r0, r0, r6",
        "b .",
    ];
    let bits = words
        .iter()
        .map(|word| format!("{word:032b}"))
        .collect::<Vec<_>>()
        .join("\n");
    let program = DecodedInstruction::decode_program_str(&bits, &fixture.isa).unwrap();
    fixture.util.source = lines
        .iter()
        .zip(program)
        .enumerate()
        .map(|(index, (line, mut decoded))| {
            decoded.assembly_line = index;
            (line.to_string(), decoded)
        })
        .collect();
    fixture.candidate = ISACandidate::max_isa(&fixture.isa);
    fixture
        .candidate
        .active_forms
        .get_mut("dproc_s1_reg_op2")
        .unwrap()
        .remove("add_register_immediate_shift");
    fixture
        .candidate
        .active_forms
        .get_mut("arithmetic_s0_imm_op2")
        .unwrap()
        .remove("adc_immediate");
    fixture
        .candidate
        .active_forms
        .insert("body".into(), HashSet::from(["base".into()]));
    fixture
}

fn split_program(fixture: &Fixture) -> ProgramAnalysis<'_> {
    let program = fixture
        .util
        .source
        .iter()
        .map(|(_, decoded)| decoded.clone())
        .collect();
    let mut analysis = ProgramAnalysis::from_program_with_extra_boundaries(
        program,
        &fixture.isa,
        HashSet::from([1, 6]),
    );
    fixture.util.adjust_analysis(&mut analysis);
    analysis.compute_liveliness();
    analysis
}

#[test]
fn split_fallback_waits_for_spills_then_rewrites_all_illegal_instructions_in_order() {
    let fixture = split_fixture();
    let analysis = split_program(&fixture);
    let block = &analysis.program[1];
    assert_eq!(block.start_instruction_idx, 1);
    let mut calls = Vec::new();
    let rewrite = rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        block,
        &mut |part, dir, size| {
            fs::create_dir_all(dir).unwrap();
            let input = dir.join("input.s");
            fs::write(&input, "original\n").unwrap();
            rewrite_with_scratch_spills(
                &fixture.util,
                &fixture.isa,
                &fixture.candidate,
                part,
                &input,
                &dir.join("out"),
                size,
                &fixture
                    .util
                    .source_location(part.instructions[0].assembly_line),
                &mut |_, output, budget, resources| {
                    calls.push((
                        part.start_instruction_idx,
                        part.instructions.len(),
                        resources.timeout_seconds,
                    ));
                    if part.instructions.len() > 1 {
                        assert_eq!(budget, 10);
                        return Err(search_failure());
                    }
                    assert_eq!(budget, 10, "isolated searches inherit the parent budget");
                    assert!(dir.ends_with(format!(
                        "split_retry/instruction_{}",
                        part.start_instruction_idx
                    )));
                    assert!(part.live_out_regs.contains(&gpr(8)), "successor uses r8");
                    let carry = arm32::flag(18);
                    if part.start_instruction_idx == 1 {
                        assert!(part.live_out_regs.contains(&carry));
                        assert!(!part.live_out_regs.contains(&arm32::flag(16)));
                        assert!(!part.live_out_regs.contains(&arm32::flag(17)));
                        assert!(!part.live_out_regs.contains(&arm32::flag(19)));
                    } else {
                        assert!(part.read_regs.contains(&carry));
                        assert_eq!(
                            part.live_out_regs.contains(&carry),
                            part.start_instruction_idx == 3
                        );
                    }
                    result(output, "body")
                },
            )
        },
    )
    .unwrap();
    assert_eq!(
        calls,
        vec![
            (1, 5, 60),
            (1, 5, 180),
            (1, 5, 60),
            (1, 5, 60),
            (1, 1, 60),
            (3, 1, 60),
            (4, 1, 60)
        ]
    );
    assert_eq!(
        rewrite,
        "body\nmov r4, #0\nbody\nbody\nmov r4, r4, lsl #16\n"
    );
    assert_eq!(
        fs::read_to_string(fixture.util.root.join("block_1/split_retry/wrapped.s")).unwrap(),
        rewrite
    );
}

#[test]
fn split_fallback_does_not_run_after_success_or_fatal_failure() {
    let fixture = split_fixture();
    let analysis = split_program(&fixture);
    for fatal in [false, true] {
        let mut calls = 0;
        let result = rewrite_block_or_instructions(
            &fixture.util,
            &fixture.isa,
            &fixture.candidate,
            &analysis.program[1],
            &mut |_, _, _| {
                calls += 1;
                if fatal {
                    Err("parser error".to_string().into())
                } else {
                    Ok("body".into())
                }
            },
        );
        assert_eq!(calls, 1);
        if fatal {
            assert_eq!(result.unwrap_err().message, "parser error");
        } else {
            assert_eq!(result.unwrap(), "body");
        }
    }
}

#[test]
fn split_fallback_discards_partial_results_when_a_later_instruction_fails() {
    let fixture = split_fixture();
    let analysis = split_program(&fixture);
    let mut indices = Vec::new();
    let failure = rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &analysis.program[1],
        &mut |part, _, _| {
            indices.push(part.start_instruction_idx);
            if part.instructions.len() == 1 && part.start_instruction_idx == 1 {
                Ok("body".into())
            } else {
                Err(search_failure())
            }
        },
    )
    .unwrap_err();
    assert_eq!(indices, vec![1, 1, 3]);
    assert!(failure.message.contains("Instruction fallback failed"));
    assert!(failure.message.contains("instruction 3"));
    let report: RewriteReport =
        read_report(&fixture.util.root.join("block_1/rewrite_metrics.json")).unwrap();
    assert!(!report.succeeded);
    assert!(report.split);
    assert!(!report.cache_used);
    assert!(
        !fixture
            .util
            .root
            .join("block_1/split_retry/wrapped.s")
            .exists()
    );
    assert_eq!(fixture.util.source[1].0, "adds r8, r12, r4");
}

#[test]
fn singleton_failures_do_not_split_recursively() {
    let fixture = split_fixture();
    let mut analysis = ProgramAnalysis::from_program_split_every_instruction(
        fixture
            .util
            .source
            .iter()
            .map(|(_, decoded)| decoded.clone())
            .collect(),
        &fixture.isa,
    );
    analysis.compute_liveliness();
    let mut calls = 0;
    let failure = rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &analysis.program[1],
        &mut |_, _, _| {
            calls += 1;
            Err(search_failure())
        },
    )
    .unwrap_err();
    assert_eq!(calls, 1);
    assert_eq!(failure.message, search_failure().message);
}

#[test]
fn split_fallback_respects_isa_analysis_adjustments_and_rejects_excluded_output() {
    let mut fixture = split_fixture();
    fixture.util.terminal_live_out = Some(HashSet::from([gpr(11)]));
    let analysis = split_program(&fixture);
    let failure = rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &analysis.program[1],
        &mut |part, _, _| {
            if part.instructions.len() > 1 {
                return Err(search_failure());
            }
            assert!(part.live_out_regs.contains(&gpr(11)));
            Ok("excluded".into())
        },
    )
    .unwrap_err();
    assert!(failure.message.contains("excluded instruction excluded"));
    assert!(!failure.retry_with_spills);
    assert!(
        !fixture
            .util
            .root
            .join("block_1/split_retry/wrapped.s")
            .exists()
    );
}

#[test]
fn split_fallback_handles_one_illegal_instruction_without_safe_spills() {
    let mut fixture = split_fixture();
    fixture.util.plans.clear();
    fixture
        .candidate
        .active_forms
        .get_mut("arithmetic_s0_imm_op2")
        .unwrap()
        .insert("adc_immediate".into());
    let analysis = split_program(&fixture);
    let mut indices = Vec::new();
    let rewrite = rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &analysis.program[1],
        &mut |part, dir, size| {
            if part.instructions.len() == 1 {
                indices.push(part.start_instruction_idx);
                return Ok("body".into());
            }
            fs::create_dir_all(dir).unwrap();
            let input = dir.join("input.s");
            fs::write(&input, "original\n").unwrap();
            rewrite_with_scratch_spills(
                &fixture.util,
                &fixture.isa,
                &fixture.candidate,
                part,
                &input,
                &dir.join("out"),
                size,
                &fixture
                    .util
                    .source_location(part.instructions[0].assembly_line),
                &mut |_, _, _, _| Err(search_failure()),
            )
        },
    )
    .unwrap();
    assert_eq!(indices, vec![1]);
    assert_eq!(
        rewrite,
        "body\nmov r4, #0\nadc r4, r4, #0\nadc r6, r6, #0\nmov r4, r4, lsl #16\n"
    );
}

#[test]
fn spill_legalization_search_exhaustion_tries_the_next_safe_plan() {
    let mut fixture = Fixture::new();
    fixture.util.plans[0].prologue = vec!["restricted_save".into()];
    let mut calls = 0;
    let rewrite = fixture
        .run(&mut |_, output, _, _| {
            calls += 1;
            match calls {
                1 => Err(scratch_shortage_failure()),
                2 | 9 => result(output, "body"),
                3..=8 => Err(search_failure()),
                _ => panic!("unexpected retry"),
            }
        })
        .unwrap();
    assert_eq!(calls, 9);
    assert!(rewrite.starts_with("save_two\n"));
}

#[test]
fn spill_legalization_parser_error_stops_retries() {
    let mut fixture = Fixture::new();
    fixture.util.plans[0].prologue = vec!["restricted_save".into()];
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, output, _, _| {
            calls += 1;
            match calls {
                1 => Err(scratch_shortage_failure()),
                2 => result(output, "body"),
                3 => Err("parser error".to_string().into()),
                _ => panic!("parser errors must not trigger another plan or split"),
            }
        })
        .unwrap_err();
    assert_eq!(calls, 3);
    assert_eq!(failure, "parser error");
}

#[test]
fn spill_retries_never_borrow_more_than_three_registers() {
    let mut fixture = Fixture::new();
    for count in 3..=10 {
        fixture.util.plans.push(ScratchSpillPlan {
            registers: (0..count).map(gpr).collect(),
            scratch_register_count: u32::from(count) + 1,
            prologue: vec![],
            epilogue: vec![],
        });
    }
    let mut calls = 0;
    let failure = fixture
        .run(&mut |_, _, _, _| {
            calls += 1;
            Err(scratch_shortage_failure())
        })
        .unwrap_err();
    assert_eq!(
        calls, 4,
        "initial search plus one-, two-, and three-register spills"
    );
    assert!(failure.contains("limit: 3 saved registers"));
    assert!(fixture.util.root.join("spill_retry_3").exists());
    assert!(!fixture.util.root.join("spill_retry_4").exists());
}

#[test]
fn oversized_spill_plans_do_not_delay_instruction_isolation() {
    let mut fixture = split_fixture();
    // The first possible safe plan may already require more registers than the cap.
    fixture.util.plans = vec![ScratchSpillPlan {
        registers: vec![gpr(8), gpr(9), gpr(10), gpr(11)],
        scratch_register_count: 5,
        prologue: vec![],
        epilogue: vec![],
    }];
    let analysis = split_program(&fixture);
    let mut whole_calls = 0;
    let mut isolated = Vec::new();
    rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &analysis.program[1],
        &mut |part, dir, size| {
            if part.instructions.len() == 1 {
                isolated.push(part.start_instruction_idx);
                return Ok("body".into());
            }
            fs::create_dir_all(dir).unwrap();
            let input = dir.join("input.s");
            fs::write(&input, "original\n").unwrap();
            rewrite_with_scratch_spills(
                &fixture.util,
                &fixture.isa,
                &fixture.candidate,
                part,
                &input,
                &dir.join("out"),
                size,
                &fixture.util.source_location(1),
                &mut |_, _, _, _| {
                    whole_calls += 1;
                    Err(search_failure())
                },
            )
        },
    )
    .unwrap();
    assert_eq!(
        whole_calls, 2,
        "initial and longer searches, no oversized spills"
    );
    assert_eq!(isolated, vec![1, 3, 4]);
    assert!(!fixture.util.root.join("block_1/spill_retry_1").exists());
}

#[test]
fn isolated_searches_use_the_normal_parent_window_length() {
    let fixture = split_fixture();
    for length in [2, 4, 6, 8] {
        let block = BasicBlock {
            start_instruction_idx: 1,
            live_in_regs: HashSet::new(),
            read_regs: HashSet::new(),
            consumed_registers: HashSet::new(),
            live_out_regs: HashSet::new(),
            next_blocks: vec![],
            instructions: fixture.util.source[1..=length]
                .iter()
                .map(|(_, decoded)| decoded.clone())
                .collect(),
        };
        let mut budgets = Vec::new();
        rewrite_block_or_instructions(
            &fixture.util,
            &fixture.isa,
            &fixture.candidate,
            &block,
            &mut |part, _, size| {
                budgets.push(size);
                if part.instructions.len() > 1 {
                    Err(search_failure())
                } else {
                    Ok("body".into())
                }
            },
        )
        .unwrap();
        assert!(budgets.len() > 1, "the fallback must have been exercised");
        assert!(
            budgets
                .iter()
                .all(|size| *size == (length * 2).min(GREENTHUMB_CANDIDATE_SIZE))
        );
        if length == 4 {
            assert_eq!(budgets, vec![8, 8, 8, 8]);
        }
    }
}

fn empty_block(index: usize) -> BasicBlock {
    BasicBlock {
        start_instruction_idx: index,
        live_in_regs: HashSet::new(),
        read_regs: HashSet::new(),
        consumed_registers: HashSet::new(),
        live_out_regs: HashSet::new(),
        next_blocks: vec![],
        instructions: vec![instruction("original")],
    }
}

#[test]
fn rewrite_jobs_run_concurrently_with_a_bounded_worker_count_and_stable_result_order() {
    use std::sync::{Barrier, atomic::AtomicUsize};
    let blocks = (0..8).map(empty_block).collect::<Vec<_>>();
    let jobs = blocks.iter().collect::<Vec<_>>();
    let active = AtomicUsize::new(0);
    let peak = AtomicUsize::new(0);
    let paired = Barrier::new(2);
    let results = run_rewrite_jobs(&jobs, 2, |block| {
        let count = active.fetch_add(1, Ordering::SeqCst) + 1;
        peak.fetch_max(count, Ordering::SeqCst);
        paired.wait();
        active.fetch_sub(1, Ordering::SeqCst);
        Ok(block.start_instruction_idx.to_string())
    })
    .unwrap();
    assert_eq!(peak.load(Ordering::SeqCst), 2);
    assert_eq!(active.load(Ordering::SeqCst), 0);
    assert_eq!(
        results
            .iter()
            .map(|(block, _)| block.start_instruction_idx)
            .collect::<Vec<_>>(),
        (0..8).collect::<Vec<_>>()
    );
}

#[test]
fn completed_job_cannot_shift_source_locations_before_another_job_splits() {
    use std::sync::{Mutex, mpsc};
    let fixture = split_fixture();
    let analysis = split_program(&fixture);
    let assembly = fixture.util.root.join("main.s");
    fs::write(&assembly, "unchanged source snapshot").unwrap();
    let (done, wait) = mpsc::sync_channel(1);
    let wait = Mutex::new(wait);
    let jobs = vec![&analysis.program[0], &analysis.program[1]];
    let results = run_rewrite_jobs(&jobs, 2, |block| {
        if block.start_instruction_idx == 0 {
            done.send(()).unwrap();
            return Ok("fast rewrite\nwith extra instructions\n".into());
        }
        wait.lock().unwrap().recv().unwrap();
        assert_eq!(
            fs::read_to_string(&assembly).unwrap(),
            "unchanged source snapshot"
        );
        rewrite_block_or_instructions(
            &fixture.util,
            &fixture.isa,
            &fixture.candidate,
            block,
            &mut |part, _, _| {
                assert_eq!(
                    fs::read_to_string(&assembly).unwrap(),
                    "unchanged source snapshot"
                );
                if part.instructions.len() > 1 {
                    Err(search_failure())
                } else {
                    Ok("body".into())
                }
            },
        )
    })
    .unwrap();
    assert_eq!(results.len(), 2);
    assert_eq!(results[1].0.start_instruction_idx, 1);
    assert_eq!(
        results[1].1,
        "body\nmov r4, #0\nbody\nbody\nmov r4, r4, lsl #16\n"
    );
    assert_eq!(
        fs::read_to_string(&assembly).unwrap(),
        "unchanged source snapshot"
    );
}

#[test]
fn failed_job_returns_no_partial_batch_and_waits_for_other_jobs() {
    let blocks = [empty_block(0), empty_block(1)];
    let jobs = blocks.iter().collect::<Vec<_>>();
    let other_finished = std::sync::atomic::AtomicBool::new(false);
    let result = run_rewrite_jobs(&jobs, 2, |block| {
        if block.start_instruction_idx == 0 {
            return Err(search_failure());
        }
        other_finished.store(true, Ordering::SeqCst);
        Ok("other result".into())
    });
    assert!(result.is_err());
    assert!(other_finished.load(Ordering::SeqCst));
}

#[test]
fn template_hit_is_rebound_candidate_checked_and_reproved_in_the_current_context() {
    let mut fixture = Fixture::new();
    fixture.util.template_proof = Some(true);
    let cache = RewriteTemplates::open(fixture.util.root.join("templates.json"));
    cache
        .learn(
            "original r1,r2",
            "body r1,r2",
            fixture.util.root.join("old-proof"),
        )
        .unwrap();
    fs::write(fixture.util.root.join("input.s"), "original r8,r9").unwrap();
    fs::write(fixture.util.root.join("input.s.info"), "0,8,13,z\n").unwrap();
    let mut usage = CacheUsage::default();
    let best = cached_run_greenthumb(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &cache,
        &fixture.util.root.join("input.s"),
        &fixture.util.root.join("out"),
        4,
        GreenthumbResources::default(),
        &fixture.util.source_location(0),
        &mut usage,
        &mut |_, _, _, _| panic!("a freshly proved hit must not run stochastic search"),
    )
    .unwrap();
    assert_eq!(fs::read_to_string(best).unwrap(), "body r8,r9");
    assert_eq!(
        *fixture.util.proof_checks.lock().unwrap(),
        vec!["body r8,r9|0,8,13,z\n"]
    );
    assert!(fixture.util.root.join("out/cache_hit.txt").exists());
    assert_eq!(usage.hits, 1);
    assert_eq!(usage.proof_checks, 1);
    assert_eq!(usage.searches, 0);
}

#[test]
fn stale_template_proof_or_changed_isa_causes_a_search_instead_of_unsafe_reuse() {
    for excluded in [false, true] {
        let mut fixture = Fixture::new();
        fixture.util.template_proof = Some(false);
        let cache = RewriteTemplates::open(fixture.util.root.join("templates.json"));
        cache
            .learn(
                "original r1,r2",
                "body r1,r2",
                fixture.util.root.join("old-proof"),
            )
            .unwrap();
        if excluded {
            fixture.candidate.active_forms.remove("body");
        }
        fs::write(fixture.util.root.join("input.s"), "original r8,r9").unwrap();
        fs::write(fixture.util.root.join("input.s.info"), "0,8,13,z\n").unwrap();
        let mut searches = 0;
        let mut usage = CacheUsage::default();
        let best = cached_run_greenthumb(
            &fixture.util,
            &fixture.isa,
            &fixture.candidate,
            &cache,
            &fixture.util.root.join("input.s"),
            &fixture.util.root.join("out"),
            4,
            GreenthumbResources::default(),
            &fixture.util.source_location(0),
            &mut usage,
            &mut |_, output, _, _| {
                searches += 1;
                result(output, "restore")
            },
        )
        .unwrap();
        assert_eq!(searches, 1);
        assert_eq!(usage.hits, 0);
        assert_eq!(usage.searches, 1);
        assert_eq!(usage.isa_rejections, usize::from(excluded));
        assert_eq!(usage.proof_rejections, usize::from(!excluded));
        assert_eq!(fs::read_to_string(best).unwrap(), "restore");
        assert_eq!(
            fixture.util.proof_checks.lock().unwrap().len(),
            usize::from(!excluded)
        );
        assert!(!fixture.util.root.join("out/cache_hit.txt").exists());
    }
}

#[test]
fn failed_searches_never_create_learned_templates() {
    let mut fixture = Fixture::new();
    fixture.util.template_proof = Some(true);
    let file = fixture.util.root.join("templates.json");
    let cache = RewriteTemplates::open(file.clone());
    fs::write(fixture.util.root.join("input.s.info"), "0,13\n").unwrap();
    let failure = cached_run_greenthumb(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        &cache,
        &fixture.util.root.join("input.s"),
        &fixture.util.root.join("out"),
        4,
        GreenthumbResources::default(),
        &fixture.util.source_location(0),
        &mut CacheUsage::default(),
        &mut |_, _, _, _| Err(search_failure()),
    )
    .unwrap_err();
    assert!(failure.retry_with_spills);
    assert!(!file.exists());
}

#[test]
fn completed_search_supplies_a_template_to_an_already_running_jobs_next_retry() {
    let mut fixture = Fixture::new();
    fixture.util.template_proof = Some(true);
    let cache = RewriteTemplates::open(fixture.util.root.join("templates.json"));
    let input = fixture.util.root.join("input.s");
    fs::write(&input, "original r8,r9").unwrap();
    fs::write(input.with_extension("s.info"), "0,8,13,z\n").unwrap();
    let mut searches = 0;
    let rewrite = fixture
        .run(&mut |input, output, size, resources| {
            cached_run_greenthumb(
                &fixture.util,
                &fixture.isa,
                &fixture.candidate,
                &cache,
                input,
                output,
                size,
                resources,
                &fixture.util.source_location(0),
                &mut CacheUsage::default(),
                &mut |_, _, _, _| {
                    searches += 1;
                    // Model a second GreenThumb job publishing its proved result while
                    // the first job is still searching. The next attempt must see it.
                    cache
                        .learn(
                            "original r1,r2",
                            "body r1,r2",
                            fixture.util.root.join("other-job-proof"),
                        )
                        .unwrap();
                    Err(search_failure())
                },
            )
        })
        .unwrap();
    assert_eq!(
        searches, 1,
        "the longer retry should use the newly learned result"
    );
    assert_eq!(rewrite, "body r8,r9");
    assert!(
        fixture
            .util
            .root
            .join("no_spill_retry/cache_hit.txt")
            .exists()
    );
}

#[test]
#[ignore = "end-to-end learned-cache smoke test; runs real GreenThumb and ARM tools"]
fn real_greenthumb_result_is_learned_and_reused_without_another_search() {
    #[allow(dead_code, unused_variables)]
    #[path = "../examples/arm32/rewrite_util.rs"]
    mod arm_util;
    let fixture = split_fixture();
    let mut util =
        arm_util::Arm32Rewrite::new(fixture.util.root.join("newlib"), &fixture.util.root);
    let candidate = ISACandidate::max_isa(&fixture.isa);
    let templates = RewriteTemplates::open(fixture.util.root.join("learned.json"));
    let input = fixture.util.root.join("input.s");
    let restrict = fixture.util.root.join("restrict.rkt");
    // Only source code is supplied. The replacement is generated by GreenThumb,
    // with no seed or handwritten recipe. Dead outputs allow a short, quick search.
    fs::write(&input, "add r8, r9, #0\n").unwrap();
    fs::write(input.with_extension("s.info"), "13,15\n").unwrap();
    let restrictions = GreenthumbRestrictionSet::from_candidate(
        &fixture.isa,
        &candidate,
        &GreenthumbRestrictionOptions {
            exclude_branches: true,
            ..Default::default()
        },
    );
    fs::write(&restrict, restrictions.to_racket_default_deny()).unwrap();
    let resources = GreenthumbResources {
        min_scratch_regs: 0,
        allow_stack_scratch: false,
        timeout_seconds: 5,
        ..Default::default()
    };
    let origin = (input.clone(), 0);
    let first_out = fixture.util.root.join("generated");
    cached_run_greenthumb(
        &util,
        &fixture.isa,
        &candidate,
        &templates,
        &input,
        &first_out,
        2,
        resources,
        &origin,
        &mut CacheUsage::default(),
        &mut |input, output, size, resources| {
            try_run_greenthumb(
                &fixture.isa,
                input,
                &restrict,
                output,
                size,
                resources,
                &origin,
            )
        },
    )
    .unwrap();
    assert!(first_out.join("0/best.info").exists());
    fs::write(&input, "add r4, r5, #0\n").unwrap();
    let templates = RewriteTemplates::open(fixture.util.root.join("learned.json"));
    let second_out = fixture.util.root.join("reused");
    let result = cached_run_greenthumb(
        &util,
        &fixture.isa,
        &candidate,
        &templates,
        &input,
        &second_out,
        2,
        resources,
        &origin,
        &mut CacheUsage::default(),
        &mut |_, _, _, _| panic!("the generated recipe must be re-proved and reused"),
    )
    .unwrap();
    assert!(result.exists());
    assert!(second_out.join("cache_hit.txt").exists());

    // Exercise production window reporting too, using the actual learned result.
    fs::write(&input, ".text\nadd r4, r5, #0\n").unwrap();
    util.asm_preproc(&input, &vec![]);
    let mut block = empty_block(0);
    block.instructions = util.decode_rewrite("add r4, r5, #0", &fixture.isa).unwrap();
    block.instructions[0].assembly_line = 0;
    block.live_out_regs = HashSet::from([gpr(13), gpr(15)]);
    let dir = fixture.util.root.join("reported_window");
    search_rewrite_block(
        &util,
        &fixture.isa,
        &candidate,
        &block,
        &dir,
        2,
        &templates,
        true,
    )
    .unwrap();
    let report: WindowReport = read_report(&dir.join("search_metrics.json")).unwrap();
    assert!(report.succeeded);
    assert!(report.cache_used);
    assert_eq!(report.selected_attempt, Some(1));
    assert_eq!(report.attempts.len(), 1);
    assert_eq!(report.attempts[0].cache.searches, 0);
    assert_eq!(report.attempts[0].cache.hits, 1);
    assert!(dir.join("out/attempt_metrics.json").exists());
}

#[test]
fn retry_resources_report_the_longer_attempt_and_actual_saved_register_count() {
    let fixture = Fixture::new();
    let mut stages = Vec::new();
    fixture
        .run(&mut |_, _, _, resources| {
            stages.push((resources.stage, resources.saved_registers));
            Err(search_failure())
        })
        .unwrap_err();
    assert_eq!(
        stages,
        vec![
            (AttemptStage::Initial, 0),
            (AttemptStage::LongerNoSpill, 0),
            (AttemptStage::Spill, 1),
            (AttemptStage::Spill, 2),
        ]
    );
}

#[test]
fn split_success_always_writes_a_parent_completion_report_including_cache_hits() {
    let fixture = split_fixture();
    let analysis = split_program(&fixture);
    let block = &analysis.program[1];
    rewrite_block_or_instructions(
        &fixture.util,
        &fixture.isa,
        &fixture.candidate,
        block,
        &mut |part, dir, _| {
            fs::create_dir_all(dir).unwrap();
            let root = part.instructions.len() > 1;
            let attempt = AttemptReport {
                number: 1,
                stage: AttemptStage::Initial,
                saved_registers: 0,
                timeout_seconds: 60,
                candidate_size: 10,
                minimum_scratch_registers: 2,
                elapsed_ms: 1,
                succeeded: !root,
                error: None,
                input: dir.join("input.s"),
                output: dir.join("out"),
                cache: CacheUsage {
                    lookups: 1,
                    hits: usize::from(!root),
                    searches: usize::from(root),
                    ..Default::default()
                },
            };
            let (selected_attempt, cache_used) =
                WindowReport::selected_cache_use(std::slice::from_ref(&attempt), !root);
            write_report(
                &dir.join("search_metrics.json"),
                &WindowReport {
                    instruction_index: part.start_instruction_idx,
                    source_file: fixture.util.root.join("main.s"),
                    source_line: part.instructions[0].assembly_line + 1,
                    input_instructions: part.instructions.len(),
                    succeeded: !root,
                    elapsed_ms: 1,
                    selected_attempt,
                    cache_used,
                    attempts: vec![attempt],
                },
            );
            if root {
                Err(search_failure())
            } else {
                Ok("body".into())
            }
        },
    )
    .unwrap();
    let report: RewriteReport =
        read_report(&fixture.util.root.join("block_1/rewrite_metrics.json")).unwrap();
    assert!(report.succeeded);
    assert!(report.split);
    assert!(report.cache_used);
    assert_eq!(report.totals().attempts, 4);
    assert_eq!(report.totals().cache_hits, 3);
    assert!(report.success_line().contains("isolated=3/3"));
    assert!(
        report
            .success_line()
            .contains("GreenThumb rewrite succeeded at")
    );
}
