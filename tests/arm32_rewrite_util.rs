#[allow(dead_code, unused_variables)]
#[path = "../examples/arm32/rewrite_util.rs"]
mod rewrite_util;

use std::{
    collections::{BTreeSet, HashMap, HashSet},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

use isa_minimization::{
    bit::{Bit, BitPattern},
    isa_optimization::ISACandidate,
    isa_specification::{
        ArchitecturalRegister, DecodedField, DecodedInstruction, InstructionForm, MergeMode,
    },
    program_rewrite::ProgramRewriteUtil,
};
use rewrite_util::Arm32Rewrite;
#[test]
fn pristine_newlib_assembly_is_restored_between_rewrite_runs() {
    let temp_root = temp_dir("arm32-pristine-newlib-assembly");
    let build_dir = temp_root.join("build-newlib");
    let assembly = build_dir.join("arm-none-eabi/newlib/libc/example.s");
    fs::create_dir_all(assembly.parent().unwrap()).expect("create assembly directory");
    fs::write(&assembly, "mov r0, #0\n").expect("write pristine assembly");
    let baseline = temp_root.join("newlib-assembly-baseline");

    rewrite_util::restore_or_snapshot_library_assembly(&build_dir, &baseline, &[assembly.clone()]);
    fs::write(&assembly, "__tailor_src_1:\nmov r0, #1\n").expect("simulate failed rewrite run");
    rewrite_util::restore_or_snapshot_library_assembly(&build_dir, &baseline, &[assembly.clone()]);

    assert_eq!(fs::read_to_string(&assembly).unwrap(), "mov r0, #0\n");
    assert_eq!(
        fs::read_to_string(baseline.join("arm-none-eabi/newlib/libc/example.s")).unwrap(),
        "mov r0, #0\n"
    );
}

#[test]
fn compile_program_to_asm_runs_build_script_and_returns_main_assembly() {
    if !command_available("clang") || !command_available("arm-none-eabi-readelf") {
        eprintln!("skipping test: clang and arm-none-eabi-readelf are required");
        return;
    }

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let temp_root = temp_dir("arm32-compile-program");
    let source_dir = temp_root.join("source");
    let workdir = temp_root.join("workdir");
    fs::create_dir_all(&source_dir).expect("create source dir");
    fs::create_dir_all(&workdir).expect("create workdir");

    let source_file = source_dir.join("input.c");
    fs::write(&source_file, "int main(void) { return 7; }\n").expect("write source file");

    let rewrite = Arm32Rewrite::new(repo_root.join("examples/arm32/newlib"), &workdir);
    let mut build_script = Command::new(repo_root.join("examples/arm32/compile-program.sh"));
    build_script.arg(&source_file);

    let assembly_path = rewrite.compile_program_to_asm(build_script);
    let object_path = workdir.join("out/main.o");

    assert_eq!(assembly_path, workdir.join("out/main.s"));
    assert!(
        assembly_path.is_file(),
        "expected assembly at {assembly_path:?}"
    );
    assert!(
        object_path.is_file(),
        "expected object file at {object_path:?}"
    );

    let assembly = fs::read_to_string(&assembly_path).expect("read generated assembly");
    assert!(assembly.contains(".cpu\tarm7tdmi"));
    assert!(assembly.contains("main:"));

    let readelf = Command::new("arm-none-eabi-readelf")
        .arg("-h")
        .arg(&object_path)
        .output()
        .expect("run readelf on generated object");
    assert!(
        readelf.status.success(),
        "readelf failed with status {}\nstderr:\n{}",
        readelf.status,
        String::from_utf8_lossy(&readelf.stderr)
    );

    let readelf_stdout = String::from_utf8_lossy(&readelf.stdout);
    assert!(readelf_stdout.contains("Type:                              REL"));
    assert!(readelf_stdout.contains("Machine:                           ARM"));
}

#[test]
fn write_live_out_info_writes_sorted_registers_and_only_live_flags() {
    let temp_root = temp_dir("arm32-live-out-info");
    let info_file = temp_root.join("nested/input.s.info");
    let rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let live_out_regs = HashSet::from([
        arch_register(10),
        arch_register(0),
        arch_register(3),
        arch_register(1),
        flag_register(18),
        flag_register(16),
    ]);

    rewrite.write_live_out_info(&live_out_regs, &info_file);

    let info = fs::read_to_string(&info_file).expect("read live-out info");
    assert_eq!(info, "0,1,3,10,n,c\n");
}

#[test]
fn write_live_out_info_preserves_each_flag_independently() {
    let root = temp_dir("arm32-individual-live-flags");
    let rewrite = Arm32Rewrite::new(root.join("newlib"), &root);
    let info = root.join("input.s.info");
    for mask in 0..16_u8 {
        let live = (0..4)
            .filter(|bit| mask & (1 << bit) != 0)
            .map(|bit| flag_register(16 + bit))
            .collect();
        rewrite.write_live_out_info(&live, &info);
        let expected = ["n", "z", "c", "v"]
            .into_iter()
            .enumerate()
            .filter_map(|(bit, name)| (mask & (1 << bit) != 0).then_some(name))
            .collect::<Vec<_>>()
            .join(",");
        assert_eq!(fs::read_to_string(&info).unwrap(), format!("{expected}\n"));
    }
}

#[test]
fn scratch_replacement_rewrites_unpredicated_mul_with_low_temp_loop_when_flags_dead() {
    let temp_root = temp_dir("arm32-scratch-mul-loop");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mul",
        "base",
        &[
            ("cond", 14, 4),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4], true),
        )
        .expect("mul replacement");

    assert!(assembly.contains("mov r3, r1"));
    assert!(assembly.contains("mov r4, r2"));
    assert!(assembly.contains("bne .Ltailor_scratch_mul_loop_"));
    assert!(!assembly.contains('%'));
    assert!(!assembly.contains("__scratch_t"));
}

#[test]
fn scratch_replacement_wraps_predicated_mul_with_inverse_branch_guard() {
    let temp_root = temp_dir("arm32-scratch-predicated-mul");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mul",
        "base",
        &[
            ("cond", 0, 4),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4], true),
        )
        .expect("predicated mul replacement");

    assert!(assembly.starts_with("bne .Ltailor_scratch_done_"));
    assert!(assembly.trim_end().ends_with(':'));
    assert!(assembly.contains("mov r3, r1"));
}

#[test]
fn scratch_replacement_uses_unrolled_mul_and_tst_when_muls_flags_are_live() {
    let temp_root = temp_dir("arm32-scratch-muls");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mul",
        "base",
        &[
            ("cond", 14, 4),
            ("do_mul_accum", 0, 1),
            ("set_flags", 1, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4, 5], false),
        )
        .expect("muls replacement");

    assert!(assembly.contains("and r5, r4, #1"));
    assert!(assembly.contains("tst r0, r0"));
    assert!(!assembly.contains("movs"));
    assert!(!assembly.contains('%'));
}

#[test]
fn scratch_replacement_reuses_mull_body_temps_for_flag_suffix() {
    let temp_root = temp_dir("arm32-scratch-umulls");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mull",
        "base",
        &[
            ("cond", 14, 4),
            ("is_unsigned_mul", 0, 1),
            ("do_mul_accum", 0, 1),
            ("set_flags", 1, 1),
            ("rdhi_addr", 1, 4),
            ("rdlo_addr", 0, 4),
            ("rn_addr", 3, 4),
            ("rm_addr", 2, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs(4..=9, false),
        )
        .expect("six scratch regs are enough with lifetime allocation");

    assert!(!assembly.contains("sp!"));
    assert!(assembly.contains("mul "));
    assert!(assembly.contains("tst r"));
    assert!(!assembly.contains("__scratch_t"));
}

#[test]
fn scratch_replacement_spills_only_one_register_when_mull_is_one_short() {
    let temp_root = temp_dir("arm32-scratch-umull-budget");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mull",
        "base",
        &[
            ("cond", 14, 4),
            ("is_unsigned_mul", 0, 1),
            ("do_mul_accum", 0, 1),
            ("set_flags", 1, 1),
            ("rdhi_addr", 1, 4),
            ("rdlo_addr", 0, 4),
            ("rn_addr", 3, 4),
            ("rm_addr", 2, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs(4..=8, false),
        )
        .expect("borrow one register to cover the six-register template pressure");
    assert!(assembly.starts_with("stmdb sp!, {r14}\n"));
    assert!(assembly.ends_with("\nldmia sp!, {r14}"));
    assert!(assembly.contains("tst r"));
    assert_rendered_clean("spilled UMULLS", &assembly);
}

#[test]
fn scratch_replacement_does_not_spill_when_mull_uses_sp() {
    let temp_root = temp_dir("arm32-scratch-mull-sp");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mull",
        "base",
        &[
            ("cond", 14, 4),
            ("is_unsigned_mul", 0, 1),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rdhi_addr", 1, 4),
            ("rdlo_addr", 0, 4),
            ("rn_addr", 13, 4),
            ("rm_addr", 2, 4),
        ],
    );
    assert!(
        rewrite
            .scratch_replacement(&instruction, &empty_candidate(), &HashSet::new())
            .is_none()
    );
}

#[test]
fn scratch_replacement_mlal_preserve_add64_reuses_saved_low_temp() {
    let temp_root = temp_dir("arm32-scratch-mlal-preserve-temp-reuse");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);

    for (variant, is_unsigned_mul_bit) in [("umlals", 0), ("smlals", 1)] {
        let instruction = decoded_instruction(
            "multiply_ops_mull",
            "base",
            &[
                ("cond", 14, 4),
                ("is_unsigned_mul", is_unsigned_mul_bit, 1),
                ("do_mul_accum", 1, 1),
                ("set_flags", 1, 1),
                ("rdhi_addr", 1, 4),
                ("rdlo_addr", 0, 4),
                ("rn_addr", 3, 4),
                ("rm_addr", 2, 4),
            ],
        );

        let assembly = rewrite
            .scratch_replacement(
                &instruction,
                &empty_candidate(),
                &scratchable_regs(4..=7, false),
            )
            .unwrap_or_else(|| panic!("four scratch regs should be enough for {variant}"));

        assert_rendered_clean(variant, &assembly);
        assert!(
            assembly.contains("mvn r4, r0"),
            "{variant} should reuse the saved-low accumulator temp for the carry formula:\n{assembly}"
        );
        assert!(
            assembly.contains("tst "),
            "{variant} with live output flags should append the 64-bit NZ suffix"
        );
    }
}

#[test]
fn scratch_replacement_rewrites_move_rsr_to_variable_shift_for_progress() {
    let temp_root = temp_dir("arm32-scratch-rsr");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "move_s0_reg_op2",
        "mov_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("op2_shift_type", 0, 2),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4], true),
        )
        .expect("move rsr replacement");

    assert!(assembly.contains("and r4, r2, #255"));
    assert!(assembly.contains("movne r3, r3, lsl #1"));
    assert!(assembly.contains("mov r0, r3"));
    assert!(!assembly.contains("mov r3, r1, lsl r2"));
}

#[test]
fn scratch_replacement_spills_live_registers_for_rsr_with_no_free_gprs() {
    let temp_root = temp_dir("arm32-scratch-rsr-spill");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "move_s0_reg_op2",
        "mov_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 0, 1),
            ("rd_addr", 2, 4),
            ("rn_addr", 0, 4),
            ("rm_addr", 0, 4),
            ("rs_addr", 14, 4),
            ("op2_shift_type", 0, 2),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(&instruction, &empty_candidate(), &HashSet::new())
        .expect("RSR should borrow registers even when every register and flag is live");

    assert_rendered_clean("no-free-register RSR", &assembly);
    assert!(assembly.starts_with("stmdb sp!, {"));
    assert!(assembly.contains("mov r2, "));
    assert!(assembly.lines().last().unwrap().starts_with("ldmia sp!, {"));
    assert!(!assembly.contains("lsl r2, r0, r14"));
    if command_available("arm-none-eabi-as") {
        assemble_scratch(&temp_root, &assembly);
    }
}

#[test]
fn scratch_replacement_uses_mul_mask_when_register_and_is_excluded() {
    let temp_root = temp_dir("arm32-scratch-rsr-mul-mask");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "move_s0_reg_op2",
        "mov_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 0, 1),
            ("rd_addr", 2, 4),
            ("rn_addr", 0, 4),
            ("rm_addr", 0, 4),
            ("rs_addr", 14, 4),
            ("op2_shift_type", 0, 2),
        ],
    );
    let mut candidate = empty_candidate();
    candidate.active_forms.insert(
        "multiply_ops_mul".to_string(),
        HashSet::from(["base".to_string()]),
    );

    let assembly = rewrite
        .scratch_replacement(&instruction, &candidate, &HashSet::new())
        .expect("RSR should use the supported multiply mask");
    assert_rendered_clean("multiply-mask RSR", &assembly);
    assert!(assembly.contains("mul "));
    assert!(assembly.contains("rsb "));
    assert!(
        assembly
            .lines()
            .filter(|line| line.starts_with("and "))
            .all(|line| line.contains('#'))
    );
    assert!(assembly.starts_with("stmdb sp!, {"));
    if command_available("arm-none-eabi-as") {
        assemble_scratch(&temp_root, &assembly);
    }
}

#[test]
fn scratch_replacement_materializes_non_move_rsr_without_another_rsr() {
    let temp_root = temp_dir("arm32-scratch-add-rsr");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "arithmetic_s0_reg_op2",
        "add_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 0, 1),
            ("rd_addr", 4, 4),
            ("rn_addr", 1, 4),
            ("rm_addr", 2, 4),
            ("rs_addr", 3, 4),
            ("op2_shift_type", 0, 2),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([5, 6, 7, 8], false),
        )
        .expect("ADD with a register shift should be fully lowered");
    assert_rendered_clean("ADD RSR", &assembly);
    assert!(assembly.contains("add r4, r1, "));
    assert!(!assembly.contains(", lsl r3"));
    if command_available("arm-none-eabi-as") {
        assemble_scratch(&temp_root, &assembly);
    }
}

#[test]
fn scratch_replacement_does_not_spill_when_rsr_uses_sp() {
    let temp_root = temp_dir("arm32-scratch-rsr-sp-input");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "move_s0_reg_op2",
        "mov_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 0, 1),
            ("rd_addr", 2, 4),
            ("rn_addr", 0, 4),
            ("rm_addr", 13, 4),
            ("rs_addr", 14, 4),
            ("op2_shift_type", 0, 2),
        ],
    );

    assert!(
        rewrite
            .scratch_replacement(&instruction, &empty_candidate(), &HashSet::new())
            .is_none()
    );
}

#[test]
fn scratch_replacement_preserve_variable_shift_uses_xor_select_steps() {
    let temp_root = temp_dir("arm32-scratch-rsr-xor-select");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "move_s0_reg_op2",
        "mov_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("op2_shift_type", 3, 2),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4, 5, 6], false),
        )
        .expect("flag-preserving move RSR replacement");

    assert_rendered_clean("preserve variable shift xor-select", &assembly);
    assert!(assembly.contains("eor r6, r3, r6"));
    assert!(assembly.contains("eor r3, r3, r6"));
    assert!(
        !assembly.contains("mvn"),
        "ROR preserve variable shift has no overflow fixup, so the stage should not use the old MVN-select sequence"
    );
}

#[test]
fn scratch_replacement_rewrites_logical_s_rsr_when_flags_are_outputs() {
    let temp_root = temp_dir("arm32-scratch-ands-rsr");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "data_processing",
        "ands_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 1, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 1, 4),
            ("rs_addr", 3, 4),
            ("op2_shift_type", 0, 2),
            ("rm_addr", 2, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs_with_flags([4, 5, 6, 7], [18]),
        )
        .expect("ANDS RSR replacement with live output flags");

    assert!(assembly.contains("movnes r4, r4, lsl #1"));
    assert!(assembly.contains("ands r0, r1, r4"));
    assert!(assembly.contains("mov r4, r2"));
    assert!(assembly.contains("and r5, r3, #255"));
    assert!(!assembly.contains("scratch_shift_loop"));
    assert!(!assembly.contains("movs r4, r2, lsl r3"));
    assert!(!assembly.contains("__scratch_t"));
}

#[test]
fn scratch_replacement_uses_exact_carry_loop_when_rsr_carry_is_live() {
    let temp_root = temp_dir("arm32-scratch-ands-rsr-carry");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "data_processing",
        "ands_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 1, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 1, 4),
            ("rs_addr", 3, 4),
            ("op2_shift_type", 0, 2),
            ("rm_addr", 2, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([4, 5], false),
        )
        .expect("ANDS RSR exact-carry replacement");

    assert!(assembly.contains("b .Ltailor_scratch_check_shift_"));
    assert!(assembly.contains("movs r4, r4, lsl #1"));
    assert!(assembly.contains("ands r0, r1, r4"));
    assert!(!assembly.contains("movs r4, r2, lsl r3"));
    assert!(!assembly.contains("__scratch_t"));
}

#[test]
fn scratch_replacement_prefers_barrel_exact_carry_with_three_scratch_and_loop_with_two() {
    for (shift, shift_name) in [(0, "lsl"), (1, "lsr"), (2, "asr"), (3, "ror")] {
        let temp_root = temp_dir(&format!("arm32-scratch-rsr-exact-{shift_name}"));
        let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
        let instruction = decoded_instruction(
            "data_processing",
            "ands_register_shifted_register",
            &[
                ("cond", 14, 4),
                ("set_flags", 1, 1),
                ("rd_addr", 0, 4),
                ("rn_addr", 1, 4),
                ("rs_addr", 3, 4),
                ("op2_shift_type", shift, 2),
                ("rm_addr", 2, 4),
            ],
        );

        let two_scratch = rewrite
            .scratch_replacement(
                &instruction,
                &empty_candidate(),
                &scratchable_regs([4, 5], false),
            )
            .unwrap_or_else(|| panic!("2-temp {shift_name} exact-C fallback should render"));
        assert_rendered_clean("2-temp exact-C RSR fallback", &two_scratch);
        assert!(two_scratch.contains("scratch_shift_loop"));
        assert!(two_scratch.contains(&format!("movs r4, r4, {shift_name} #1")));

        let three_scratch = rewrite
            .scratch_replacement(
                &instruction,
                &empty_candidate(),
                &scratchable_regs([4, 5, 6], false),
            )
            .unwrap_or_else(|| panic!("3-scratch {shift_name} exact-C barrel should render"));
        assert_rendered_clean("3-scratch exact-C RSR barrel", &three_scratch);
        assert!(!three_scratch.contains("scratch_shift_loop"));
        assert!(three_scratch.contains(&format!("movnes r4, r4, {shift_name} #1")));
        assert!(three_scratch.contains(&format!("movnes r4, r4, {shift_name} #16")));

        match shift_name {
            "lsl" => {
                assert!(!three_scratch.contains("scratch_gt32_shift"));
                assert!(three_scratch.contains("moveq r5, r2"));
                assert!(three_scratch.contains("movs r5, r5, lsr #1"));
            }
            "lsr" => {
                assert!(!three_scratch.contains("scratch_gt32_shift"));
                assert!(three_scratch.contains("moveq r5, r2"));
                assert!(three_scratch.contains("movs r5, r5, lsl #1"));
            }
            "asr" => {
                assert!(three_scratch.contains("movne r4, r2, asr #31"));
                assert!(three_scratch.contains("movnes r5, r2, lsl #1"));
            }
            "ror" => {
                assert!(three_scratch.contains("tst r5, #31"));
                assert!(three_scratch.contains("moveqs r5, r4, lsl #1"));
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn scratch_replacement_smoke_covers_multiply_long_multiply_and_store_families() {
    let temp_root = temp_dir("arm32-scratch-family-smoke");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let rich_scratch = scratchable_regs(4..=14, true);

    let cases = [
        (
            "mla",
            decoded_instruction(
                "multiply_ops_mul",
                "base",
                &[
                    ("cond", 14, 4),
                    ("do_mul_accum", 1, 1),
                    ("set_flags", 0, 1),
                    ("rd_addr", 0, 4),
                    ("rn_addr", 3, 4),
                    ("rs_addr", 2, 4),
                    ("rm_addr", 1, 4),
                ],
            ),
        ),
        (
            "umull",
            decoded_instruction(
                "multiply_ops_mull",
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_unsigned_mul", 0, 1),
                    ("do_mul_accum", 0, 1),
                    ("set_flags", 0, 1),
                    ("rdhi_addr", 1, 4),
                    ("rdlo_addr", 0, 4),
                    ("rn_addr", 3, 4),
                    ("rm_addr", 2, 4),
                ],
            ),
        ),
        (
            "smull",
            decoded_instruction(
                "multiply_ops_mull",
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_unsigned_mul", 1, 1),
                    ("do_mul_accum", 0, 1),
                    ("set_flags", 0, 1),
                    ("rdhi_addr", 1, 4),
                    ("rdlo_addr", 0, 4),
                    ("rn_addr", 3, 4),
                    ("rm_addr", 2, 4),
                ],
            ),
        ),
        (
            "umlal",
            decoded_instruction(
                "multiply_ops_mull",
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_unsigned_mul", 0, 1),
                    ("do_mul_accum", 1, 1),
                    ("set_flags", 0, 1),
                    ("rdhi_addr", 1, 4),
                    ("rdlo_addr", 0, 4),
                    ("rn_addr", 3, 4),
                    ("rm_addr", 2, 4),
                ],
            ),
        ),
        (
            "smlal",
            decoded_instruction(
                "multiply_ops_mull",
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_unsigned_mul", 1, 1),
                    ("do_mul_accum", 1, 1),
                    ("set_flags", 0, 1),
                    ("rdhi_addr", 1, 4),
                    ("rdlo_addr", 0, 4),
                    ("rn_addr", 3, 4),
                    ("rm_addr", 2, 4),
                ],
            ),
        ),
        (
            "stm",
            decoded_instruction(
                "block_store_ops",
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_pre_idx_block", 1, 1),
                    ("is_up_offset_block", 0, 1),
                    ("do_writeback_block", 1, 1),
                    ("rn_addr", 13, 4),
                    ("block_reglist", 0b111, 16),
                ],
            ),
        ),
    ];

    for (name, instruction) in cases {
        let assembly = rewrite
            .scratch_replacement(&instruction, &empty_candidate(), &rich_scratch)
            .unwrap_or_else(|| panic!("{name} should have a scratch replacement"));
        assert!(!assembly.contains('%'), "{name} left a placeholder");
        assert!(
            !assembly.contains("__scratch_t"),
            "{name} left a scratch temp marker"
        );
    }
}

#[test]
fn scratch_replacement_smull_output_can_be_recursively_replaced_via_umull() {
    let temp_root = temp_dir("arm32-scratch-recursive-smull");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let smull = decoded_instruction(
        "multiply_ops_mull",
        "base",
        &[
            ("cond", 14, 4),
            ("is_unsigned_mul", 1, 1),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rdhi_addr", 1, 4),
            ("rdlo_addr", 0, 4),
            ("rn_addr", 3, 4),
            ("rm_addr", 2, 4),
        ],
    );

    let smull_replacement = rewrite
        .scratch_replacement(
            &smull,
            &empty_candidate(),
            &scratchable_regs(std::iter::empty::<u8>(), true),
        )
        .expect("zero-temp SMULL sign-fix replacement");
    assert!(smull_replacement.contains("umull r0, r1, r2, r3"));

    let interior_umull = decoded_instruction(
        "multiply_ops_mull",
        "base",
        &[
            ("cond", 14, 4),
            ("is_unsigned_mul", 0, 1),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rdhi_addr", 1, 4),
            ("rdlo_addr", 0, 4),
            ("rn_addr", 3, 4),
            ("rm_addr", 2, 4),
        ],
    );
    let umull_replacement = rewrite
        .scratch_replacement(
            &interior_umull,
            &empty_candidate(),
            &scratchable_regs(4..=12, true),
        )
        .expect("recursive UMULL replacement");
    assert!(umull_replacement.contains("mul "));
    assert!(!umull_replacement.contains("umull r0, r1, r2, r3"));
}

#[test]
fn scratch_replacement_lowers_ldm_to_scalar_loads_with_writeback() {
    let temp_root = temp_dir("arm32-scratch-ldm");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "block_load_ops",
        "base",
        &[
            ("cond", 14, 4),
            ("is_pre_idx_block", 0, 1),
            ("is_up_offset_block", 1, 1),
            ("do_writeback_block", 1, 1),
            ("rn_addr", 13, 4),
            ("block_reglist", 0b111, 16),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4, 5], true),
        )
        .expect("ldm replacement");

    assert!(assembly.contains("ldr r0, [r13, #0]"));
    assert!(assembly.contains("ldr r1, [r13, #4]"));
    assert!(assembly.contains("ldr r2, [r13, #8]"));
    assert!(assembly.contains("add r13, r13, #12"));
}

#[test]
fn scratch_replacement_rewrites_mla_without_free_registers() {
    let temp_root = temp_dir("arm32-scratch-mla-inplace");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mul",
        "base",
        &[
            ("cond", 14, 4),
            ("do_mul_accum", 1, 1),
            ("set_flags", 0, 1),
            ("rd_addr", 6, 4),
            ("rn_addr", 8, 4),
            ("rs_addr", 10, 4),
            ("rm_addr", 1, 4),
        ],
    );

    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([], false),
        )
        .expect("MLA should use its distinct destination without a temporary");
    assert_eq!(assembly, "mul r6, r1, r10\nadd r6, r6, r8");
}

#[test]
fn scratch_replacement_mul_matrix_covers_flags_predicates_and_budgets() {
    let temp_root = temp_dir("arm32-scratch-mul-matrix");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let flag_profiles = flag_profiles();
    let mut saw_predicated = false;
    let mut saw_flag_suffix = false;
    let mut saw_low_temp_loop = false;
    let mut saw_mla = false;

    for accumulate in [false, true] {
        for set_flags in [false, true] {
            for cond in [14, 0] {
                for profile in &flag_profiles {
                    for budget in 0..=6 {
                        let instruction = decoded_instruction(
                            "multiply_ops_mul",
                            "base",
                            &[
                                ("cond", cond, 4),
                                ("do_mul_accum", accumulate as u128, 1),
                                ("set_flags", set_flags as u128, 1),
                                ("rd_addr", 0, 4),
                                ("rn_addr", 3, 4),
                                ("rs_addr", 2, 4),
                                ("rm_addr", 1, 4),
                            ],
                        );
                        let scratchable = scratchable_budget(budget, profile);
                        let assembly = rewrite.scratch_replacement(
                            &instruction,
                            &empty_candidate(),
                            &scratchable,
                        );
                        let required_budget = if accumulate {
                            1
                        } else if profile.has_live_flags() {
                            3
                        } else {
                            2
                        };

                        if budget >= required_budget {
                            assert!(
                                assembly.is_some(),
                                "expected mul/mla replacement for accumulate={accumulate} set_flags={set_flags} cond={cond} profile={} budget={budget}",
                                profile.name
                            );
                        }

                        let Some(assembly) = assembly else {
                            continue;
                        };
                        assert_rendered_clean("mul matrix", &assembly);
                        assert_predication_shape(cond, &assembly);

                        if cond != 14 {
                            saw_predicated = true;
                        }
                        if set_flags && profile.has_live_flags() {
                            assert!(
                                assembly.contains("tst r0, r0"),
                                "live MUL/MLA flag output should be synthesized with an NZ suffix for profile {}",
                                profile.name
                            );
                            saw_flag_suffix = true;
                        }
                        if !accumulate && !profile.has_live_flags() && budget == 2 {
                            assert!(
                                assembly.contains("scratch_mul_loop"),
                                "low-budget dead-flag MUL should use the loop template"
                            );
                            saw_low_temp_loop = true;
                        }
                        if accumulate {
                            assert!(assembly.contains("mul "));
                            assert!(
                                assembly.contains("add r0,") || assembly.contains("adds r0,"),
                                "MLA replacement should add the accumulator:\n{assembly}"
                            );
                            saw_mla = true;
                        }
                    }
                }
            }
        }
    }

    assert!(saw_predicated);
    assert!(saw_flag_suffix);
    assert!(saw_low_temp_loop);
    assert!(saw_mla);
}

#[test]
fn scratch_replacement_mull_matrix_covers_variants_flags_predicates_and_budgets() {
    let temp_root = temp_dir("arm32-scratch-mull-matrix");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let flag_profiles = flag_profiles();
    let mut saw_variants = HashSet::new();
    let mut saw_predicated = false;
    let mut saw_flag_suffix = false;
    let mut saw_zero_temp_smull = false;
    let mut high_budget_successes = 0;

    for (variant, is_unsigned_mul_bit, accumulate) in [
        ("umull", 0, false),
        ("smull", 1, false),
        ("umlal", 0, true),
        ("smlal", 1, true),
    ] {
        for set_flags in [false, true] {
            for cond in [14, 0] {
                for profile in &flag_profiles {
                    for budget in [0, 1, 2, 3, 4, 5, 6, 9, 10, 11] {
                        let instruction = decoded_instruction(
                            "multiply_ops_mull",
                            "base",
                            &[
                                ("cond", cond, 4),
                                ("is_unsigned_mul", is_unsigned_mul_bit, 1),
                                ("do_mul_accum", accumulate as u128, 1),
                                ("set_flags", set_flags as u128, 1),
                                ("rdhi_addr", 1, 4),
                                ("rdlo_addr", 0, 4),
                                ("rn_addr", 3, 4),
                                ("rm_addr", 2, 4),
                            ],
                        );
                        let scratchable = scratchable_budget(budget, profile);
                        let assembly = rewrite
                            .scratch_replacement(&instruction, &empty_candidate(), &scratchable)
                            .unwrap_or_else(|| panic!(
                                "expected {variant} replacement for budget={budget} set_flags={set_flags} cond={cond} profile={}",
                                profile.name
                            ));

                        if budget == 11 {
                            high_budget_successes += 1;
                        }

                        assert_rendered_clean(variant, &assembly);
                        assert_predication_shape(cond, &assembly);
                        saw_variants.insert(variant);

                        if cond != 14 {
                            saw_predicated = true;
                        }
                        if set_flags && profile.has_live_flags() {
                            assert!(
                                assembly.contains("tst "),
                                "live {variant} flag output should append the 64-bit NZ suffix for profile {}",
                                profile.name
                            );
                            saw_flag_suffix = true;
                        }
                        if variant == "smull"
                            && !accumulate
                            && !set_flags
                            && !profile.has_live_flags()
                            && budget == 0
                        {
                            assert!(assembly.contains("umull r0, r1, r2, r3"));
                            saw_zero_temp_smull = true;
                        }
                    }
                }
            }
        }
    }

    assert_eq!(saw_variants.len(), 4);
    assert!(saw_predicated);
    assert!(saw_flag_suffix);
    assert!(saw_zero_temp_smull);
    assert_eq!(high_budget_successes, 4 * 2 * 2 * flag_profiles.len());
}

#[test]
fn scratch_replacement_rsr_matrix_covers_ops_shifts_flags_and_budgets() {
    let temp_root = temp_dir("arm32-scratch-rsr-matrix");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let flag_profiles = flag_profiles();
    let cases = [
        RsrCase::new("add_register_shifted_register", false, RsrKind::Arithmetic),
        RsrCase::new("add_register_shifted_register", true, RsrKind::Arithmetic),
        RsrCase::new("sub_register_shifted_register", true, RsrKind::Arithmetic),
        RsrCase::new("adc_register_shifted_register", false, RsrKind::CarryRead),
        RsrCase::new("sbc_register_shifted_register", false, RsrKind::CarryRead),
        RsrCase::new("and_register_shifted_register", false, RsrKind::Logical),
        RsrCase::new("and_register_shifted_register", true, RsrKind::Logical),
        RsrCase::new("eor_register_shifted_register", true, RsrKind::Logical),
        RsrCase::new("orr_register_shifted_register", true, RsrKind::Logical),
        RsrCase::new("bic_register_shifted_register", true, RsrKind::Logical),
        RsrCase::new("mov_register_shifted_register", false, RsrKind::Move),
        RsrCase::new("mov_register_shifted_register", true, RsrKind::Move),
        RsrCase::new("mvn_register_shifted_register", true, RsrKind::Move),
        RsrCase::new("tst_register_shifted_register", true, RsrKind::LogicalTest),
        RsrCase::new("teq_register_shifted_register", true, RsrKind::LogicalTest),
        RsrCase::new(
            "cmp_register_shifted_register",
            true,
            RsrKind::ArithmeticTest,
        ),
        RsrCase::new(
            "cmn_register_shifted_register",
            true,
            RsrKind::ArithmeticTest,
        ),
    ];
    let mut saw_exact_logical_s = false;
    let mut saw_dead_test_removed = false;
    let mut saw_preserving_variable_shift = false;
    let mut high_budget_successes = 0;

    for case in cases {
        for shift in 0..=3 {
            for profile in &flag_profiles {
                for budget in 0..=5 {
                    let instruction = decoded_instruction(
                        "data_processing",
                        case.form_name,
                        &[
                            ("cond", 14, 4),
                            ("set_flags", case.set_flags as u128, 1),
                            ("rd_addr", 0, 4),
                            ("rn_addr", 1, 4),
                            ("rs_addr", 3, 4),
                            ("op2_shift_type", shift, 2),
                            ("rm_addr", 2, 4),
                        ],
                    );
                    let scratchable = scratchable_budget(budget, profile);
                    let assembly =
                        rewrite.scratch_replacement(&instruction, &empty_candidate(), &scratchable);

                    if budget == 5 {
                        assert!(
                            assembly.is_some(),
                            "expected high-budget RSR replacement for form={} set_flags={} shift={shift} profile={}",
                            case.form_name,
                            case.set_flags,
                            profile.name
                        );
                        high_budget_successes += 1;
                    }

                    if case.needs_exact_logical_s_carry() && profile.has_live_flags() && budget == 1
                    {
                        assert!(
                            assembly
                                .as_ref()
                                .is_some_and(|text| text.contains("stmdb sp!")),
                            "one free register should spill a second temporary for {}",
                            case.form_name
                        );
                    }

                    let Some(assembly) = assembly else {
                        continue;
                    };
                    assert_rendered_clean(case.form_name, &assembly);

                    if case.needs_exact_logical_s_carry() && profile.has_live_flags() && budget >= 3
                    {
                        assert!(!assembly.contains("scratch_shift_loop"));
                        assert!(assembly.contains("movnes r4, r4,"));
                        assert!(!assembly.contains(", r2, lsl r3"));
                        saw_exact_logical_s = true;
                    }
                    if case.needs_exact_logical_s_carry() && profile.has_live_flags() && budget == 2
                    {
                        assert!(assembly.contains("scratch_shift_loop"));
                        assert!(assembly.contains("movs r4, r4,"));
                        assert!(!assembly.contains(", r2, lsl r3"));
                        saw_exact_logical_s = true;
                    }
                    if case.kind == RsrKind::LogicalTest && !profile.has_live_flags() {
                        assert_eq!(
                            assembly, "@ scratch replacement: dead instruction removed",
                            "dead logical/test flag output should be removable"
                        );
                        saw_dead_test_removed = true;
                    }
                    if case.kind == RsrKind::Move
                        && !case.set_flags
                        && profile.has_live_flags()
                        && budget == 4
                    {
                        assert!(assembly.contains("and r5, r3, #255"));
                        saw_preserving_variable_shift = true;
                    }
                }
            }
        }
    }

    assert!(saw_exact_logical_s);
    assert!(saw_dead_test_removed);
    assert!(saw_preserving_variable_shift);
    assert_eq!(high_budget_successes, cases.len() * 4 * flag_profiles.len());
}

#[test]
fn scratch_replacement_block_transfer_matrix_covers_modes_writeback_flags_and_predicates() {
    let temp_root = temp_dir("arm32-scratch-block-matrix");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let flag_profiles = flag_profiles();
    let mut saw_writeback = false;
    let mut saw_no_writeback = false;
    let mut saw_predicated = false;

    for is_load in [true, false] {
        for pre_index in [false, true] {
            for up in [false, true] {
                for writeback in [false, true] {
                    for cond in [14, 0] {
                        for mask in [0b0001, 0b0101, 0b1010, 0b0111] {
                            for profile in &flag_profiles {
                                for budget in [0, 1, 3] {
                                    let instruction = decoded_instruction(
                                        if is_load {
                                            "block_load_ops"
                                        } else {
                                            "block_store_ops"
                                        },
                                        "base",
                                        &[
                                            ("cond", cond, 4),
                                            ("is_pre_idx_block", pre_index as u128, 1),
                                            ("is_up_offset_block", up as u128, 1),
                                            ("do_writeback_block", writeback as u128, 1),
                                            ("rn_addr", 13, 4),
                                            ("block_reglist", mask, 16),
                                        ],
                                    );
                                    let scratchable = scratchable_budget(budget, profile);
                                    let assembly = rewrite
                                        .scratch_replacement(
                                            &instruction,
                                            &empty_candidate(),
                                            &scratchable,
                                        )
                                        .unwrap_or_else(|| {
                                            panic!(
                                                "expected block replacement is_load={is_load} pre={pre_index} up={up} writeback={writeback} cond={cond} mask={mask:#x} profile={} budget={budget}",
                                                profile.name
                                            )
                                        });

                                    assert_rendered_clean("block transfer matrix", &assembly);
                                    assert_predication_shape(cond, &assembly);
                                    if cond != 14 {
                                        saw_predicated = true;
                                    }

                                    let registers = reglist_registers(mask as u16);
                                    let start_offset =
                                        expected_block_start_offset(registers.len(), pre_index, up);
                                    for (idx, reg) in registers.iter().enumerate() {
                                        let expected = format!(
                                            "{} r{}, [r13, #{}]",
                                            if is_load { "ldr" } else { "str" },
                                            reg,
                                            start_offset + idx as i32 * 4
                                        );
                                        assert_contains_line(&assembly, &expected);
                                    }

                                    let byte_count = registers.len() * 4;
                                    let writeback_line = format!(
                                        "{} r13, r13, #{}",
                                        if up { "add" } else { "sub" },
                                        byte_count
                                    );
                                    if writeback {
                                        assert_contains_line(&assembly, &writeback_line);
                                        saw_writeback = true;
                                    } else {
                                        assert!(
                                            !assembly.lines().any(|line| {
                                                line.trim() == "add r13, r13, #4"
                                                    || line.trim() == "add r13, r13, #8"
                                                    || line.trim() == "add r13, r13, #12"
                                                    || line.trim() == "sub r13, r13, #4"
                                                    || line.trim() == "sub r13, r13, #8"
                                                    || line.trim() == "sub r13, r13, #12"
                                            }),
                                            "no-writeback block transfer should not update base"
                                        );
                                        saw_no_writeback = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    assert!(saw_writeback);
    assert!(saw_no_writeback);
    assert!(saw_predicated);
}

#[test]
fn scratch_replacement_rejects_unsafe_block_transfer_cases() {
    let temp_root = temp_dir("arm32-scratch-block-reject");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let unsafe_cases = [
        ("empty reglist", 13, 0),
        ("base in reglist", 13, 1 << 13),
        ("pc in reglist", 13, 1 << 15),
        ("pc base", 15, 0b11),
    ];

    for is_load in [true, false] {
        for (name, base, reglist) in unsafe_cases {
            let instruction = decoded_instruction(
                if is_load {
                    "block_load_ops"
                } else {
                    "block_store_ops"
                },
                "base",
                &[
                    ("cond", 14, 4),
                    ("is_pre_idx_block", 0, 1),
                    ("is_up_offset_block", 1, 1),
                    ("do_writeback_block", 1, 1),
                    ("rn_addr", base, 4),
                    ("block_reglist", reglist, 16),
                ],
            );

            assert!(
                rewrite
                    .scratch_replacement(
                        &instruction,
                        &empty_candidate(),
                        &scratchable_regs(4..=14, true),
                    )
                    .is_none(),
                "{name} should be rejected for {}",
                if is_load { "ldm" } else { "stm" }
            );
        }
    }
}

#[test]
fn scratch_replacement_deterministic_fuzz_covers_aliases_hazards_and_profiles() {
    let temp_root = temp_dir("arm32-scratch-deterministic-fuzz");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let flag_profiles = flag_profiles();
    let rsr_cases = [
        RsrCase::new("add_register_shifted_register", false, RsrKind::Arithmetic),
        RsrCase::new("add_register_shifted_register", true, RsrKind::Arithmetic),
        RsrCase::new("adc_register_shifted_register", false, RsrKind::CarryRead),
        RsrCase::new("and_register_shifted_register", true, RsrKind::Logical),
        RsrCase::new("mov_register_shifted_register", false, RsrKind::Move),
        RsrCase::new("mov_register_shifted_register", true, RsrKind::Move),
        RsrCase::new("tst_register_shifted_register", true, RsrKind::LogicalTest),
        RsrCase::new(
            "cmp_register_shifted_register",
            true,
            RsrKind::ArithmeticTest,
        ),
    ];
    let mut rng = DeterministicRng::new(0x5eed_5eed_cafe_f00d);
    let mut rendered_count = 0;

    for _ in 0..768 {
        let profile = flag_profiles[rng.index(flag_profiles.len())];
        let budget = rng.index(12);
        let cond = [14, 0, 1, 10, 13][rng.index(5)] as u128;
        let scratchable = scratchable_budget(budget, &profile);
        let instruction = match rng.index(4) {
            0 => decoded_instruction(
                "multiply_ops_mul",
                "base",
                &[
                    ("cond", cond, 4),
                    ("do_mul_accum", rng.bit() as u128, 1),
                    ("set_flags", rng.bit() as u128, 1),
                    ("rd_addr", rng.reg_or_pc() as u128, 4),
                    ("rn_addr", rng.reg_or_pc() as u128, 4),
                    ("rs_addr", rng.reg_or_pc() as u128, 4),
                    ("rm_addr", rng.reg_or_pc() as u128, 4),
                ],
            ),
            1 => decoded_instruction(
                "multiply_ops_mull",
                "base",
                &[
                    ("cond", cond, 4),
                    ("is_unsigned_mul", rng.bit() as u128, 1),
                    ("do_mul_accum", rng.bit() as u128, 1),
                    ("set_flags", rng.bit() as u128, 1),
                    ("rdhi_addr", rng.reg_or_pc() as u128, 4),
                    ("rdlo_addr", rng.reg_or_pc() as u128, 4),
                    ("rn_addr", rng.reg_or_pc() as u128, 4),
                    ("rm_addr", rng.reg_or_pc() as u128, 4),
                ],
            ),
            2 => {
                let case = rsr_cases[rng.index(rsr_cases.len())];
                decoded_instruction(
                    "data_processing",
                    case.form_name,
                    &[
                        ("cond", cond, 4),
                        ("set_flags", case.set_flags as u128, 1),
                        ("rd_addr", rng.reg_or_pc() as u128, 4),
                        ("rn_addr", rng.reg_or_pc() as u128, 4),
                        ("rs_addr", rng.reg_or_pc() as u128, 4),
                        ("op2_shift_type", rng.index(4) as u128, 2),
                        ("rm_addr", rng.reg_or_pc() as u128, 4),
                    ],
                )
            }
            _ => {
                let load = rng.bit();
                let reglist =
                    [0, 0b0001, 0b0011, 0b0101, 0b1010, 1 << 13, 1 << 15, 0b0111][rng.index(8)];
                decoded_instruction(
                    if load {
                        "block_load_ops"
                    } else {
                        "block_store_ops"
                    },
                    "base",
                    &[
                        ("cond", cond, 4),
                        ("is_pre_idx_block", rng.bit() as u128, 1),
                        ("is_up_offset_block", rng.bit() as u128, 1),
                        ("do_writeback_block", rng.bit() as u128, 1),
                        ("rn_addr", rng.reg_or_pc() as u128, 4),
                        ("block_reglist", reglist, 16),
                    ],
                )
            }
        };

        let Some(assembly) =
            rewrite.scratch_replacement(&instruction, &empty_candidate(), &scratchable)
        else {
            continue;
        };

        assert_rendered_clean("deterministic scratch fuzz", &assembly);
        assert_predication_shape(cond, &assembly);
        rendered_count += 1;
    }

    assert!(
        rendered_count > 100,
        "fuzz should render plenty of valid combinations; got {rendered_count}"
    );
}

#[test]
#[ignore = "requires arm-none-eabi-as; opt-in syntax check for rendered scratch assembly"]
fn scratch_replacement_rendered_mul_assembles_with_arm_toolchain() {
    if !command_available("arm-none-eabi-as") {
        eprintln!("skipping test: arm-none-eabi-as is required");
        return;
    }

    let temp_root = temp_dir("arm32-scratch-assemble");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "multiply_ops_mul",
        "base",
        &[
            ("cond", 14, 4),
            ("do_mul_accum", 0, 1),
            ("set_flags", 0, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 0, 4),
            ("rs_addr", 2, 4),
            ("rm_addr", 1, 4),
        ],
    );
    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([3, 4], true),
        )
        .expect("mul replacement");

    assemble_scratch(&temp_root, &assembly);
}

#[test]
#[ignore = "requires arm-none-eabi-as; opt-in syntax check for exact-carry RSR scratch assembly"]
fn scratch_replacement_rendered_logical_s_rsr_exact_carry_loop_assembles_with_arm_toolchain() {
    if !command_available("arm-none-eabi-as") {
        eprintln!("skipping test: arm-none-eabi-as is required");
        return;
    }

    let temp_root = temp_dir("arm32-scratch-rsr-carry-assemble");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "data_processing",
        "ands_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 1, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 1, 4),
            ("rs_addr", 3, 4),
            ("op2_shift_type", 0, 2),
            ("rm_addr", 2, 4),
        ],
    );
    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([4, 5], false),
        )
        .expect("ANDS RSR exact-carry replacement");

    assemble_scratch(&temp_root, &assembly);
}

#[test]
#[ignore = "requires arm-none-eabi-as; opt-in syntax check for barrel exact-carry RSR scratch assembly"]
fn scratch_replacement_rendered_logical_s_rsr_barrel_exact_carry_assembles_with_arm_toolchain() {
    if !command_available("arm-none-eabi-as") {
        eprintln!("skipping test: arm-none-eabi-as is required");
        return;
    }

    let temp_root = temp_dir("arm32-scratch-rsr-carry-barrel-assemble");
    let mut rewrite = Arm32Rewrite::new(temp_root.join("newlib"), &temp_root);
    let instruction = decoded_instruction(
        "data_processing",
        "ands_register_shifted_register",
        &[
            ("cond", 14, 4),
            ("set_flags", 1, 1),
            ("rd_addr", 0, 4),
            ("rn_addr", 1, 4),
            ("rs_addr", 3, 4),
            ("op2_shift_type", 3, 2),
            ("rm_addr", 2, 4),
        ],
    );
    let assembly = rewrite
        .scratch_replacement(
            &instruction,
            &empty_candidate(),
            &scratchable_regs([4, 5, 6], false),
        )
        .expect("barrel exact-carry RSR replacement");

    assert!(assembly.contains("movnes r4, r4, ror #1"));
    assert!(!assembly.contains("scratch_shift_loop"));
    assemble_scratch(&temp_root, &assembly);
}

#[test]
#[ignore = "patches and builds newlib; requires the arm-none-eabi toolchain"]
fn library_files_returns_all_newlib_build_assembly_outputs() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let rewrite = Arm32Rewrite::new(
        repo_root.join("examples/arm32/newlib"),
        repo_root.join("examples/arm32"),
    );

    let library_files = rewrite.library_files();
    let expected_files = find_assembly_files(&repo_root.join("examples/arm32/build-newlib"));

    assert!(
        library_files.len() > 10,
        "expected more than 10 generated assembly files, got {}",
        library_files.len()
    );

    assert_eq!(
        paths_as_relative_set(&repo_root, &library_files),
        paths_as_relative_set(&repo_root, &expected_files)
    );
}

fn find_assembly_files(build_dir: &Path) -> Vec<PathBuf> {
    let output = Command::new("find")
        .arg(build_dir)
        .arg("-type")
        .arg("f")
        .arg("-name")
        .arg("*.s")
        .arg("-print0")
        .output()
        .expect("failed to list generated assembly files with find");

    assert!(
        output.status.success(),
        "find failed with status {}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );

    output
        .stdout
        .split(|byte| *byte == 0)
        .filter(|path| !path.is_empty())
        .map(|path| PathBuf::from(String::from_utf8_lossy(path).into_owned()))
        .collect()
}

fn paths_as_relative_set(repo_root: &Path, paths: &[PathBuf]) -> BTreeSet<PathBuf> {
    paths
        .iter()
        .map(|path| path.strip_prefix(repo_root).unwrap_or(path).to_path_buf())
        .collect()
}

fn command_available(command: &str) -> bool {
    Command::new(command)
        .arg("--version")
        .output()
        .is_ok_and(|output| output.status.success())
}

fn assemble_scratch(temp_root: &Path, assembly: &str) {
    let source_path = temp_root.join("scratch.s");
    let object_path = temp_root.join("scratch.o");
    fs::write(
        &source_path,
        format!(".syntax unified\n.arm\n.global _start\n_start:\n{assembly}\n"),
    )
    .expect("write scratch assembly");

    let output = Command::new("arm-none-eabi-as")
        .arg("-march=armv4t")
        .arg("-o")
        .arg(&object_path)
        .arg(&source_path)
        .output()
        .expect("run arm-none-eabi-as");

    assert!(
        output.status.success(),
        "assembler failed with status {}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
}

fn temp_dir(prefix: &str) -> PathBuf {
    let mut path = env::temp_dir();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time should be after unix epoch")
        .as_nanos();
    path.push(format!("{prefix}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&path).expect("create temp dir");
    path
}

fn arch_register(identifier: u8) -> ArchitecturalRegister {
    ArchitecturalRegister {
        identifier,
        identifier_width: 4,
        width: 32,
    }
}

fn flag_register(identifier: u8) -> ArchitecturalRegister {
    ArchitecturalRegister {
        identifier,
        identifier_width: 5,
        width: 1,
    }
}

fn scratchable_regs(
    gprs: impl IntoIterator<Item = u8>,
    include_flags: bool,
) -> HashSet<ArchitecturalRegister> {
    let flag_ids = if include_flags {
        vec![16, 17, 18, 19]
    } else {
        Vec::new()
    };
    scratchable_regs_with_flags(gprs, flag_ids)
}

fn scratchable_regs_with_flags(
    gprs: impl IntoIterator<Item = u8>,
    flags: impl IntoIterator<Item = u8>,
) -> HashSet<ArchitecturalRegister> {
    let mut regs = gprs.into_iter().map(arch_register).collect::<HashSet<_>>();
    regs.extend(flags.into_iter().map(flag_register));
    regs
}

#[derive(Debug, Clone, Copy)]
struct FlagProfile {
    name: &'static str,
    scratchable_flags: &'static [u8],
}

impl FlagProfile {
    fn has_live_flags(self) -> bool {
        (16..=19).any(|flag| !self.scratchable_flags.contains(&flag))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RsrKind {
    Arithmetic,
    CarryRead,
    Logical,
    Move,
    LogicalTest,
    ArithmeticTest,
}

#[derive(Debug, Clone, Copy)]
struct RsrCase {
    form_name: &'static str,
    set_flags: bool,
    kind: RsrKind,
}

impl RsrCase {
    const fn new(form_name: &'static str, set_flags: bool, kind: RsrKind) -> Self {
        Self {
            form_name,
            set_flags,
            kind,
        }
    }

    fn needs_exact_logical_s_carry(self) -> bool {
        self.set_flags
            && matches!(
                self.kind,
                RsrKind::Logical | RsrKind::Move | RsrKind::LogicalTest
            )
    }
}

#[derive(Debug, Clone, Copy)]
struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.state
    }

    fn index(&mut self, limit: usize) -> usize {
        (self.next() as usize) % limit
    }

    fn bit(&mut self) -> bool {
        self.index(2) == 1
    }

    fn reg_or_pc(&mut self) -> u8 {
        self.index(16) as u8
    }
}

fn flag_profiles() -> Vec<FlagProfile> {
    vec![
        FlagProfile {
            name: "all_dead",
            scratchable_flags: &[16, 17, 18, 19],
        },
        FlagProfile {
            name: "all_live",
            scratchable_flags: &[],
        },
        FlagProfile {
            name: "nz_dead_cv_live",
            scratchable_flags: &[16, 17],
        },
        FlagProfile {
            name: "c_dead_nzv_live",
            scratchable_flags: &[18],
        },
    ]
}

fn scratchable_budget(budget: usize, profile: &FlagProfile) -> HashSet<ArchitecturalRegister> {
    scratchable_regs_with_flags(
        (4u8..15).take(budget),
        profile.scratchable_flags.iter().copied(),
    )
}

fn assert_rendered_clean(context: &str, assembly: &str) {
    assert!(
        !assembly.contains('%'),
        "{context} left an unsubstituted placeholder:\n{assembly}"
    );
    assert!(
        !assembly.contains("__scratch_t"),
        "{context} left a scratch temp marker:\n{assembly}"
    );
}

fn assert_predication_shape(cond: u128, assembly: &str) {
    if cond == 14 || assembly == "@ scratch replacement: dead instruction removed" {
        return;
    }

    assert!(
        assembly.starts_with(inverse_branch_prefix(cond)),
        "predicated replacement should start with inverse branch for cond={cond}:\n{assembly}"
    );
    assert!(
        assembly.trim_end().ends_with(':'),
        "predicated replacement should end with the guard label:\n{assembly}"
    );
}

fn inverse_branch_prefix(cond: u128) -> &'static str {
    match cond {
        0 => "bne .Ltailor_scratch_done_",
        1 => "beq .Ltailor_scratch_done_",
        2 => "bcc .Ltailor_scratch_done_",
        3 => "bcs .Ltailor_scratch_done_",
        4 => "bpl .Ltailor_scratch_done_",
        5 => "bmi .Ltailor_scratch_done_",
        6 => "bvc .Ltailor_scratch_done_",
        7 => "bvs .Ltailor_scratch_done_",
        8 => "bls .Ltailor_scratch_done_",
        9 => "bhi .Ltailor_scratch_done_",
        10 => "blt .Ltailor_scratch_done_",
        11 => "bge .Ltailor_scratch_done_",
        12 => "ble .Ltailor_scratch_done_",
        13 => "bgt .Ltailor_scratch_done_",
        _ => panic!("unsupported test cond {cond}"),
    }
}

fn assert_contains_line(assembly: &str, expected: &str) {
    assert!(
        assembly.lines().any(|line| line.trim() == expected),
        "expected line `{expected}` in:\n{assembly}"
    );
}

fn reglist_registers(reglist: u16) -> Vec<u8> {
    (0..16)
        .filter(|reg| (reglist & (1 << reg)) != 0)
        .map(|reg| reg as u8)
        .collect()
}

fn expected_block_start_offset(count: usize, pre_index: bool, up: bool) -> i32 {
    let byte_count = count as i32 * 4;
    match (up, pre_index) {
        (true, true) => 4,
        (true, false) => 0,
        (false, true) => -byte_count,
        (false, false) => -byte_count + 4,
    }
}

fn empty_candidate() -> ISACandidate {
    ISACandidate {
        valid_field_uses: HashMap::new(),
        active_forms: HashMap::new(),
    }
}

fn decoded_instruction(
    name: &str,
    form_name: &str,
    fields: &[(&str, u128, usize)],
) -> DecodedInstruction {
    DecodedInstruction {
        name: name.to_string(),
        form: InstructionForm::new(form_name),
        bits: Vec::new(),
        fields: fields
            .iter()
            .map(|(name, value, width)| DecodedField {
                name: Some((*name).to_string()),
                value: bit_pattern(*value, *width),
                merge_mode: MergeMode::Uses,
                is_immediate: false,
                is_register_read: false,
                is_register_write: false,
            })
            .collect(),
        branch_instruction: None,
        mem_addr: 0,
        static_instruction: false,
        scratch_rewriteable: false,
        assembly_line: 0,
    }
}

fn bit_pattern(value: u128, width: usize) -> BitPattern {
    BitPattern::new(
        (0..width)
            .rev()
            .map(|idx| {
                if ((value >> idx) & 1) == 0 {
                    Bit::Low
                } else {
                    Bit::High
                }
            })
            .collect(),
    )
}

#[test]
fn assembly_preprocessing_is_idempotent_and_line_replacement_uses_source_ids() {
    let root = temp_dir("arm32-source-markers");
    let assembly = root.join("main.s");
    fs::write(&assembly, ".text\nentry:\n\tmov r0, #1\n\tadd r0, r0, #2\n").expect("write fixture");
    let mut rewrite = Arm32Rewrite::new(root.join("newlib"), &root);
    rewrite.asm_preproc(&assembly, &vec![]);
    let first = fs::read_to_string(&assembly).unwrap();
    assert_eq!(first.matches(".global __tailor_src_").count(), 2);
    assert!(rewrite.source_line(0).contains("mov r0, #1"));
    rewrite.asm_preproc(&assembly, &vec![]);
    let second = fs::read_to_string(&assembly).unwrap();
    assert_eq!(first, second);
    rewrite.replace_assembly_line(0, "mov r0, #9".into(), &assembly);
    let changed = fs::read_to_string(&assembly).unwrap();
    assert!(changed.contains("entry:\n"));
    assert!(changed.contains("mov r0, #9"));
    assert!(!changed.contains("mov r0, #1"));
}

#[test]
fn block_replacement_preserves_labels_and_directives_between_instructions() {
    use isa_minimization::program_analysis::BasicBlock;
    let root = temp_dir("arm32-block-edit");
    let assembly = root.join("main.s");
    fs::write(
        &assembly,
        ".text\nentry:\n\tmov r0, #1\n\t.p2align 2\n\tadd r0, r0, #2\n",
    )
    .expect("write fixture");
    let mut rewrite = Arm32Rewrite::new(root.join("newlib"), &root);
    rewrite.asm_preproc(&assembly, &vec![]);
    let mut first = decoded_instruction("move", "base", &[]);
    first.assembly_line = 0;
    let mut second = decoded_instruction("add", "base", &[]);
    second.assembly_line = 1;
    let block = BasicBlock {
        start_instruction_idx: 0,
        live_in_regs: HashSet::new(),
        read_regs: HashSet::new(),
        consumed_registers: HashSet::new(),
        live_out_regs: HashSet::new(),
        next_blocks: vec![],
        instructions: vec![first, second],
    };
    rewrite.replace_assembly(&block, "mov r0, #3".into(), &assembly);
    let changed = fs::read_to_string(&assembly).unwrap();
    assert!(changed.contains("entry:\n"));
    assert!(changed.contains(".p2align 2"));
    assert!(changed.contains("mov r0, #3"));
    assert!(!changed.contains("add r0, r0, #2"));
    rewrite.asm_preproc(&assembly, &vec![]);
    assert_eq!(
        fs::read_to_string(&assembly)
            .unwrap()
            .matches(".global __tailor_src_")
            .count(),
        1
    );
}
