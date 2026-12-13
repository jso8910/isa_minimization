use isa_minimization::arm32::definitions as arm32;

use std::collections::{HashMap, HashSet};

use isa_minimization::bit::BitPattern;
use isa_minimization::isa_optimization::{ISACandidate, IsaOptimizationManager};
use isa_minimization::isa_specification::{
    DecodedInstruction, FieldUses, ISA, StackDirection, StackPointer,
};
use rand::{SeedableRng, rngs::StdRng};

fn arm32_isa() -> ISA {
    ISA {
        registers: arm32::registers(),
        instructions: arm32::instructions(),
        sp: StackPointer {
            register: arm32::gpr(12),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: arm32::gpr(15),
    }
}

#[test]
fn arm32_pc_relative_load_form_decodes_static() {
    let isa = arm32_isa();
    let decoded = DecodedInstruction::decode_program_str("11100101100111110000000000000000", &isa)
        .expect("pc-relative load should decode");

    assert_eq!(decoded[0].name, "load_ops");
    assert_eq!(decoded[0].form.name, "immediate_offset_pc_base");
    assert!(decoded[0].branch_instruction.is_none());
    assert!(decoded[0].static_instruction);
    assert!(!decoded[0].scratch_rewriteable);
    assert!(decoded[0].form.unrestrictable);
}

#[test]
fn arm32_non_pc_relative_load_form_does_not_decode_static() {
    let isa = arm32_isa();
    let decoded = DecodedInstruction::decode_program_str("11100101100100010000000000000000", &isa)
        .expect("non-PC-relative load should decode");

    assert_eq!(decoded[0].name, "load_ops");
    assert_eq!(decoded[0].form.name, "immediate_offset");
    assert!(!decoded[0].static_instruction);
}

#[test]
fn arm32_multiply_forms_decode_static() {
    let isa = arm32_isa();

    for (bits, name) in [
        ("11100000000000000000000110010010", "multiply_ops_mul"),
        ("11100000001000000011000110010010", "multiply_ops_mul"),
        ("11100000100000000001001110010010", "multiply_ops_mull"),
    ] {
        let decoded = DecodedInstruction::decode_program_str(bits, &isa)
            .unwrap_or_else(|_| panic!("{name} should decode"));

        assert_eq!(decoded[0].name, name);
        assert_eq!(decoded[0].form.name, "base");
        assert!(decoded[0].static_instruction, "{name} should be static");
        assert!(
            decoded[0].scratch_rewriteable,
            "{name} should be scratch-rewriteable"
        );
        assert!(
            !decoded[0].form.unrestrictable,
            "{name} should be restrictable"
        );
    }
}

#[test]
fn arm32_block_transfer_forms_decode_static() {
    let isa = arm32_isa();

    for (bits, name) in [
        ("11101001001011010100000000110000", "block_store_ops"),
        ("11101000101111010100000000110000", "block_load_ops"),
        ("11101000100111010100000000110000", "block_load_ops"),
        ("11101001001000000100000000110000", "block_store_ops"),
    ] {
        let decoded = DecodedInstruction::decode_program_str(bits, &isa)
            .unwrap_or_else(|_| panic!("{name} should decode"));

        assert_eq!(decoded[0].name, name);
        assert_eq!(decoded[0].form.name, "base");
        assert!(decoded[0].static_instruction, "{name} should be static");
        assert!(
            decoded[0].scratch_rewriteable,
            "{name} should be scratch-rewriteable"
        );
        assert!(
            !decoded[0].form.unrestrictable,
            "{name} should be restrictable"
        );
    }
}

#[test]
fn arm32_old_unrestricted_forms_are_unrestrictable() {
    let isa = arm32_isa();
    let protected_forms = HashMap::from([
        ("branch_ops_b", vec!["base"]),
        ("branch_ops_bx", vec!["base"]),
        ("branch_ops_block_tfr", vec!["base"]),
        (
            "branch_ops_data_tfr",
            vec![
                "register_offset",
                "register_offset_pc_base",
                "immediate_offset",
                "immediate_offset_pc_base",
            ],
        ),
        ("load_ops", vec!["immediate_offset_pc_base"]),
    ]);

    for (instruction_name, form_names) in protected_forms {
        let instruction = isa
            .instructions
            .iter()
            .find(|instruction| instruction.name == instruction_name)
            .unwrap_or_else(|| panic!("{instruction_name} should exist"));

        for form_name in form_names {
            let form = instruction
                .forms
                .iter()
                .find(|form| form.name == form_name)
                .unwrap_or_else(|| panic!("{instruction_name}/{form_name} should exist"));

            assert!(form.unrestrictable, "{instruction_name}/{form_name}");
            assert!(!form.scratch_rewriteable, "{instruction_name}/{form_name}");
        }
    }
}

#[test]
fn arm32_branch_dproc_is_rewrite_static_but_restrictable() {
    let isa = arm32_isa();
    let decoded = DecodedInstruction::decode_program_str("11100001101000001111000000001110", &isa)
        .expect("mov pc, lr should decode");

    assert_eq!(decoded[0].name, "branch_ops_dproc");
    assert!(decoded[0].static_instruction);
    assert!(!decoded[0].form.static_instruction);
    assert!(!decoded[0].form.unrestrictable);
    assert!(!decoded[0].scratch_rewriteable);
}

#[test]
fn arm32_optimizer_requires_mov_pc_r3_only_when_present() {
    let isa = arm32_isa();
    let program = DecodedInstruction::decode_program_str(&format!("{:032b}", 0xe1a0f003_u32), &isa)
        .expect("mov pc, r3 should decode");
    let required = program[0].clone();
    assert_eq!(required.name, "branch_ops_dproc");
    assert_eq!(required.form.name, "mov_register_immediate_shift");
    assert!(!required.form.unrestrictable);
    let root = std::env::temp_dir().join(format!(
        "arm32-static-support-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&root).unwrap();
    let netlist = root.join("core.v");
    std::fs::write(
        &netlist,
        "module top(input [31:0] inst, output y); BUF_X1 g(.A (inst[20]), .Z (y)); endmodule\n",
    )
    .unwrap();
    let make_manager = |program| {
        IsaOptimizationManager::new(
            &isa,
            StdRng::seed_from_u64(0x8078),
            HashMap::new(),
            netlist.to_str().unwrap(),
            "examples/NangateOpenCellLibrary_typical.lib",
            program,
            6,
            1,
            1.0,
            1.0,
            1.0,
            1.0,
        )
    };
    let mut manager = make_manager(program);
    // Reproduce the reported candidate: the MOV-to-PC form stays active, but
    // its named S field has no allowed value (including the required zero).
    let mut invalid = ISACandidate::max_isa(&isa);
    invalid.valid_field_uses.insert(
        "set_flags".into(),
        FieldUses::VariableBits {
            name: "set_flags".into(),
            pattern: None,
            len: 1,
        },
    );
    let output = root.join("optimized.v");
    let error = manager
        .write_candidate_gatelist(&invalid, output.to_str().unwrap())
        .unwrap_err();
    assert!(error.contains("StaticInstructionError"), "{error}");
    assert!(
        !output.exists(),
        "an invalid candidate must not produce a netlist"
    );

    let candidate = manager.optimize_generations(2);
    assert!(candidate.supports_instruction(&required));
    manager
        .write_candidate_gatelist(&candidate, output.to_str().unwrap())
        .unwrap();
    assert!(output.is_file());

    // The identical field restriction is legal when this static instruction
    // is absent. No full-form or global data-processing protection was added.
    let mut without_mov = make_manager(vec![]);
    without_mov
        .write_candidate_gatelist(&invalid, output.to_str().unwrap())
        .unwrap();
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
#[ignore = "runs the genetic ISA optimizer and prints progress"]
fn arm32_optimize_arraysum_smoke() {
    let isa = arm32_isa();
    let program = DecodedInstruction::decode_program("examples/matdet_stdlib.bin", &isa)
        .expect("arraysum ARM binary should decode");
    let mandatory_forms = HashMap::from([
        ("load_ops".to_string(), HashSet::new()),
        ("store_ops".to_string(), HashSet::new()),
        ("arithmetic_s0_reg_op2".to_string(), HashSet::new()),
        ("arithmetic_s0_imm_op2".to_string(), HashSet::new()),
        ("logical_s0_reg_op2".to_string(), HashSet::new()),
        ("logical_s0_imm_op2".to_string(), HashSet::new()),
        ("move_s0_imm_op2".to_string(), HashSet::new()),
        ("move_s0_reg_op2".to_string(), HashSet::new()),
        ("dproc_s1_reg_op2".to_string(), HashSet::new()),
        ("dproc_s1_imm_op2".to_string(), HashSet::new()),
    ]);
    // OLD UNRESTRICTED_FORMS MAP, intentionally commented out.
    // This policy now lives in the ARM ISA form metadata:
    // `form.unrestrictable` now carries this policy directly.
    //
    // let unrestricted_forms = HashMap::from([
    //     (
    //         "branch_ops_b".to_string(),
    //         HashSet::from(["base".to_string()]),
    //     ),
    //     (
    //         "branch_ops_bx".to_string(),
    //         HashSet::from(["base".to_string()]),
    //     ),
    //     (
    //         "branch_ops_block_tfr".to_string(),
    //         HashSet::from(["base".to_string()]),
    //     ),
    //     (
    //         "branch_ops_data_tfr".to_string(),
    //         HashSet::from([
    //             "register_offset".to_string(),
    //             "register_offset_pc_base".to_string(),
    //             "immediate_offset".to_string(),
    //             "immediate_offset_pc_base".to_string(),
    //         ]),
    //     ),
    //     (
    //         // Instructions of the form ldr rn, [pc, #imm12] must be unrestricted, because they are
    //         // used to access values from literal pools.
    //         "load_ops".to_string(),
    //         HashSet::from(["immediate_offset_pc_base".to_string()]),
    //     ),
    // ]);

    let mut manager = IsaOptimizationManager::new(
        &isa,
        StdRng::seed_from_u64(0xA32),
        mandatory_forms,
        "examples/arm32_core_syn.v",
        "examples/NangateOpenCellLibrary_typical.lib",
        program,
        50,
        4,
        0.5,
        0.5,
        0.05,
        0.01,
    )
    .with_fixed_field_uses(HashMap::from([(
        "op2_shift_type".to_string(),
        FieldUses::Uses {
            name: "op2_shift_type".to_string(),
            patterns: HashSet::from([BitPattern::parse("xx")]),
            len: 2,
        },
    )]));

    manager.optimize();
}
