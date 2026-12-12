#[allow(dead_code)]
#[path = "../examples/arm32/isa.rs"]
mod arm32;
#[allow(dead_code, unused_variables)]
#[path = "../examples/arm32/rewrite_util.rs"]
mod rewrite_util;

use isa_minimization::{
    isa_optimization::ISACandidate,
    isa_specification::{DecodedInstruction, FieldUses, ISA, StackDirection, StackPointer},
    program_analysis::{BasicBlock, ProgramAnalysis},
    program_rewrite::ProgramRewriteUtil,
    semantic_matching::{BitWord, ConcreteProgram, MachineState},
    superoptimization::Program,
};
use rewrite_util::Arm32Rewrite;
use std::{
    collections::HashMap,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

struct Fixture {
    root: PathBuf,
    util: Arm32Rewrite,
    isa: ISA,
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "arm32-spills-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        Self {
            util: Arm32Rewrite::new(root.join("newlib"), &root),
            root,
            isa: ISA {
                registers: arm32::registers(),
                instructions: arm32::instructions(),
                sp: StackPointer {
                    register: arm32::gpr(13),
                    stack_size: 32,
                    direction: StackDirection::Downwards,
                },
                pc: arm32::gpr(15),
            },
        }
    }

    fn block(&self, assembly: &str) -> BasicBlock {
        let decoded = self.util.decode_rewrite(assembly, &self.isa).unwrap();
        let mut analysis = ProgramAnalysis::from_program(decoded, &self.isa);
        let mut block = analysis.program.remove(0);
        block.live_out_regs = self.isa.registers.iter().copied().collect();
        block
    }

    fn executable(&self, assembly: &str) -> ConcreteProgram {
        let decoded = self.util.decode_rewrite(assembly, &self.isa).unwrap();
        let length = decoded.len();
        ConcreteProgram::from_program(&Program::from_instructions(decoded, length), &self.isa)
    }

    fn link(&mut self, assembly: &PathBuf) -> Vec<DecodedInstruction> {
        self.util.asm_preproc(assembly, &vec![]);
        let object = self.root.join("fixture.o");
        let elf = self.root.join("fixture.elf");
        for output in [
            Command::new("arm-none-eabi-as")
                .arg("-mcpu=arm7tdmi")
                .arg("-o")
                .arg(&object)
                .arg(assembly)
                .output()
                .unwrap(),
            Command::new("arm-none-eabi-ld")
                .args(["-e", "entry", "-Ttext=0x8000"])
                .arg("-o")
                .arg(&elf)
                .arg(&object)
                .output()
                .unwrap(),
        ] {
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        self.util.read_elf(&elf, &self.isa)
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.root).unwrap();
    }
}

fn has_toolchain() -> bool {
    [
        "arm-none-eabi-as",
        "arm-none-eabi-objcopy",
        "arm-none-eabi-ld",
        "arm-none-eabi-objdump",
        "arm-none-eabi-nm",
    ]
    .iter()
    .all(|tool| {
        Command::new(tool)
            .arg("--version")
            .output()
            .is_ok_and(|output| output.status.success())
    })
}

#[test]
fn pc_reads_are_immutable_without_freezing_their_forms_or_immediate_values() {
    if !has_toolchain() {
        return;
    }
    let fixture = Fixture::new();
    for source in [
        "movne lr, pc",
        "add r0, pc, #4",
        "ldr r0, [pc, r1]",
        "str pc, [r1]",
    ] {
        let decoded = fixture.util.decode_rewrite(source, &fixture.isa).unwrap();
        assert!(decoded[0].static_instruction, "{source}");
        assert!(!decoded[0].scratch_rewriteable, "{source}");
    }
    for source in [
        "movne lr, r2",
        "mov r0, #15",
        "ldr r0, [r1, #15]",
        "add r0, r1, r2, lsl #15",
    ] {
        let decoded = fixture.util.decode_rewrite(source, &fixture.isa).unwrap();
        assert!(!decoded[0].static_instruction, "{source}");
    }
    let mut raw =
        DecodedInstruction::decode_program_str(&format!("{:032b}", 0x11a0e00f_u32), &fixture.isa)
            .unwrap()
            .remove(0);
    assert!(!raw.static_instruction);
    rewrite_util::preserve_pc_dependent_instruction(&mut raw);
    assert!(
        raw.static_instruction,
        "binary optimizer inputs get the same metadata"
    );
    assert!(!raw.form.static_instruction);
    assert!(!raw.form.unrestrictable);
}

#[test]
fn exit_call_setup_stays_adjacent_after_spilling_the_preceding_block() {
    if !has_toolchain() {
        return;
    }
    let mut fixture = Fixture::new();
    let assembly = fixture.root.join("fixture.s");
    fs::write(
        &assembly,
        ".text\n.arm\n.global entry\nentry:\nldr r3, [r3]\ncmp r3, #0\nmovne lr, pc\nbxne r3\n",
    )
    .unwrap();
    let original = fixture.link(&assembly);
    assert!(original[2].static_instruction);
    assert!(!original[2].scratch_rewriteable);
    assert!(original[3].static_instruction);
    let mut candidate = ISACandidate::max_isa(&fixture.isa);
    candidate.valid_field_uses.insert(
        "imm8".into(),
        FieldUses::VariableBits {
            name: "imm8".into(),
            pattern: Some(isa_minimization::bit::BitPattern::parse("xxxxxxx1")),
            len: 8,
        },
    );
    assert!(
        !candidate.supports_instruction(&original[1]),
        "the failing candidate excludes CMP #0"
    );
    assert!(candidate.supports_instruction(&original[2]));

    let mut analysis = ProgramAnalysis::from_program_in_windows(
        original.clone(),
        &fixture.isa,
        4,
        Default::default(),
    );
    fixture.util.adjust_analysis(&mut analysis);
    analysis.compute_liveliness();
    assert_eq!(
        analysis
            .program
            .iter()
            .map(|block| block.instructions.len())
            .collect::<Vec<_>>(),
        vec![2, 1, 1]
    );
    let block = &analysis.program[0];
    assert!((0..16).all(|reg| block.live_out_regs.contains(&arm32::gpr(reg))));
    let plans = fixture.util.scratch_spill_plans(block, &fixture.isa);
    let plan = plans
        .first()
        .expect("the LDR/CMP block must now permit spills");
    assert_eq!(plan.registers.len(), 2);
    let temp = plan.registers[0].identifier;

    // A known legal replacement exercises source editing and relinking without
    // depending on stochastic search. The scalar push/pop needs no ADD/SUB SP
    // immediate, so it stays legal even with the candidate's odd-only imm8.
    let body = format!("ldr r3, [r3]\nmov r{temp}, #1\nsub r{temp}, r{temp}, #1\ncmp r3, r{temp}");
    let save = plan.prologue.join("\n");
    let restore = plan.epilogue.join("\n");
    let rewrite = format!("{save}\n{body}\n{restore}");
    assert!(
        fixture
            .util
            .decode_rewrite(&rewrite, &fixture.isa)
            .unwrap()
            .iter()
            .all(|instruction| candidate.supports_instruction(instruction))
    );

    let length = block.instructions.len();
    let expected = ConcreteProgram::from_program(
        &Program::from_instructions(block.instructions.clone(), length),
        &fixture.isa,
    );
    let replacement = fixture.executable(&rewrite);
    for value in [0_u32, 1, 0x7fffffff, 0x80000000, 0xffffffff] {
        for flags in 0..16_u32 {
            let mut state = MachineState {
                registers: HashMap::new(),
                memory: HashMap::new(),
            };
            for register in &fixture.isa.registers {
                let value = if register.width == 1 {
                    (flags >> (register.identifier - 16)) & 1
                } else {
                    u32::from(register.identifier) * 7919 + 1
                };
                state.registers.insert(
                    register.identifier.into(),
                    BitWord::new(value.into(), register.width.into()),
                );
            }
            state.registers.insert(3, BitWord::new(0x2000, 32));
            state.registers.insert(13, BitWord::new(0x10000, 32));
            for byte in 0..4 {
                state.memory.insert(
                    (0x2000 + byte, 8),
                    BitWord::new(u128::from((value >> (byte * 8)) & 255), 8),
                );
            }
            let expected_state = expected.execute(&state);
            let actual_state = replacement.execute(&state);
            assert_eq!(
                actual_state.registers, expected_state.registers,
                "loaded value {value:#x}, flags {flags}"
            );
            for (address, value) in &state.memory {
                assert_eq!(actual_state.memory.get(address), Some(value));
            }
        }
    }
    fixture.util.replace_assembly(block, rewrite, &assembly);
    let linked = fixture.link(&assembly);
    assert!(
        linked
            .iter()
            .all(|instruction| candidate.supports_instruction(instruction))
    );
    let setup = &linked[linked.len() - 2];
    let branch = linked.last().unwrap();
    assert_eq!(setup.bits, original[2].bits);
    assert_eq!(branch.bits, original[3].bits);
    assert_eq!(
        branch.mem_addr,
        setup.mem_addr + 4,
        "no restores may appear between MOV LR,PC and BX"
    );
    assert!(setup.static_instruction);
}

#[test]
fn spill_plans_preserve_registers_flags_and_stack_data_with_scratch_writes() {
    if !has_toolchain() {
        return;
    }
    let fixture = Fixture::new();
    let original = "eor r0, r0, r1, lsr #8";
    let block = fixture.block(original);
    let expected = fixture.executable(original);
    let plans = fixture.util.scratch_spill_plans(&block, &fixture.isa);
    assert_eq!(plans.first().unwrap().registers.len(), 2);
    assert!(plans.len() > 2);
    for plan in plans {
        let temp = plan.registers[0].identifier;
        let mut body = vec![
            format!("mov r{temp}, r1, lsr #8"),
            format!("eor r0, r0, r{temp}"),
        ];
        for register in &plan.registers {
            body.push(format!("mov r{}, #171", register.identifier));
        }
        // Exercise the entire inner optimizer scratch area. None of these
        // stores may overwrite the frame holding the live-through registers.
        for offset in (4..=32).step_by(4) {
            body.push(format!("str r{temp}, [r13, #-{offset}]"));
        }
        let wrapped = format!(
            "{}\n{}\n{}",
            plan.prologue.join("\n"),
            body.join("\n"),
            plan.epilogue.join("\n")
        );
        let decoded = fixture.util.decode_rewrite(&wrapped, &fixture.isa).unwrap();
        let mut candidate = ISACandidate::max_isa(&fixture.isa);
        candidate.active_forms.remove("block_store_ops");
        candidate.active_forms.remove("block_load_ops");
        assert!(
            decoded
                .iter()
                .all(|instruction| candidate.supports_instruction(instruction)),
            "spills must work when push/pop and all block transfers are excluded"
        );
        let actual = fixture.executable(&wrapped);
        for seed in 0..32_u32 {
            let mut state = MachineState {
                registers: HashMap::new(),
                memory: HashMap::new(),
            };
            for reg in &fixture.isa.registers {
                let value = if reg.width == 1 {
                    (seed >> (reg.identifier - 16)) & 1
                } else {
                    seed.wrapping_mul(0x9e3779b9)
                        .wrapping_add(u32::from(reg.identifier) * 7919)
                };
                state.registers.insert(
                    u128::from(reg.identifier),
                    BitWord::new(u128::from(value), reg.width.into()),
                );
            }
            state.registers.insert(13, BitWord::new(0x10000, 32));
            // Stack data at and above the original SP must survive.
            for address in 0x10000..0x10040 {
                state
                    .memory
                    .insert((address, 8), BitWord::new(address & 255, 8));
            }
            let expected_state = expected.execute(&state);
            let actual_state = actual.execute(&state);
            assert_eq!(
                actual_state.registers,
                expected_state.registers,
                "{} borrowed registers, seed {seed}",
                plan.registers.len()
            );
            for (address, value) in &state.memory {
                assert_eq!(actual_state.memory.get(address), Some(value));
            }
        }
    }
}

#[test]
fn spill_plans_refuse_sp_pc_and_predicated_destinations() {
    if !has_toolchain() {
        return;
    }
    let fixture = Fixture::new();
    for source in [
        "add r0, r13, #4",
        "add r13, r0, #4",
        "addne r13, r0, #4",
        "add r0, r15, #4",
    ] {
        let block = fixture.block(source);
        assert!(
            fixture
                .util
                .scratch_spill_plans(&block, &fixture.isa)
                .is_empty(),
            "{source}"
        );
    }
    let block = fixture.block("movne r14, r0\neor r1, r1, r2, lsr #8");
    assert!(
        !block.consumed_registers.contains(&arm32::gpr(14)),
        "test must cover a predicated write"
    );
    for plan in fixture.util.scratch_spill_plans(&block, &fixture.isa) {
        assert!(!plan.registers.contains(&arm32::gpr(14)));
        assert!(!plan.registers.contains(&arm32::gpr(13)));
    }
}

#[test]
fn spill_plans_use_dead_registers_before_borrowing_live_registers() {
    if !has_toolchain() {
        return;
    }
    let fixture = Fixture::new();
    let mut block = fixture.block("eor r0, r0, r1, lsr #8");
    block.live_out_regs.remove(&arm32::gpr(3));
    let plans = fixture.util.scratch_spill_plans(&block, &fixture.isa);
    assert_eq!(
        plans[0].registers.len(),
        1,
        "one dead GPR already supplies the other scratch register"
    );
    assert!(
        plans
            .iter()
            .all(|plan| !plan.registers.contains(&arm32::gpr(3)))
    );
}

#[test]
fn mull_scratch_spills_preserve_live_registers_flags_and_stack_data() {
    if !has_toolchain() {
        return;
    }
    let mut fixture = Fixture::new();
    let candidate = ISACandidate::max_isa(&fixture.isa);
    for source in [
        "umull r6, r7, r5, lr",
        "umulls r0, r1, r2, r3",
        "smull r0, r1, r2, r3",
        "smulls r0, r1, r2, r3",
        "umlal r0, r1, r2, r3",
        "umlals r0, r1, r2, r3",
        "smlal r0, r1, r2, r3",
        "smlals r0, r1, r2, r3",
    ] {
        let instruction = fixture
            .util
            .decode_rewrite(source, &fixture.isa)
            .unwrap()
            .remove(0);
        let assembly = fixture
            .util
            .scratch_replacement(&instruction, &candidate, &Default::default())
            .expect("MULL should spill when every register and flag is live");
        assert!(assembly.starts_with("stmdb sp!, {"), "{source}: {assembly}");
        let expected = fixture.executable(source);
        let actual = fixture.executable(&assembly);
        for seed in [0_u32, 1, 0x7fffffff, 0x80000000, 0xffffffff] {
            for flags in 0..16_u32 {
                let mut state = MachineState {
                    registers: HashMap::new(),
                    memory: HashMap::new(),
                };
                for register in &fixture.isa.registers {
                    let value = if register.width == 1 {
                        (flags >> (register.identifier - 16)) & 1
                    } else {
                        seed.rotate_left(u32::from(register.identifier))
                            .wrapping_add(u32::from(register.identifier) * 7919)
                    };
                    state.registers.insert(
                        register.identifier.into(),
                        BitWord::new(value.into(), register.width.into()),
                    );
                }
                state.registers.insert(13, BitWord::new(0x10000, 32));
                for address in 0x10000..0x10040 {
                    state
                        .memory
                        .insert((address, 8), BitWord::new(address & 255, 8));
                }
                let expected_state = expected.execute(&state);
                let actual_state = actual.execute(&state);
                assert_eq!(
                    actual_state.registers, expected_state.registers,
                    "{source}, seed {seed:#x}, flags {flags}, assembly:\n{assembly}"
                );
                for (address, value) in &state.memory {
                    assert_eq!(actual_state.memory.get(address), Some(value));
                }
            }
        }
    }
}

#[test]
fn out_of_range_literal_pools_are_copied_near_loads_before_source_mapping() {
    if !has_toolchain() {
        return;
    }
    for backward in [false, true] {
        let mut fixture = Fixture::new();
        let assembly = fixture.root.join("fixture.s");
        let code = "entry:\nldr r0, .LCPI0\nldrne r1, .LCPI1\nldr r2, .LCPI2\nbx lr\n";
        let pool = ".LCPI0:\n.word entry\n.LCPI1:\n.long 0x103115\n.global pool_anchor\npool_anchor:\n.LCPI2:\n.word . - entry\n";
        let body = if backward {
            format!("b entry\n{pool}\n.space 6000\n{code}")
        } else {
            format!("{code}\n.space 6000\n{pool}")
        };
        fs::write(&assembly, format!(".text\n.arm\n.global entry\n{body}")).unwrap();
        let decoded = fixture.link(&assembly);
        assert_eq!(
            decoded.len(),
            if backward { 8 } else { 7 },
            "three loads, three skip branches and the return"
        );
        let preprocessed = fs::read_to_string(&assembly).unwrap();
        fixture.util.asm_preproc(&assembly, &vec![]);
        assert_eq!(
            fs::read_to_string(&assembly).unwrap(),
            preprocessed,
            "range repair must be idempotent"
        );

        let symbols = Command::new("arm-none-eabi-nm")
            .arg("-an")
            .arg(fixture.root.join("fixture.elf"))
            .output()
            .unwrap();
        let symbols = String::from_utf8(symbols.stdout).unwrap();
        let pool_address = symbols
            .lines()
            .find_map(|line| {
                let fields = line.split_whitespace().collect::<Vec<_>>();
                (fields.len() == 3 && fields[2] == "pool_anchor")
                    .then(|| u32::from_str_radix(fields[0], 16).unwrap())
            })
            .unwrap();
        let entry = decoded
            .iter()
            .find(|instruction| instruction.name == "load_ops")
            .unwrap()
            .mem_addr as u32;
        let expected = [entry, 0x103115, pool_address.wrapping_sub(entry)];
        let binary = fixture.root.join("fixture.bin");
        assert!(
            Command::new("arm-none-eabi-objcopy")
                .args(["-O", "binary", "-j", ".text"])
                .arg(fixture.root.join("fixture.elf"))
                .arg(&binary)
                .status()
                .unwrap()
                .success()
        );
        let bytes = fs::read(binary).unwrap();
        for (index, load) in decoded
            .iter()
            .filter(|instruction| instruction.name == "load_ops")
            .enumerate()
        {
            assert_eq!(load.field_value("imm12").unwrap().to_int(), 0);
            assert_eq!(
                load.field_value("cond").unwrap().to_int(),
                if index == 1 { 1 } else { 14 }
            );
            let offset = load.mem_addr + 8 - 0x8000;
            let value = u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
            assert_eq!(value, expected[index], "backward={backward}, load {index}");
            assert!(fixture.util.source_line(load.assembly_line).contains("ldr"));
        }
        assert!(decoded.iter().all(|instruction| {
            ISACandidate::max_isa(&fixture.isa).supports_instruction(instruction)
        }));
    }
}

#[test]
fn literal_range_repair_rechecks_loads_displaced_by_new_islands() {
    if !has_toolchain() {
        return;
    }
    let mut fixture = Fixture::new();
    let assembly = fixture.root.join("fixture.s");
    // The first load initially has offset 4092. Repairing the second load adds eight
    // bytes between it and its pool, so it needs repair on the next assembler pass.
    fs::write(&assembly,
        ".text\n.arm\n.global entry\nentry:\nldr r0, .Lnear\nldr r1, .Lfar\nbx lr\n.space 4088\n.Lnear:\n.word 1\n.space 16\n.Lfar:\n.word 2\n"
    ).unwrap();
    let decoded = fixture.link(&assembly);
    assert_eq!(decoded.len(), 5);
    let loads = decoded
        .iter()
        .filter(|instruction| instruction.name == "load_ops")
        .collect::<Vec<_>>();
    assert_eq!(loads.len(), 2);
    assert!(
        loads
            .iter()
            .all(|load| load.field_value("imm12").unwrap().to_int() == 0)
    );
}

#[test]
fn concurrent_assembly_checks_do_not_share_temporary_objects() {
    if !has_toolchain() {
        return;
    }
    let fixture = Fixture::new();
    std::thread::scope(|scope| {
        for index in 0..16_u32 {
            let fixture = &fixture;
            scope.spawn(move || {
                let assembly = format!("mov r{}, #{}", index % 13, index);
                let decoded = fixture
                    .util
                    .decode_rewrite(&assembly, &fixture.isa)
                    .unwrap();
                assert_eq!(decoded.len(), 1);
                assert_eq!(
                    decoded[0].field_value("rd_addr").unwrap().to_int(),
                    u128::from(index % 13)
                );
                assert_eq!(
                    decoded[0].field_value("imm8").unwrap().to_int(),
                    u128::from(index)
                );
            });
        }
    });
    assert_eq!(
        fs::read_dir(fixture.root.join("out/rewrite-checks"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn template_reproof_checks_registers_flags_and_memory_in_the_new_context() {
    if !Command::new("racket")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success())
    {
        return;
    }
    let fixture = Fixture::new();
    let input = fixture.root.join("input.s");
    let info = fixture.root.join("input.s.info");
    let cases = [
        // The actual two-instruction result found by GreenThumb in the matmult run.
        (
            "mvn r8, r9\n",
            "mvn r8, #0\nsub r8, r8, r9\n",
            "0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,n,z,c,v,memory\n",
            true,
        ),
        // A result proved with a dead destination cannot be reused when it becomes live.
        ("cmp r1, r2\n", "subs r0, r1, r2\n", "z\n", true),
        ("cmp r1, r2\n", "subs r0, r1, r2\n", "0,z\n", false),
        // A former flags-dead result is invalid once incoming Z must be preserved.
        ("mvn r8, r9\n", "mvns r8, r9\n", "8,z\n", false),
        // Stores require memory preservation even when the raw info omits 'memory'.
        ("str r0, [r1]\n", "nop\n", "0,1\n", false),
        ("nop\n", "str r0, [r1]\n", "0,1,13\n", false),
    ];
    for (index, (source, replacement, live, expected)) in cases.into_iter().enumerate() {
        fs::write(&input, source).unwrap();
        fs::write(&info, live).unwrap();
        let proved = fixture
            .util
            .prove_rewrite(
                &input,
                replacement,
                &info,
                &fixture.isa,
                &fixture.root.join(format!("proof_{index}")),
                true,
            )
            .unwrap();
        assert_eq!(
            proved, expected,
            "{source} -> {replacement}, live-out {live}"
        );
    }
}
