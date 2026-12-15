//! RV32IM instruction effects and encodings in the shared ISA specification.
//!
//! One `Instruction` per mnemonic, each with a single form named `base`
//! (CSR instructions have one form per CSR). `isa.rs` generates its decode
//! table and policy forms from these instructions. Conventions:
//!
//! - Registers `x0`..`x31` have 5-bit identifiers. `x0` is hardwired to zero:
//!   reads of a register field select the constant zero when the field is 0,
//!   and writes are guarded by `rd != 0`. Both fold away for a fixed encoding,
//!   so `x0` never appears in an evaluated or analysed access.
//! - The PC is a separate register with identifier 32 and a 6-bit identifier,
//!   so it cannot collide with a GPR. Effects read the address of the
//!   instruction itself (`PcConvention::RV32`, read offset 0) and write the PC
//!   only for a taken branch or a jump. Fallthrough is the convention's job.
//! - Memory is little-endian and the specification has no alignment rule.
//!   Misaligned accesses and misaligned jump targets are not modelled.
//! - FENCE and FENCE.TSO have no effects: one hart with no caches observes
//!   no ordering.
//! - ECALL, EBREAK, Zicsr, MRET and traps are implementation-defined and
//!   come from the selected core profile (`core_profile.rs`). In the testbench
//!   profile, [`isa`], ECALL and EBREAK are [`UNSUPPORTED_BY_SPEC`]: their
//!   behavior is a board convention (redirect to `TEXT` in the
//!   interpreter), not an ISA effect. [`core_isa`] layers the machine-mode
//!   profile on [`isa`] through `tailor_core::core_definition`: CSRs are
//!   fixed registers from identifier 64 and each CSR instruction has one
//!   form per CSR, so undeclared CSRs and writes to read-only CSRs do not
//!   decode and take the illegal-instruction trap ([`core_definition`]).
//!
//! See `docs/porting.md` for how this relates to the native interpreter.

use crate::core_profile::{
    CAUSE_BREAKPOINT, CAUSE_ECALL_M, CAUSE_ILLEGAL_INSTRUCTION, Core, MSTATUS_MIE, MSTATUS_MPIE,
};
use tailor_core::bit::Bit;
use tailor_core::core_definition::{CoreDefinition, Trap, named_constant};
use tailor_core::instruction_semantics::{
    Effect, Expr, Register, ValueName, add, and_expr, arithmetic_shift_right, concat, constant,
    equal, extract, field_is, fixed_register, immediate_field, logical_shift_right, mul, not_expr,
    or_expr, read_fixed_register, read_memory, read_register_field, register_field,
    riscv_signed_divide, riscv_signed_remainder, select, shift_left, sign_extend, signed_less_than,
    sub, unsigned_divide, unsigned_less_than, unsigned_remainder, xor_expr, zero_extend,
};
use tailor_core::isa_specification::{
    ArchitecturalRegister, DecodedInstruction, DerivedValue, ISA, Instruction, InstructionField,
    InstructionForm, StackDirection, StackPointer, c,
};

/// GPR identifiers are the 5-bit register fields of the encoding.
const GPR_IDENTIFIER_WIDTH: u16 = 5;
/// The PC lies outside the GPR identifier space.
pub const REG_PC: Register = Register(32);
const PC_IDENTIFIER_WIDTH: u16 = 6;
/// ABI stack pointer `x2`.
pub const REG_SP: Register = Register(2);

/// Supported encodings whose effects the base specification does not
/// define. They are excluded from [`isa`] rather than modelled as no-ops.
pub const UNSUPPORTED_BY_SPEC: [&str; 2] = ["ecall", "ebreak"];

/// Encodings of the forms table that `core` leaves undefined.
pub fn unsupported_by_spec(core: &Core) -> &'static [&'static str] {
    if core.machine_mode() {
        &[]
    } else {
        &UNSUPPORTED_BY_SPEC
    }
}

const OPCODE_LUI: &str = "0110111";
const OPCODE_AUIPC: &str = "0010111";
const OPCODE_JAL: &str = "1101111";
const OPCODE_JALR: &str = "1100111";
const OPCODE_BRANCH: &str = "1100011";
const OPCODE_LOAD: &str = "0000011";
const OPCODE_STORE: &str = "0100011";
const OPCODE_OP_IMM: &str = "0010011";
const OPCODE_OP: &str = "0110011";
const OPCODE_MISC_MEM: &str = "0001111";
const OPCODE_SYSTEM: &str = "1110011";

const FUNCT7_BASE: &str = "0000000";
const FUNCT7_ALT: &str = "0100000";
const FUNCT7_MULDIV: &str = "0000001";

fn dv(name: &str, value: Expr) -> DerivedValue {
    DerivedValue {
        name: ValueName(name.to_owned()),
        value,
    }
}

fn derived(name: &str) -> Expr {
    tailor_core::instruction_semantics::derived_value(name)
}

fn c32(value: u32) -> Expr {
    constant(value.into(), 32)
}

// Fields, most significant first in each form.

fn rd() -> InstructionField {
    InstructionField::variable("rd", 5)
        .merge_mode_uses()
        .register_write()
}

fn rs1() -> InstructionField {
    InstructionField::variable("rs1", 5)
        .merge_mode_uses()
        .register_read()
}

fn rs2() -> InstructionField {
    InstructionField::variable("rs2", 5)
        .merge_mode_uses()
        .register_read()
}

fn imm(name: &str, width: usize) -> InstructionField {
    InstructionField::variable(name, width).immediate()
}

/// Value of the register named by `field`; `x0` reads as zero.
fn x(field: &str) -> Expr {
    select(
        field_is(field, 0, GPR_IDENTIFIER_WIDTH),
        c32(0),
        read_register_field(field, 32),
    )
}

/// Writes `rd` unless it is `x0`.
fn write_rd(value: Expr) -> Effect {
    Effect::write_register_if(
        not_expr(field_is("rd", 0, GPR_IDENTIFIER_WIDTH)),
        register_field("rd"),
        value,
    )
}

/// Address of the current instruction.
fn pc() -> Expr {
    read_fixed_register(REG_PC, PC_IDENTIFIER_WIDTH, 32)
}

fn write_pc_if(guard: Expr, value: Expr) -> Effect {
    Effect::write_register_if(guard, fixed_register(REG_PC, PC_IDENTIFIER_WIDTH), value)
}

fn instruction(name: &str, form: InstructionForm, effects: Vec<Effect>) -> Instruction {
    effects
        .into_iter()
        .fold(Instruction::new(name, 32).form(form), Instruction::effect)
}

/// Sign-extended I-type immediate, bits 31:20.
fn i_imm() -> Expr {
    sign_extend(immediate_field("imm"), 32)
}

/// R-type register-register operation. `value` may use `a` = rs1 and `b` = rs2.
fn r_type(name: &str, funct7: &'static str, funct3: &'static str, value: Expr) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([c(funct7), rs2(), rs1(), c(funct3), rd(), c(OPCODE_OP)])
        .derived_value(dv("a", x("rs1")))
        .derived_value(dv("b", x("rs2")));
    instruction(name, form, vec![write_rd(value)])
}

/// I-type ALU operation. `value` may use `a` = rs1 and `imm`.
fn i_alu(name: &str, funct3: &'static str, value: Expr) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([imm("imm", 12), rs1(), c(funct3), rd(), c(OPCODE_OP_IMM)])
        .derived_value(dv("a", x("rs1")))
        .derived_value(dv("imm", i_imm()));
    instruction(name, form, vec![write_rd(value)])
}

/// Shift by a 5-bit immediate. Bit 25 is fixed at 0 for RV32.
fn shift_imm(name: &str, funct7: &'static str, funct3: &'static str, value: Expr) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([
            c(funct7),
            imm("shamt", 5),
            rs1(),
            c(funct3),
            rd(),
            c(OPCODE_OP_IMM),
        ])
        .derived_value(dv("a", x("rs1")))
        .derived_value(dv("shamt", zero_extend(immediate_field("shamt"), 32)));
    instruction(name, form, vec![write_rd(value)])
}

/// Load of `width` bits, extended to 32. A load into `x0` is disabled and
/// therefore reads no memory.
fn load(name: &str, funct3: &'static str, width: u16, signed: bool) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([imm("imm", 12), rs1(), c(funct3), rd(), c(OPCODE_LOAD)])
        .derived_value(dv("address", add(x("rs1"), i_imm())));
    let raw = read_memory(derived("address"), width);
    let value = if width == 32 {
        raw
    } else if signed {
        sign_extend(raw, 32)
    } else {
        zero_extend(raw, 32)
    };
    instruction(name, form, vec![write_rd(value)])
}

/// Store of the low `width` bits of rs2.
fn store(name: &str, funct3: &'static str, width: u16) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([
            imm("imm_11_5", 7),
            rs2(),
            rs1(),
            c(funct3),
            imm("imm_4_0", 5),
            c(OPCODE_STORE),
        ])
        .derived_value(dv(
            "address",
            add(
                x("rs1"),
                sign_extend(
                    concat([immediate_field("imm_11_5"), immediate_field("imm_4_0")]),
                    32,
                ),
            ),
        ));
    let value = if width == 32 {
        x("rs2")
    } else {
        extract(x("rs2"), width - 1, 0)
    };
    instruction(
        name,
        form,
        vec![Effect::write_memory(derived("address"), value, width)],
    )
}

/// Conditional branch. `taken` may use `a` = rs1 and `b` = rs2.
fn branch(name: &str, funct3: &'static str, taken: Expr) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([
            imm("imm_12", 1),
            imm("imm_10_5", 6),
            rs2(),
            rs1(),
            c(funct3),
            imm("imm_4_1", 4),
            imm("imm_11", 1),
            c(OPCODE_BRANCH),
        ])
        .derived_value(dv("a", x("rs1")))
        .derived_value(dv("b", x("rs2")))
        .derived_value(dv(
            "target",
            add(
                pc(),
                sign_extend(
                    concat([
                        immediate_field("imm_12"),
                        immediate_field("imm_11"),
                        immediate_field("imm_10_5"),
                        immediate_field("imm_4_1"),
                        constant(0, 1),
                    ]),
                    32,
                ),
            ),
        ));
    instruction(name, form, vec![write_pc_if(taken, derived("target"))])
}

/// LUI or AUIPC: the 20-bit immediate fills bits 31:12.
fn upper(name: &str, opcode: &'static str, relative: bool) -> Instruction {
    let form = InstructionForm::new("base")
        .fields([imm("imm_31_12", 20), rd(), c(opcode)])
        .derived_value(dv(
            "upper",
            concat([immediate_field("imm_31_12"), constant(0, 12)]),
        ));
    let value = if relative {
        add(pc(), derived("upper"))
    } else {
        derived("upper")
    };
    instruction(name, form, vec![write_rd(value)])
}

fn jal() -> Instruction {
    let form = InstructionForm::new("base")
        .fields([
            imm("imm_20", 1),
            imm("imm_10_1", 10),
            imm("imm_11", 1),
            imm("imm_19_12", 8),
            rd(),
            c(OPCODE_JAL),
        ])
        .derived_value(dv(
            "target",
            add(
                pc(),
                sign_extend(
                    concat([
                        immediate_field("imm_20"),
                        immediate_field("imm_19_12"),
                        immediate_field("imm_11"),
                        immediate_field("imm_10_1"),
                        constant(0, 1),
                    ]),
                    32,
                ),
            ),
        ));
    instruction(
        "jal",
        form,
        vec![
            write_rd(add(pc(), c32(4))),
            write_pc_if(constant(1, 1), derived("target")),
        ],
    )
}

/// JALR clears bit 0 of the target. Reads see the pre-state, so `rd == rs1`
/// jumps through the old value.
fn jalr() -> Instruction {
    let form = InstructionForm::new("base")
        .fields([imm("imm", 12), rs1(), c("000"), rd(), c(OPCODE_JALR)])
        .derived_value(dv("target", and_expr(add(x("rs1"), i_imm()), c32(!1))));
    instruction(
        "jalr",
        form,
        vec![
            write_rd(add(pc(), c32(4))),
            write_pc_if(constant(1, 1), derived("target")),
        ],
    )
}

/// FENCE with fm = 0 and rs1 = rd = 0, as in the forms table. No effects.
fn fence() -> Instruction {
    let form = InstructionForm::new("base").fields([
        c("0000"),
        imm("pred", 4),
        imm("succ", 4),
        c("00000"),
        c("000"),
        c("00000"),
        c(OPCODE_MISC_MEM),
    ]);
    instruction("fence", form, vec![])
}

/// FENCE.TSO has one exact encoding. No effects.
fn fence_tso() -> Instruction {
    let form = InstructionForm::new("base").fields([c("10000011001100000000000000001111")]);
    instruction("fence_tso", form, vec![])
}

/// High 32 bits of the 64-bit product of `a` and `b`, each extended as given.
fn mul_high(a_signed: bool, b_signed: bool) -> Expr {
    let extend = |value: Expr, signed: bool| {
        if signed {
            sign_extend(value, 64)
        } else {
            zero_extend(value, 64)
        }
    };
    extract(
        mul(
            extend(derived("a"), a_signed),
            extend(derived("b"), b_signed),
        ),
        63,
        32,
    )
}

/// Low five bits of `value`, as a 32-bit shift amount.
fn shift_amount(value: Expr) -> Expr {
    zero_extend(extract(value, 4, 0), 32)
}

fn bit_to_word(value: Expr) -> Expr {
    zero_extend(value, 32)
}

/// Every RV32IM instruction except [`UNSUPPORTED_BY_SPEC`].
pub fn instructions() -> Vec<Instruction> {
    let mut all = rv32i();
    all.extend(rv32m());
    all
}

/// RV32I except [`UNSUPPORTED_BY_SPEC`], in policy-form order.
pub fn rv32i() -> Vec<Instruction> {
    let (a, b, i, sh) = (
        || derived("a"),
        || derived("b"),
        || derived("imm"),
        || derived("shamt"),
    );
    vec![
        upper("lui", OPCODE_LUI, false),
        upper("auipc", OPCODE_AUIPC, true),
        jal(),
        jalr(),
        branch("beq", "000", equal(a(), b())),
        branch("bne", "001", not_expr(equal(a(), b()))),
        branch("blt", "100", signed_less_than(a(), b())),
        branch("bge", "101", not_expr(signed_less_than(a(), b()))),
        branch("bltu", "110", unsigned_less_than(a(), b())),
        branch("bgeu", "111", not_expr(unsigned_less_than(a(), b()))),
        load("lb", "000", 8, true),
        load("lh", "001", 16, true),
        load("lw", "010", 32, true),
        load("lbu", "100", 8, false),
        load("lhu", "101", 16, false),
        store("sb", "000", 8),
        store("sh", "001", 16),
        store("sw", "010", 32),
        i_alu("addi", "000", add(a(), i())),
        i_alu("slti", "010", bit_to_word(signed_less_than(a(), i()))),
        i_alu("sltiu", "011", bit_to_word(unsigned_less_than(a(), i()))),
        i_alu("xori", "100", xor_expr(a(), i())),
        i_alu("ori", "110", or_expr(a(), i())),
        i_alu("andi", "111", and_expr(a(), i())),
        shift_imm("slli", FUNCT7_BASE, "001", shift_left(a(), sh())),
        shift_imm("srli", FUNCT7_BASE, "101", logical_shift_right(a(), sh())),
        shift_imm("srai", FUNCT7_ALT, "101", arithmetic_shift_right(a(), sh())),
        r_type("add", FUNCT7_BASE, "000", add(a(), b())),
        r_type("sub", FUNCT7_ALT, "000", sub(a(), b())),
        r_type(
            "sll",
            FUNCT7_BASE,
            "001",
            shift_left(a(), shift_amount(b())),
        ),
        r_type(
            "slt",
            FUNCT7_BASE,
            "010",
            bit_to_word(signed_less_than(a(), b())),
        ),
        r_type(
            "sltu",
            FUNCT7_BASE,
            "011",
            bit_to_word(unsigned_less_than(a(), b())),
        ),
        r_type("xor", FUNCT7_BASE, "100", xor_expr(a(), b())),
        r_type(
            "srl",
            FUNCT7_BASE,
            "101",
            logical_shift_right(a(), shift_amount(b())),
        ),
        r_type(
            "sra",
            FUNCT7_ALT,
            "101",
            arithmetic_shift_right(a(), shift_amount(b())),
        ),
        r_type("or", FUNCT7_BASE, "110", or_expr(a(), b())),
        r_type("and", FUNCT7_BASE, "111", and_expr(a(), b())),
        fence(),
        fence_tso(),
    ]
}

/// The M extension, in policy-form order.
pub fn rv32m() -> Vec<Instruction> {
    let (a, b) = (|| derived("a"), || derived("b"));
    vec![
        r_type("mul", FUNCT7_MULDIV, "000", mul(a(), b())),
        r_type("mulh", FUNCT7_MULDIV, "001", mul_high(true, true)),
        r_type("mulhsu", FUNCT7_MULDIV, "010", mul_high(true, false)),
        r_type("mulhu", FUNCT7_MULDIV, "011", mul_high(false, false)),
        r_type(
            "div",
            FUNCT7_MULDIV,
            "100",
            riscv_signed_divide(a(), b(), 32),
        ),
        r_type("divu", FUNCT7_MULDIV, "101", unsigned_divide(a(), b())),
        r_type(
            "rem",
            FUNCT7_MULDIV,
            "110",
            riscv_signed_remainder(a(), b(), 32),
        ),
        r_type("remu", FUNCT7_MULDIV, "111", unsigned_remainder(a(), b())),
    ]
}

pub fn gpr(identifier: u8) -> ArchitecturalRegister {
    ArchitecturalRegister {
        identifier,
        identifier_width: GPR_IDENTIFIER_WIDTH as u8,
        width: 32,
    }
}

pub fn pc_register() -> ArchitecturalRegister {
    ArchitecturalRegister {
        identifier: REG_PC.0,
        identifier_width: PC_IDENTIFIER_WIDTH as u8,
        width: 32,
    }
}

/// RV32IM with `x2` as a downward-growing stack pointer.
///
/// `x0` is listed so that register identifiers stay dense, but no effect
/// reads or writes it.
pub fn isa() -> ISA {
    ISA {
        registers: (0..32).map(gpr).collect(),
        instructions: instructions(),
        sp: StackPointer {
            register: gpr(REG_SP.0),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: pc_register(),
    }
}

fn one() -> Expr {
    constant(1, 1)
}

/// Trap entry: save the PC, cause and value, stack MIE into MPIE, clear
/// MIE and jump to the direct-mode `mtvec`. Hardware writes ignore the
/// software write masks.
fn trap_entry(core: &Core, cause: u32, tval: Expr) -> Vec<Effect> {
    let csr = |name| core.control_register(core.named(name));
    let status = csr("mstatus");
    let stacked = or_expr(
        and_expr(status.stored(), c32(!(MSTATUS_MIE | MSTATUS_MPIE))),
        shift_left(and_expr(status.stored(), c32(MSTATUS_MIE)), c32(4)),
    );
    vec![
        csr("mepc").write_raw(one(), pc()),
        csr("mcause").write_raw(one(), c32(cause)),
        csr("mtval").write_raw(one(), tval),
        status.write_raw(one(), stacked),
        write_pc_if(one(), and_expr(csr("mtvec").read(), c32(!3))),
    ]
}

const ECALL_BITS: &str = "00000000000000000000000001110011";
const EBREAK_BITS: &str = "00000000000100000000000001110011";

/// ECALL and EBREAK as encodings without effects, for decoding and policy
/// forms in the testbench profile only. Their behavior there is a board
/// convention, so they stay out of [`isa`] (see [`UNSUPPORTED_BY_SPEC`]).
pub fn encoding_only() -> Vec<Instruction> {
    vec![
        exact("ecall", ECALL_BITS, vec![]),
        exact("ebreak", EBREAK_BITS, vec![]),
    ]
}

fn exact(name: &str, bits: &'static str, effects: Vec<Effect>) -> Instruction {
    instruction(
        name,
        InstructionForm::new("base").fields([c(bits)]),
        effects,
    )
}

/// MRET: resume at `mepc`, MIE = MPIE, MPIE = 1. Only M-mode exists.
fn mret(core: &Core) -> Instruction {
    let csr = |name| core.control_register(core.named(name));
    let status = csr("mstatus");
    let restored = or_expr(
        or_expr(
            and_expr(status.stored(), c32(!MSTATUS_MIE)),
            logical_shift_right(and_expr(status.stored(), c32(MSTATUS_MPIE)), c32(4)),
        ),
        c32(MSTATUS_MPIE),
    );
    exact(
        "mret",
        "00110000001000000000000001110011",
        vec![
            status.write_raw(one(), restored),
            write_pc_if(one(), csr("mepc").read()),
        ],
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CsrOp {
    Write,
    Set,
    Clear,
}

/// One Zicsr instruction with a form per accessible CSR, named after it.
///
/// The CSR number is a named constant field, so effects select the CSR by
/// value. The source is `rs1` or the 5-bit `zimm`. CSRRW/CSRRWI always
/// write; CSRRS/CSRRC and their immediate forms write only for a nonzero
/// source field and are the only legal accesses to a read-only CSR, whose
/// forms fix that field to zero. The old value goes to `rd` (not `x0`).
fn csr_instruction(
    core: &Core,
    name: &str,
    funct3: &'static str,
    immediate: bool,
    op: CsrOp,
) -> Instruction {
    let source_field = if immediate { "zimm" } else { "rs1" };
    let source = if immediate {
        zero_extend(immediate_field("zimm"), 32)
    } else {
        x("rs1")
    };
    let mut result = Instruction::new(name, 32);
    let mut read = c32(0);
    for (i, csr) in core.csrs.iter().enumerate().rev() {
        let control = core.control_register(i);
        let selected = || field_is("csr", csr.address.into(), 12);
        read = select(selected(), control.read(), read);
        if csr.read_only && op == CsrOp::Write {
            continue;
        }
        let source_bits = if csr.read_only {
            named_constant(source_field, "00000")
        } else if immediate {
            imm("zimm", 5)
        } else {
            rs1()
        };
        result = result.form(InstructionForm::new(csr.name.clone()).fields([
            named_constant("csr", &format!("{:012b}", csr.address)),
            source_bits,
            c(funct3),
            rd(),
            c(OPCODE_SYSTEM),
        ]));
        if csr.read_only {
            continue;
        }
        let nonzero = not_expr(field_is(source_field, 0, 5));
        let (guard, value) = match op {
            CsrOp::Write => (selected(), source.clone()),
            CsrOp::Set => (
                and_expr(selected(), nonzero),
                or_expr(control.read(), source.clone()),
            ),
            CsrOp::Clear => (
                and_expr(selected(), nonzero),
                and_expr(control.read(), not_expr(source.clone())),
            ),
        };
        result = result.effect(control.write(guard, value));
    }
    // Forms were pushed last CSR first; restore declaration order.
    result.forms.reverse();
    result.effect(write_rd(read))
}

/// The core's CSRs, Zicsr, ECALL, EBREAK, MRET and illegal-instruction
/// trap. Empty for the testbench profile, whose conventions are not ISA
/// effects. The instruction order is the policy-form order of `isa.rs`:
/// ECALL and EBREAK join the base forms, the rest follow RV32M.
pub fn core_definition(core: &Core) -> CoreDefinition {
    if !core.machine_mode() {
        return CoreDefinition {
            name: "testbench".into(),
            ..Default::default()
        };
    }
    use CsrOp::*;
    CoreDefinition {
        name: "machine".into(),
        registers: (0..core.csrs.len())
            .map(|i| core.control_register(i))
            .collect(),
        instructions: vec![
            exact("ecall", ECALL_BITS, trap_entry(core, CAUSE_ECALL_M, c32(0))),
            exact(
                "ebreak",
                EBREAK_BITS,
                trap_entry(core, CAUSE_BREAKPOINT, c32(0)),
            ),
            csr_instruction(core, "csrrw", "001", false, Write),
            csr_instruction(core, "csrrs", "010", false, Set),
            csr_instruction(core, "csrrc", "011", false, Clear),
            csr_instruction(core, "csrrwi", "101", true, Write),
            csr_instruction(core, "csrrsi", "110", true, Set),
            csr_instruction(core, "csrrci", "111", true, Clear),
            mret(core),
        ],
        traps: vec![Trap::new(
            "illegal_instruction",
            32,
            trap_entry(core, CAUSE_ILLEGAL_INSTRUCTION, immediate_field("word")),
        )],
    }
}

/// [`isa`] extended by `core`. Equal to [`isa`] for the testbench profile.
pub fn core_isa(core: &Core) -> ISA {
    core_definition(core)
        .apply(isa())
        .expect("CSR identifiers lie outside the GPRs and PC")
}

/// Decodes a 32-bit word. Bit 31 is the first bit of each form.
pub fn decode_word(isa: &ISA, word: u32) -> Option<DecodedInstruction> {
    let bits: [Bit; 32] = std::array::from_fn(|i| {
        if word & (1 << (31 - i)) != 0 {
            Bit::High
        } else {
            Bit::Low
        }
    });
    isa.decode(&bits)
}

#[cfg(test)]
mod tests;
