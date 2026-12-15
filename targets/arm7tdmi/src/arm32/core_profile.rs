//! Core-defined (implementation-defined) behavior of the ARM7TDMI port.
//!
//! The base specification (`definitions.rs`) covers unprivileged ARM-state
//! code. Exceptions, processor modes and the SPSR belong to the core, so they
//! are layered on with `tailor_core::core_definition` per profile:
//!
//! - `Testbench` (default): the convention behind every existing result. No
//!   modes or SPSR exist. SWI, undefined and coprocessor words do not decode
//!   in the specification and stop the interpreter with an error. A
//!   data-processing S-form with Rd = PC writes the PC and leaves NZCV
//!   unchanged (the manual moves SPSR to CPSR, and there is no SPSR here).
//! - `Supervisor`: User, System, Supervisor and Undefined modes with banked
//!   R13/R14. SWI enters Supervisor mode at vector 0x08 and an undefined
//!   word (`undefined_word`) enters Undefined mode at 0x04: SPSR_mode =
//!   CPSR, R14_mode = address + 4, I = 1, T = 0, F kept (manual 3.9.1). An
//!   S-form data-processing write to the PC in Supervisor or Undefined mode
//!   also moves SPSR_mode to CPSR and switches banks (manual 4.5.4).
//!
//! Not modelled in either profile: MRS/MSR, LDM with the S bit (user bank or
//! CPSR restore), FIQ/IRQ/Abort modes, interrupts, aborts and Thumb state.
//! These words stay unsupported. Mode values outside the four modelled modes
//! cannot arise, because only trap entry and SPSR restore change the mode,
//! and both write a modelled mode; an SPSR whose mode is not Supervisor or
//! Undefined is treated as the User bank.
use tailor_core::core_definition::{ControlRegister, CoreDefinition, Trap};
use tailor_core::instruction_semantics::{
    Effect, Expr, Register, and_expr, bool_const, concat, constant, equal, extract, fixed_register,
    immediate_field, not_expr, or_expr, read_fixed_register, read_register, select, sub,
};
use tailor_core::isa_specification::{
    ArchitecturalRegister, ISA, Instruction, InstructionField, InstructionForm, c, field_in,
};

use super::definitions::{REG_C, REG_N, REG_PC, REG_V, REG_Z, cond, condition_holds, isa};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Profile {
    #[default]
    Testbench,
    Supervisor,
}

pub const MODE_USR: u32 = 0x10;
pub const MODE_SVC: u32 = 0x13;
pub const MODE_UND: u32 = 0x1b;
pub const MODE_SYS: u32 = 0x1f;
pub const VECTOR_UNDEFINED: u32 = 0x04;
pub const VECTOR_SWI: u32 = 0x08;
/// CPSR bits 7:0 at reset: Supervisor mode, IRQ and FIQ disabled.
pub const RESET_CONTROL: u32 = 0xd3;

/// Indices into [`Supervisor::ctl`]; control register `i` has identifier
/// `CONTROL_IDENTIFIER_BASE + i`, above the GPRs (0-15) and NZCV (16-19).
pub const CONTROL: usize = 0;
pub const SPSR_SVC: usize = 1;
pub const SPSR_UND: usize = 2;
/// Inactive-bank copies of R13 and R14 for bank `b` are `BANKED + 2 * b`
/// and `BANKED + 2 * b + 1`. The active bank lives in R13/R14 themselves.
pub const BANKED: usize = 3;
pub const CONTROL_IDENTIFIER_BASE: u8 = 20;
const NAMES: [&str; 9] = [
    "cpsr_control",
    "spsr_svc",
    "spsr_und",
    "r13_usr",
    "r14_usr",
    "r13_svc",
    "r14_svc",
    "r13_und",
    "r14_und",
];

/// Register banks: User/System share one.
pub const BANK_USR: usize = 0;
pub const BANK_SVC: usize = 1;
pub const BANK_UND: usize = 2;

/// Bank of a CPSR mode field. Unmodelled modes use the User bank.
pub fn bank_of(mode: u32) -> usize {
    match mode & 31 {
        MODE_SVC => BANK_SVC,
        MODE_UND => BANK_UND,
        _ => BANK_USR,
    }
}

/// SPSR index of a bank, if the mode has one.
pub fn spsr_of(bank: usize) -> Option<usize> {
    match bank {
        BANK_SVC => Some(SPSR_SVC),
        BANK_UND => Some(SPSR_UND),
        _ => None,
    }
}

/// Words that take the undefined-instruction trap on an ARM7TDMI without
/// coprocessors: the architecturally undefined space (bits 27:25 = 011,
/// bit 4 = 1) and every coprocessor instruction (bits 27:26 = 11, except SWI).
/// The trap, like any instruction, is skipped when the condition fails.
pub fn undefined_word(word: u32) -> bool {
    (word >> 25 & 7 == 3 && word >> 4 & 1 == 1) || (word >> 26 & 3 == 3 && word >> 24 & 15 != 15)
}

/// Interpreter state for the `Supervisor` profile, laid out like the
/// control registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Supervisor {
    pub ctl: [u32; 9],
}

impl Default for Supervisor {
    fn default() -> Self {
        let mut ctl = [0; 9];
        ctl[CONTROL] = RESET_CONTROL;
        Self { ctl }
    }
}

impl Supervisor {
    pub fn bank(&self) -> usize {
        bank_of(self.ctl[CONTROL])
    }

    /// Makes `to` the active bank of `regs`, saving the current one.
    pub fn switch_bank(&mut self, regs: &mut [u32; 16], to: usize) {
        let from = self.bank();
        if from != to {
            self.ctl[BANKED + 2 * from] = regs[13];
            self.ctl[BANKED + 2 * from + 1] = regs[14];
            regs[13] = self.ctl[BANKED + 2 * to];
            regs[14] = self.ctl[BANKED + 2 * to + 1];
        }
    }
}

fn control_registers() -> Vec<ControlRegister> {
    NAMES
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let width = if i == CONTROL { 8 } else { 32 };
            // SPSRs hold NZCV and the control byte; other bits read as zero.
            let mask = match i {
                CONTROL => 0xff,
                SPSR_SVC | SPSR_UND => 0xf000_00ff,
                _ => 0xffff_ffff,
            };
            ControlRegister {
                name: (*name).to_owned(),
                address: i as u32,
                register: ArchitecturalRegister {
                    identifier: CONTROL_IDENTIFIER_BASE + i as u8,
                    identifier_width: 5,
                    width,
                },
                reset: if i == CONTROL {
                    RESET_CONTROL.into()
                } else {
                    0
                },
                read_mask: mask,
                write_mask: mask,
                read_only: false,
            }
        })
        .collect()
}

fn gpr(register: u8) -> Expr {
    fixed_register(Register(register), 4)
}

fn read_gpr(register: u8) -> Expr {
    read_register(gpr(register), 32)
}

fn flag(register: Register) -> Expr {
    read_fixed_register(register, 5, 1)
}

/// Whether the 5-bit `mode` selects bank `bank`.
fn in_bank(mode: &Expr, bank: usize) -> Expr {
    let is = |m: u32| equal(mode.clone(), constant(m.into(), 5));
    match bank {
        BANK_SVC => is(MODE_SVC),
        BANK_UND => is(MODE_UND),
        _ => and_expr(not_expr(is(MODE_SVC)), not_expr(is(MODE_UND))),
    }
}

fn all(guards: impl IntoIterator<Item = Expr>) -> Expr {
    guards.into_iter().fold(bool_const(true), and_expr)
}

/// Effects that make the bank of `new` active when the bank of `current`
/// is active, under `guard`. Mirrors [`Supervisor::switch_bank`]. Only the
/// registers in `load` are loaded from the new bank; the caller writes the
/// others itself.
fn switch_bank(
    ctl: &[ControlRegister],
    guard: &Expr,
    current: &Expr,
    new: &Expr,
    load: &[u8],
) -> Vec<Effect> {
    let mut effects = vec![];
    for bank in [BANK_USR, BANK_SVC, BANK_UND] {
        let leaving = all([
            guard.clone(),
            in_bank(current, bank),
            not_expr(in_bank(new, bank)),
        ]);
        effects.push(ctl[BANKED + 2 * bank].write_raw(leaving.clone(), read_gpr(13)));
        effects.push(ctl[BANKED + 2 * bank + 1].write_raw(leaving, read_gpr(14)));
    }
    for &register in load {
        let offset = usize::from(register - 13);
        let stored = |bank: usize| ctl[BANKED + 2 * bank + offset].stored();
        let same = [BANK_USR, BANK_SVC, BANK_UND]
            .into_iter()
            .map(|b| and_expr(in_bank(current, b), in_bank(new, b)))
            .fold(bool_const(false), or_expr);
        let value = select(
            same,
            read_gpr(register),
            select(
                in_bank(new, BANK_SVC),
                stored(BANK_SVC),
                select(in_bank(new, BANK_UND), stored(BANK_UND), stored(BANK_USR)),
            ),
        );
        effects.push(Effect::write_register_if(
            guard.clone(),
            gpr(register),
            value,
        ));
    }
    effects
}

/// Exception entry into `mode` at `vector` under `guard` (manual 3.9.1).
fn entry(ctl: &[ControlRegister], guard: Expr, mode: u32, vector: u32) -> Vec<Effect> {
    let control = ctl[CONTROL].stored();
    let current = extract(control.clone(), 4, 0);
    let target = constant(mode.into(), 5);
    let cpsr = concat([
        flag(REG_N),
        flag(REG_Z),
        flag(REG_C),
        flag(REG_V),
        constant(0, 20),
        control.clone(),
    ]);
    let spsr = if mode == MODE_SVC { SPSR_SVC } else { SPSR_UND };
    // R14 of the new bank is the return address, not its stored value.
    let mut effects = switch_bank(ctl, &guard, &current, &target, &[13]);
    effects.extend([
        ctl[spsr].write_raw(guard.clone(), cpsr),
        // F is kept; I is set; T is cleared; the mode is replaced.
        ctl[CONTROL].write_raw(
            guard.clone(),
            or_expr(
                and_expr(control, constant(0x40, 8)),
                constant((0x80 | mode).into(), 8),
            ),
        ),
        Effect::write_register_if(
            guard.clone(),
            gpr(14),
            sub(read_fixed_register(REG_PC, 4, 32), constant(4, 32)),
        ),
        Effect::write_register_if(guard, gpr(REG_PC.0), constant(vector.into(), 32)),
    ]);
    effects
}

/// SPSR to CPSR for an S-form data-processing write to the PC in a mode
/// with an SPSR (manual 4.5.4). In User or System mode nothing changes.
fn spsr_restore(ctl: &[ControlRegister]) -> Vec<Effect> {
    let current = extract(ctl[CONTROL].stored(), 4, 0);
    let has_spsr = or_expr(in_bank(&current, BANK_SVC), in_bank(&current, BANK_UND));
    let guard = all([
        condition_holds(immediate_field("cond")),
        equal(immediate_field("set_flags"), constant(1, 1)),
        has_spsr,
    ]);
    let spsr = select(
        in_bank(&current, BANK_SVC),
        ctl[SPSR_SVC].stored(),
        ctl[SPSR_UND].stored(),
    );
    let new = extract(spsr.clone(), 4, 0);
    let mut effects = switch_bank(ctl, &guard, &current, &new, &[13, 14]);
    for (bit, register) in [(31, REG_N), (30, REG_Z), (29, REG_C), (28, REG_V)] {
        effects.push(Effect::write_register_if(
            guard.clone(),
            fixed_register(register, 5),
            extract(spsr.clone(), bit, bit),
        ));
    }
    effects.push(ctl[CONTROL].write_raw(guard, extract(spsr, 7, 0)));
    effects
}

/// The core layer of `profile`. `Testbench` adds nothing.
pub fn core_definition(profile: Profile) -> CoreDefinition {
    let mut core = CoreDefinition {
        name: format!("arm7tdmi-{profile:?}").to_lowercase(),
        ..CoreDefinition::default()
    };
    if profile == Profile::Testbench {
        return core;
    }
    let ctl = control_registers();
    let swi = InstructionForm::new("base")
        .fields([cond(), c("1111"), InstructionField::variable("comment", 24)])
        .when(field_in("cond", ["0xxx", "x0xx", "xx0x", "xxx0"]));
    let swi = entry(
        &ctl,
        condition_holds(immediate_field("cond")),
        MODE_SVC,
        VECTOR_SWI,
    )
    .into_iter()
    .fold(Instruction::new("swi", 32).form(swi), Instruction::effect);
    // Replaces the base instruction of the same name.
    let dproc_pc = spsr_restore(&ctl)
        .into_iter()
        .fold(super::definitions::branch_ops_dproc(), Instruction::effect);
    let cond_of_word = condition_holds(extract(immediate_field("word"), 31, 28));
    core.traps = vec![Trap::new(
        "undefined",
        32,
        entry(&ctl, cond_of_word, MODE_UND, VECTOR_UNDEFINED),
    )];
    core.instructions = vec![swi, dproc_pc];
    core.registers = ctl;
    core
}

/// The base ISA extended by `profile`.
pub fn core_isa(profile: Profile) -> ISA {
    core_definition(profile)
        .apply(isa())
        .expect("ARM control registers do not collide")
}
