//! Core-supplied definitions layered on a base ISA specification.
//!
//! An ISA manual leaves some behavior to the implementation: control and
//! status registers, trap entry, return from trap, and which encodings
//! trap. A [`CoreDefinition`] supplies that behavior for one core so that it
//! is specified with the same effects as the base instructions instead of
//! being dropped as unsupported. It is target neutral: a target decides how
//! its configuration maps onto control registers and instructions.
//!
//! [`CoreDefinition::apply`] returns the base [`ISA`] with
//!
//! - every control register added to `ISA::registers`, so effects may read
//!   and write it as a fixed register;
//! - every core instruction appended, or replacing the base instruction of
//!   the same name (an override, e.g. a core-specific ECALL).
//!
//! Traps raised by the core rather than by an instruction (for example an
//! illegal-instruction trap) are [`Trap`]s. They are kept out of
//! `ISA::instructions`, so they never decode, but they are ordinary
//! instructions whose single form matches any word of the trap width. To
//! evaluate one, decode the faulting word with [`Trap::decode`] and prepare
//! it against [`Trap::evaluation_isa`] of the extended ISA.
use crate::bit::{Bit, BitPattern};
use crate::instruction_semantics::{
    Effect, Expr, Register, and_expr, constant, fixed_register, or_expr, read_fixed_register,
};
use crate::isa_specification::{
    ArchitecturalRegister, DecodedInstruction, ISA, Instruction, InstructionField, InstructionForm,
};

/// A register defined by the core rather than the base ISA, such as a CSR.
///
/// Bits outside `read_mask` read as zero. Software writes change only bits
/// inside `write_mask` and keep the stored value elsewhere, which models
/// read-only and WARL fields whose legal values are a fixed bit pattern.
/// Hardware updates (trap entry) are written with [`Self::write_raw`] and are
/// not subject to `write_mask`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ControlRegister {
    pub name: String,
    /// Architectural address, e.g. the 12-bit CSR number.
    pub address: u32,
    /// Identifier in the specification's register space. It must not
    /// collide with any base register.
    pub register: ArchitecturalRegister,
    pub reset: u128,
    pub read_mask: u128,
    pub write_mask: u128,
    /// Software writes are illegal, not merely ignored.
    pub read_only: bool,
}

impl ControlRegister {
    fn width(&self) -> u16 {
        self.register.width.into()
    }

    fn all_ones(&self) -> u128 {
        u128::MAX >> (128 - u32::from(self.register.width))
    }

    fn selector(&self) -> Expr {
        fixed_register(
            Register(self.register.identifier),
            self.register.identifier_width.into(),
        )
    }

    /// The stored value, before `read_mask`.
    pub fn stored(&self) -> Expr {
        read_fixed_register(
            Register(self.register.identifier),
            self.register.identifier_width.into(),
            self.width(),
        )
    }

    /// The value software reads.
    pub fn read(&self) -> Expr {
        and_expr(self.stored(), constant(self.read_mask, self.width()))
    }

    /// A software write of `value` under `guard`, honoring `write_mask`.
    pub fn write(&self, guard: Expr, value: Expr) -> Effect {
        let keep = constant(!self.write_mask & self.all_ones(), self.width());
        let change = constant(self.write_mask, self.width());
        Effect::write_register_if(
            guard,
            self.selector(),
            or_expr(and_expr(self.stored(), keep), and_expr(value, change)),
        )
    }

    /// A hardware write of `value` under `guard`, ignoring `write_mask`.
    pub fn write_raw(&self, guard: Expr, value: Expr) -> Effect {
        Effect::write_register_if(guard, self.selector(), value)
    }

    /// Concrete counterpart of [`Self::read`].
    pub fn read_value(&self, stored: u128) -> u128 {
        stored & self.read_mask
    }

    /// Concrete counterpart of [`Self::write`].
    pub fn written_value(&self, stored: u128, value: u128) -> u128 {
        ((stored & !self.write_mask) | (value & self.write_mask)) & self.all_ones()
    }
}

/// A trap the core raises without a decoded instruction of its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trap {
    /// Instruction named after the trap with one form of `width` free bits
    /// in a field named `word`. Effects may read `word` (the faulting
    /// encoding) and registers, including the PC.
    pub instruction: Instruction,
}

impl Trap {
    pub fn new(name: impl Into<String>, width: usize, effects: Vec<Effect>) -> Self {
        let form = InstructionForm::new("any").field(InstructionField::variable("word", width));
        let instruction = effects.into_iter().fold(
            Instruction::new(name, width).form(form),
            Instruction::effect,
        );
        Self { instruction }
    }

    /// Decodes `bits` as the faulting word of this trap.
    pub fn decode(&self, bits: &[Bit]) -> Option<DecodedInstruction> {
        self.instruction.find_match(bits)
    }

    /// `extended` with this trap as its only instruction, so that a
    /// decoded fault can be prepared and evaluated without the trap ever
    /// decoding in the real ISA.
    pub fn evaluation_isa(&self, extended: &ISA) -> ISA {
        ISA {
            instructions: vec![self.instruction.clone()],
            ..extended.clone()
        }
    }
}

/// Core-specific registers, instructions and traps for one base ISA.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CoreDefinition {
    pub name: String,
    pub registers: Vec<ControlRegister>,
    /// Added instructions, or replacements for base instructions of the
    /// same name.
    pub instructions: Vec<Instruction>,
    pub traps: Vec<Trap>,
}

impl CoreDefinition {
    pub fn register(&self, name: &str) -> Option<&ControlRegister> {
        self.registers.iter().find(|r| r.name == name)
    }

    pub fn trap(&self, name: &str) -> Option<&Trap> {
        self.traps.iter().find(|t| t.instruction.name == name)
    }

    /// The base ISA extended by this core. Fails if a control register
    /// collides with a base register or another control register, or if a
    /// reset value does not fit its register.
    pub fn apply(&self, mut base: ISA) -> Result<ISA, String> {
        for (i, control) in self.registers.iter().enumerate() {
            let id = control.register;
            let clash = base
                .registers
                .iter()
                .chain([&base.pc, &base.sp.register])
                .chain(self.registers[..i].iter().map(|r| &r.register))
                .any(|r| r.identifier == id.identifier);
            if clash {
                return Err(format!(
                    "control register {} reuses identifier {}",
                    control.name, id.identifier
                ));
            }
            if self.registers[..i]
                .iter()
                .any(|r| r.address == control.address || r.name == control.name)
            {
                return Err(format!(
                    "control register {} is defined twice",
                    control.name
                ));
            }
            if control.reset & !control.all_ones() != 0 {
                return Err(format!("reset value of {} is too wide", control.name));
            }
            base.registers.push(id);
        }
        for instruction in &self.instructions {
            match base
                .instructions
                .iter_mut()
                .find(|i| i.name == instruction.name)
            {
                Some(existing) => *existing = instruction.clone(),
                None => base.instructions.push(instruction.clone()),
            }
        }
        Ok(base)
    }
}

/// A named constant field, for forms that fix a field another form of the
/// same instruction leaves free (effects refer to fields by name).
pub fn named_constant(name: &str, bits: &str) -> InstructionField {
    InstructionField::named(name, BitPattern::parse(bits))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluator::{PreparedInstruction, ReadState, State};
    use crate::instruction_semantics::constant;
    use crate::isa_specification::{StackDirection, StackPointer, c};
    use crate::semantic_matching::BitWord;
    use std::collections::HashMap;

    fn base() -> ISA {
        let r = |identifier| ArchitecturalRegister {
            identifier,
            identifier_width: 4,
            width: 8,
        };
        ISA {
            registers: vec![r(0), r(1)],
            instructions: vec![
                Instruction::new("nop", 4).form(InstructionForm::new("n").field(c("0000"))),
            ],
            sp: StackPointer {
                register: r(1),
                stack_size: 4,
                direction: StackDirection::Downwards,
            },
            pc: r(15),
        }
    }

    fn status() -> ControlRegister {
        ControlRegister {
            name: "status".into(),
            address: 7,
            register: ArchitecturalRegister {
                identifier: 64,
                identifier_width: 8,
                width: 8,
            },
            reset: 0x80,
            read_mask: 0xf0,
            write_mask: 0x30,
            read_only: false,
        }
    }

    #[derive(Default)]
    struct Regs(HashMap<(u128, u16), u128>);
    impl ReadState for Regs {
        fn read_register(&self, s: BitWord) -> Result<BitWord, crate::evaluator::Fault> {
            Ok(BitWord::new(
                *self.0.get(&(s.value, s.width)).unwrap_or(&0),
                8,
            ))
        }
        fn register_width(&self, _: BitWord) -> Result<u16, crate::evaluator::Fault> {
            Ok(8)
        }
        fn read_byte(&self, _: u128) -> Result<u8, crate::evaluator::Fault> {
            Err(crate::evaluator::Fault::Unmapped)
        }
        fn check_store(&self, _: u128) -> Result<(), crate::evaluator::Fault> {
            Err(crate::evaluator::Fault::Unmapped)
        }
    }
    impl State for Regs {
        fn write_register(&mut self, s: BitWord, v: BitWord) {
            self.0.insert((s.value, s.width), v.value);
        }
        fn write_byte(&mut self, _: u128, _: u8) {}
    }

    /// Registers are added, same-name instructions are replaced, and masked
    /// writes keep the bits outside `write_mask`.
    #[test]
    fn apply_adds_registers_and_overrides_instructions() {
        let status = status();
        let set = Instruction::new("nop", 4)
            .form(InstructionForm::new("n").field(c("0000")))
            .effect(status.write(constant(1, 1), constant(0xff, 8)));
        let core = CoreDefinition {
            name: "test".into(),
            registers: vec![status.clone()],
            instructions: vec![set],
            traps: vec![Trap::new(
                "fault",
                4,
                vec![status.write_raw(constant(1, 1), constant(1, 8))],
            )],
        };
        let isa = core.apply(base()).unwrap();
        assert_eq!(isa.registers.len(), 3);
        assert_eq!(isa.instructions.len(), 1);
        assert_eq!(isa.instructions[0].effects.len(), 1);

        let decoded = isa.decode(&[Bit::Low; 4]).unwrap();
        let prepared = PreparedInstruction::new(&decoded, &isa).unwrap();
        let mut state = Regs::default();
        state.0.insert((64, 8), 0x8c);
        prepared.execute(&mut state).unwrap();
        assert_eq!(state.0[&(64, 8)], 0xbc);
        assert_eq!(state.0[&(64, 8)], status.written_value(0x8c, 0xff));
        assert_eq!(status.read_value(0xbc), 0xb0);

        // Traps evaluate against the extended ISA but never decode from it.
        let trap = core.trap("fault").unwrap();
        let faulting = trap.decode(&[Bit::High; 4]).unwrap();
        assert!(isa.decode(&[Bit::High; 4]).is_none());
        let prepared = PreparedInstruction::new(&faulting, &trap.evaluation_isa(&isa)).unwrap();
        prepared.execute(&mut state).unwrap();
        assert_eq!(state.0[&(64, 8)], 1);
    }

    #[test]
    fn apply_rejects_collisions() {
        let mut clash = status();
        clash.register.identifier = 1;
        let core = CoreDefinition {
            registers: vec![clash],
            ..Default::default()
        };
        assert!(core.apply(base()).is_err());
        let twice = CoreDefinition {
            registers: vec![status(), {
                let mut s = status();
                s.register.identifier = 65;
                s
            }],
            ..Default::default()
        };
        assert!(twice.apply(base()).is_err());
    }
}
