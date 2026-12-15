//! Register and memory access sets derived from instruction effects.
//!
//! [`analyze`] folds the encoding's fields into each effect and collects what
//! remains. It drops an effect whose guard folds to false and the unused arm of
//! a select whose condition folds to a constant. A hardwired zero register
//! therefore needs no special case: a specification guards its writes with
//! `rd != 0`, and they vanish for `rd == 0`.
//!
//! If any remaining access cannot be named, the whole result is
//! [`Accesses::Unknown`]. Its query methods then assume that everything is read
//! and possibly written and that nothing is definitely written.
//!
//! The sets describe the specification, not a particular core. A memory read
//! whose value is discarded by the specification is not reported, even if
//! hardware would still issue it. This matters for loads into a hardwired zero
//! register from device memory. Advancing to the next instruction is a PC write
//! only if the specification states it as an effect.
use std::collections::{HashMap, HashSet};

use crate::{
    instruction_semantics::{Effect, Expr, OperandRef, Register, RegisterRef, ValueName},
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA},
};

/// Accesses made by one decoded instruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Accesses {
    Known(KnownAccesses),
    /// Assume that every register and memory location is accessed.
    Unknown(UnknownReason),
}

/// Complete access sets. All reads happen before any write.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct KnownAccesses {
    /// Registers whose old value can affect a guard, address, or written value.
    pub registers_read: HashSet<ArchitecturalRegister>,
    /// Registers overwritten in every execution.
    pub registers_definitely_written: HashSet<ArchitecturalRegister>,
    /// Registers overwritten in some execution. Includes the definite writes.
    ///
    /// A register here but not in the definite set can keep its old value. That
    /// value must stay live before the instruction if it is live after it. It is
    /// not repeated in `registers_read`, so liveness is
    /// `read | (live_after - definitely_written)`.
    pub registers_possibly_written: HashSet<ArchitecturalRegister>,
    pub memory_reads: Vec<MemoryAccess>,
    pub memory_writes: Vec<MemoryAccess>,
    /// Whether the program counter is in `registers_possibly_written`.
    pub may_write_pc: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoryAccess {
    /// Byte address over the register and memory state before the instruction.
    pub address: Expr,
    /// Number of bits accessed.
    pub width: u16,
    /// True if every execution makes this access. False means that it may occur.
    pub definite: bool,
}

/// First reason why an access set could not be derived.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnknownReason {
    /// The ISA has no instruction with this name, or has several with this name
    /// and different effects.
    Instruction(String),
    /// An effect uses a field which the decoded form lacks.
    MissingField(String),
    /// An effect uses a field with variable bits.
    VariableField(String),
    /// An effect uses a derived value which is missing or defined by itself.
    DerivedValue(String),
    /// The register number depends on state, or a register field exceeds 8 bits.
    RegisterSelector(Expr),
    /// The ISA does not define a register with this number and these widths.
    UndefinedRegister {
        identifier: u128,
        identifier_width: u16,
        width: u16,
    },
    /// A guard is not one bit wide, or a written value has no known width.
    Width(Expr),
}

impl Accesses {
    pub fn known(&self) -> Option<&KnownAccesses> {
        match self {
            Self::Known(known) => Some(known),
            Self::Unknown(_) => None,
        }
    }

    pub fn may_read(&self, register: &ArchitecturalRegister) -> bool {
        self.known()
            .is_none_or(|known| known.registers_read.contains(register))
    }

    pub fn may_write(&self, register: &ArchitecturalRegister) -> bool {
        self.known()
            .is_none_or(|known| known.registers_possibly_written.contains(register))
    }

    /// Whether the old value is dead here. False if the accesses are unknown.
    pub fn definitely_writes(&self, register: &ArchitecturalRegister) -> bool {
        self.known()
            .is_some_and(|known| known.registers_definitely_written.contains(register))
    }

    pub fn may_write_pc(&self) -> bool {
        self.known().is_none_or(|known| known.may_write_pc)
    }

    pub fn may_read_memory(&self) -> bool {
        self.known()
            .is_none_or(|known| !known.memory_reads.is_empty())
    }

    pub fn may_write_memory(&self) -> bool {
        self.known()
            .is_none_or(|known| !known.memory_writes.is_empty())
    }
}

/// Derive the accesses of an instruction decoded from `isa`.
///
/// Effects belong to the instruction definition, which is found by name. Use
/// [`analyze_effects`] with a `DecodeMatch` to skip that search.
///
/// # Panics
///
/// Panics on an expression with inconsistent operand widths, as
/// `Expr::collapse` does. Such a specification has no defined meaning.
pub fn analyze(isa: &ISA, decoded: &DecodedInstruction) -> Accesses {
    let mut definitions = isa
        .instructions
        .iter()
        .filter(|instruction| instruction.name == decoded.name);
    match definitions.next() {
        Some(first) if definitions.all(|other| other.effects == first.effects) => {
            analyze_effects(isa, &first.effects, decoded)
        }
        _ => Accesses::Unknown(UnknownReason::Instruction(decoded.name.clone())),
    }
}

/// Derive the accesses of `effects` using the fields and form of `decoded`.
/// `isa` supplies the registers and program counter. Panics as [`analyze`] does.
pub fn analyze_effects(isa: &ISA, effects: &[Effect], decoded: &DecodedInstruction) -> Accesses {
    let mut collector = Collector {
        isa,
        decoded,
        checked: HashMap::new(),
        found: KnownAccesses::default(),
    };
    match effects
        .iter()
        .try_for_each(|effect| collector.effect(effect))
    {
        Ok(()) => Accesses::Known(collector.found),
        Err(reason) => Accesses::Unknown(reason),
    }
}

struct Collector<'a> {
    isa: &'a ISA,
    decoded: &'a DecodedInstruction,
    /// Derived values already checked by `check_references`. False marks one
    /// that is still being checked, so that meeting it again shows a cycle.
    checked: HashMap<ValueName, bool>,
    found: KnownAccesses,
}

impl Collector<'_> {
    fn effect(&mut self, effect: &Effect) -> Result<(), UnknownReason> {
        let (Effect::WriteRegister { guard, .. } | Effect::WriteMemory { guard, .. }) = effect;
        let guard = self.fold(guard)?;
        if guard.expr_width() != Some(1) {
            return Err(UnknownReason::Width(guard));
        }
        let definite = match &guard {
            Expr::Const { value, .. } if value & 1 == 0 => return Ok(()),
            Expr::Const { .. } => true,
            _ => false,
        };
        // The guard itself is always evaluated. The rest matters only if it holds.
        self.reads(&guard, true)?;
        match effect {
            Effect::WriteRegister {
                register, value, ..
            } => {
                let register = self.fold(register)?;
                let value = self.fold(value)?;
                self.reads(&value, definite)?;
                let Some(width) = value.expr_width() else {
                    return Err(UnknownReason::Width(value));
                };
                let register = self.register(&register, width)?;
                if definite {
                    self.found.registers_definitely_written.insert(register);
                }
                self.found.registers_possibly_written.insert(register);
                self.found.may_write_pc |= register == self.isa.pc;
            }
            Effect::WriteMemory {
                address,
                value,
                width,
                ..
            } => {
                let address = self.fold(address)?;
                let value = self.fold(value)?;
                self.reads(&address, definite)?;
                self.reads(&value, definite)?;
                record(&mut self.found.memory_writes, &address, *width, definite);
            }
        }
        Ok(())
    }

    /// Resolve fields and derived values, then fold constant subexpressions.
    fn fold(&mut self, expr: &Expr) -> Result<Expr, UnknownReason> {
        self.check_references(expr)?;
        // `collapse` leaves register numbers symbolic. As constants, they also
        // fold guards which compare a register operand with a fixed register.
        let expr = selectors_to_constants(expr.clone().collapse(self.decoded));
        Ok(constants_to_selectors(expr.collapse(self.decoded)))
    }

    /// Report references which `Expr::collapse` would reject with a panic. This
    /// also covers unreachable arms, because `collapse` visits them.
    fn check_references(&mut self, expr: &Expr) -> Result<(), UnknownReason> {
        match expr {
            Expr::Operand(OperandRef::ImmediateField(name)) => self.check_field(name).map(|_| ()),
            Expr::Operand(OperandRef::RegisterField(RegisterRef::FromField(name))) => {
                if u8::try_from(self.check_field(name)?).is_err() {
                    return Err(UnknownReason::RegisterSelector(expr.clone()));
                }
                Ok(())
            }
            Expr::DerivedValue(name) => {
                match self.checked.get(name) {
                    Some(true) => return Ok(()),
                    Some(false) => return Err(UnknownReason::DerivedValue(name.0.clone())),
                    None => {}
                }
                let values = &self.decoded.form.derived_values;
                let Some(derived) = values.iter().find(|value| value.name == *name) else {
                    return Err(UnknownReason::DerivedValue(name.0.clone()));
                };
                self.checked.insert(name.clone(), false);
                self.check_references(&derived.value)?;
                self.checked.insert(name.clone(), true);
                Ok(())
            }
            _ => try_children(expr, |child| self.check_references(child)),
        }
    }

    fn check_field(&self, name: &str) -> Result<u128, UnknownReason> {
        let value = self
            .decoded
            .field_value(name)
            .ok_or_else(|| UnknownReason::MissingField(name.to_string()))?;
        if !value.bits.iter().all(|bit| bit.is_concrete()) {
            return Err(UnknownReason::VariableField(name.to_string()));
        }
        Ok(value.to_int())
    }

    /// Collect the state read by a folded expression. `definite` is false when
    /// the expression is evaluated only under some unresolved condition.
    fn reads(&mut self, expr: &Expr, definite: bool) -> Result<(), UnknownReason> {
        match expr {
            Expr::ReadRegister { register, width } => {
                let register = self.register(register, *width)?;
                self.found.registers_read.insert(register);
                Ok(())
            }
            Expr::Select {
                condition,
                when_true,
                when_false,
            } => {
                self.reads(condition, definite)?;
                self.reads(when_true, false)?;
                self.reads(when_false, false)
            }
            Expr::ReadMemory { address, width } => {
                record(&mut self.found.memory_reads, address, *width, definite);
                self.reads(address, definite)
            }
            _ => try_children(expr, |child| self.reads(child, definite)),
        }
    }

    fn register(
        &self,
        selector: &Expr,
        width: u16,
    ) -> Result<ArchitecturalRegister, UnknownReason> {
        // Folding leaves destinations as constants and read selectors as fixed
        // register operands.
        let (identifier, identifier_width) = match selector {
            Expr::Const { value, width } => (*value, *width),
            Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
                register,
                identifier_width,
            })) => (register.0.into(), *identifier_width),
            _ => return Err(UnknownReason::RegisterSelector(selector.clone())),
        };
        // Widths are part of a register's identity in the solver's state model,
        // so a partial-width access is not treated as a full one.
        self.isa
            .registers
            .iter()
            .chain([&self.isa.pc])
            .find(|r| {
                u128::from(r.identifier) == identifier
                    && u16::from(r.identifier_width) == identifier_width
                    && u16::from(r.width) == width
            })
            .copied()
            .ok_or(UnknownReason::UndefinedRegister {
                identifier,
                identifier_width,
                width,
            })
    }
}

/// Merge repeated accesses, keeping the stronger certainty.
fn record(accesses: &mut Vec<MemoryAccess>, address: &Expr, width: u16, definite: bool) {
    match accesses
        .iter_mut()
        .find(|access| access.width == width && access.address == *address)
    {
        Some(access) => access.definite |= definite,
        None => accesses.push(MemoryAccess {
            address: address.clone(),
            width,
            definite,
        }),
    }
}

/// `Expr::visit_children` with early return. New operators need no change here.
fn try_children(
    expr: &Expr,
    mut visit: impl FnMut(&Expr) -> Result<(), UnknownReason>,
) -> Result<(), UnknownReason> {
    let mut result = Ok(());
    expr.visit_children(|child| {
        if result.is_ok() {
            result = visit(child);
        }
    });
    result
}

fn selectors_to_constants(expr: Expr) -> Expr {
    match expr {
        Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
            register,
            identifier_width,
        })) => Expr::Const {
            value: register.0.into(),
            width: identifier_width,
        },
        expr => expr.map_children(selectors_to_constants),
    }
}

/// Use one spelling for register numbers, so that equal addresses compare equal
/// however the number was encoded. A number that does not fit stays a constant,
/// which matches no register.
fn constants_to_selectors(expr: Expr) -> Expr {
    let selector = |expr: Expr| match expr {
        Expr::Const { value, width } if u8::try_from(value).is_ok() => {
            Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
                register: Register(value as u8),
                identifier_width: width,
            }))
        }
        expr => expr,
    };
    match expr {
        Expr::ReadRegister { register, width } => Expr::ReadRegister {
            register: Box::new(selector(constants_to_selectors(*register))),
            width,
        },
        expr => expr.map_children(constants_to_selectors),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        bit::BitPattern,
        instruction_semantics::{
            add, and_expr, concat, constant, derived_value, equal, field_is, fixed_register,
            immediate_field, not_expr, read_fixed_register, read_memory, read_register,
            read_register_field, register_field, select, unsigned_divide, unsigned_remainder,
            zero_extend,
        },
        isa_specification::{
            DerivedValue, Instruction, InstructionField, InstructionForm, StackDirection,
            StackPointer,
        },
    };

    const PC: u8 = 31;

    fn x(identifier: u8) -> ArchitecturalRegister {
        ArchitecturalRegister {
            identifier,
            identifier_width: 5,
            width: 32,
        }
    }

    fn set<const N: usize>(identifiers: [u8; N]) -> HashSet<ArchitecturalRegister> {
        identifiers.map(x).into()
    }

    fn fixed(identifier: u8) -> Expr {
        fixed_register(Register(identifier), 5)
    }

    fn read(identifier: u8) -> Expr {
        read_fixed_register(Register(identifier), 5, 32)
    }

    /// Analyze one encoding of `rd:5 rs:5 flag:1` with the given effects.
    fn run_with(form: InstructionForm, effects: Vec<Effect>, word: &str) -> Accesses {
        let mut instruction = Instruction::new("test", 11).form(form.fields([
            InstructionField::variable("rd", 5),
            InstructionField::variable("rs", 5),
            InstructionField::variable("flag", 1),
        ]));
        instruction.effects = effects;
        let isa = ISA {
            registers: (0..8).map(x).collect(),
            instructions: vec![instruction],
            sp: StackPointer {
                register: x(2),
                stack_size: 0,
                direction: StackDirection::Downwards,
            },
            pc: x(PC),
        };
        let bits = BitPattern::parse(&word.replace('_', "")).bits;
        analyze(&isa, &isa.decode(&bits).unwrap())
    }

    fn run(effects: Vec<Effect>, word: &str) -> Accesses {
        run_with(InstructionForm::new("base"), effects, word)
    }

    fn known(accesses: Accesses) -> KnownAccesses {
        match accesses {
            Accesses::Known(known) => known,
            Accesses::Unknown(reason) => panic!("unexpected unknown: {reason:?}"),
        }
    }

    #[test]
    fn hardwired_zero_write_disappears_when_its_guard_is_false() {
        // Compare a register operand, not an immediate field, to exercise the
        // folding of register numbers.
        let effects = vec![Effect::write_register_if(
            not_expr(equal(register_field("rd"), fixed(0))),
            register_field("rd"),
            add(read_register_field("rs", 32), constant(1, 32)),
        )];
        assert_eq!(
            known(run(effects.clone(), "00000_00011_0")),
            KnownAccesses::default()
        );
        let one = known(run(effects, "00001_00011_0"));
        assert_eq!(one.registers_read, set([3]));
        assert_eq!(one.registers_definitely_written, set([1]));
        assert_eq!(one.registers_possibly_written, set([1]));
        assert!(!one.may_write_pc);
    }

    #[test]
    fn division_reads_both_operands_and_has_no_side_effect() {
        // Division by zero is defined in the semantics, so neither operator
        // adds a possible trap or memory access.
        let effects = vec![
            Effect::write_register(fixed(1), unsigned_divide(read(3), read(4))),
            Effect::write_register(fixed(2), unsigned_remainder(read(5), read(6))),
        ];
        let found = known(run(effects, "00000_00000_0"));
        assert_eq!(found.registers_read, set([3, 4, 5, 6]));
        assert_eq!(found.registers_definitely_written, set([1, 2]));
        assert!(found.memory_reads.is_empty() && found.memory_writes.is_empty());
        assert!(!found.may_write_pc);
    }

    #[test]
    fn unreachable_select_arm_is_not_read() {
        let value = select(field_is("flag", 1, 1), read(4), read_memory(read(5), 32));
        let effects = vec![Effect::write_register(fixed(1), value)];
        let taken = known(run(effects.clone(), "00000_00000_1"));
        assert_eq!(taken.registers_read, set([4]));
        assert!(taken.memory_reads.is_empty());
        let other = known(run(effects, "00000_00000_0"));
        assert_eq!(other.registers_read, set([5]));
        assert!(other.memory_reads[0].definite);
    }

    #[test]
    fn unresolved_guard_makes_writes_and_loads_possible() {
        let guard = equal(read(6), constant(0, 32));
        let accesses = run(
            vec![
                Effect::write_register_if(
                    guard.clone(),
                    fixed(1),
                    zero_extend(read_memory(read(2), 8), 32),
                ),
                Effect::write_memory_if(guard.clone(), read(3), read(4), 32),
                Effect::write_register_if(guard, fixed(PC), read(5)),
            ],
            "00000_00000_0",
        );
        assert!(accesses.may_write_pc() && accesses.may_write(&x(1)));
        assert!(!accesses.definitely_writes(&x(1)));
        let found = known(accesses);
        assert_eq!(found.registers_read, set([2, 3, 4, 5, 6]));
        assert_eq!(found.registers_definitely_written, set([]));
        assert_eq!(found.registers_possibly_written, set([1, PC]));
        let access = |address, width| MemoryAccess {
            address,
            width,
            definite: false,
        };
        assert_eq!(found.memory_reads, [access(read(2), 8)]);
        assert_eq!(found.memory_writes, [access(read(3), 32)]);
    }

    #[test]
    fn memory_certainty_is_joined_and_select_arms_are_possible() {
        let load = |r| read_memory(read(r), 32);
        let choose = select(equal(load(1), constant(0, 32)), load(2), load(3));
        let found = known(run(
            vec![
                Effect::write_register(fixed(4), choose),
                Effect::write_register(fixed(5), load(2)),
            ],
            "00000_00000_0",
        ));
        let certain: Vec<_> = found
            .memory_reads
            .iter()
            .map(|access| (access.address.clone(), access.definite))
            .collect();
        assert_eq!(
            certain,
            [(read(1), true), (read(2), true), (read(3), false)]
        );
    }

    #[test]
    fn computed_constant_register_numbers_resolve() {
        // A compressed encoding offsets a short register field by a constant.
        let register = concat([constant(1, 4), immediate_field("flag")]);
        let found = known(run(
            vec![Effect::write_register(
                register.clone(),
                read_memory(read_register(register, 32), 32),
            )],
            "00000_00000_1",
        ));
        assert_eq!(found.registers_read, set([3]));
        assert_eq!(found.registers_definitely_written, set([3]));
        assert_eq!(found.memory_reads[0].address, read(3));
    }

    #[test]
    fn unresolved_accesses_are_unknown_and_assume_everything() {
        // The selector depends on state, so any register may be read.
        let selector = zero_extend(read_fixed_register(Register(1), 5, 32), 32);
        let dynamic = read_register(selector.clone(), 32);
        let accesses = run(
            vec![Effect::write_register(fixed(2), dynamic)],
            "00000_00000_0",
        );
        assert_eq!(
            accesses,
            Accesses::Unknown(UnknownReason::RegisterSelector(selector.clone()))
        );
        assert!(accesses.known().is_none());
        assert!(accesses.may_read(&x(7)) && accesses.may_write(&x(7)));
        assert!(!accesses.definitely_writes(&x(2)));
        assert!(accesses.may_write_pc());
        assert!(accesses.may_read_memory() && accesses.may_write_memory());

        let reason = |effects| match run(effects, "00000_00000_0") {
            Accesses::Unknown(reason) => reason,
            Accesses::Known(known) => panic!("expected unknown, got {known:?}"),
        };
        let write = |value| vec![Effect::write_register(fixed(2), value)];
        assert_eq!(
            reason(vec![Effect::write_register(selector.clone(), read(1))]),
            UnknownReason::RegisterSelector(selector)
        );
        assert_eq!(
            reason(write(read(9))),
            UnknownReason::UndefinedRegister {
                identifier: 9,
                identifier_width: 5,
                width: 32
            }
        );
        // A narrow access names a different register file in the state model.
        assert!(matches!(
            reason(write(read_fixed_register(Register(1), 5, 8))),
            UnknownReason::UndefinedRegister { width: 8, .. }
        ));
        assert_eq!(
            reason(write(immediate_field("absent"))),
            UnknownReason::MissingField("absent".into())
        );
        assert_eq!(
            reason(write(derived_value("absent"))),
            UnknownReason::DerivedValue("absent".into())
        );
        assert!(matches!(
            reason(vec![Effect::write_register_if(read(1), fixed(2), read(1))]),
            UnknownReason::Width(_)
        ));
    }

    #[test]
    fn variable_fields_and_recursive_derived_values_are_unknown() {
        let value = read_register_field("rs", 32);
        let effects = vec![Effect::write_register(fixed(1), value)];
        assert_eq!(
            run(effects, "00000_0000x_0"),
            Accesses::Unknown(UnknownReason::VariableField("rs".into()))
        );
        let dv = |name: &str, value| DerivedValue {
            name: ValueName(name.into()),
            value,
        };
        let form = InstructionForm::new("base")
            .derived_value(dv("a", derived_value("b")))
            .derived_value(dv("b", derived_value("a")));
        assert_eq!(
            run_with(
                form,
                vec![Effect::write_register(fixed(1), derived_value("a"))],
                "00000_00000_0"
            ),
            Accesses::Unknown(UnknownReason::DerivedValue("a".into()))
        );
    }

    #[test]
    fn instruction_lookup_is_by_name_and_rejects_different_effects() {
        let form = || InstructionForm::new("f").field(InstructionField::constant("0"));
        let make = |r| {
            Instruction::new("same", 1)
                .form(form())
                .effect(Effect::write_register(fixed(1), read(r)))
        };
        let mut isa = ISA {
            registers: (0..8).map(x).collect(),
            instructions: vec![make(2), make(2)],
            sp: StackPointer {
                register: x(2),
                stack_size: 0,
                direction: StackDirection::Downwards,
            },
            pc: x(PC),
        };
        let mut decoded = make(2).find_match(&BitPattern::parse("0").bits).unwrap();
        assert_eq!(known(analyze(&isa, &decoded)).registers_read, set([2]));
        isa.instructions[1] = make(3);
        assert!(analyze(&isa, &decoded).known().is_none());
        decoded.name = "other".into();
        assert!(analyze(&isa, &decoded).known().is_none());
    }

    #[test]
    fn contradictory_constant_terms_fold_a_mixed_guard() {
        let guard = and_expr(equal(read(1), read(2)), field_is("flag", 1, 1));
        let effects = vec![Effect::write_register_if(guard, fixed(3), read(4))];
        assert_eq!(
            known(run(effects, "00000_00000_0")),
            KnownAccesses::default()
        );
    }
}
