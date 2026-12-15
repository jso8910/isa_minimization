//! Strict concrete evaluator for the shared instruction semantics.
//!
//! This is an oracle: anything it cannot define is an [`EvalError`], never a
//! skipped effect. Prepare an instruction once with [`PreparedInstruction::new`],
//! then run it on any state implementing [`State`]. See `docs/evaluator.md`.
//!
//! Memory is little-endian and byte-addressed, and byte addresses wrap at the
//! width of the address expression, as in the Z3 model.

use crate::{
    instruction_semantics::{Effect, Expr, OperandRef, RegisterRef, constant},
    isa_specification::{DecodedInstruction, ISA},
    semantic_matching::{BitWord, MachineState, bit_mask},
};
use thiserror::Error;

/// Why a state refuses an access.
#[derive(Clone, Copy, Debug, Error, PartialEq, Eq)]
pub enum Fault {
    #[error("unmapped")]
    Unmapped,
    #[error("uninitialized")]
    Uninitialized,
    #[error("read-only")]
    ReadOnly,
    #[error("misaligned")]
    Misaligned,
}

#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum EvalError {
    #[error("instruction {0} is not in the ISA")]
    UnknownInstruction(String),
    #[error("no value for {0}")]
    Unresolved(String),
    #[error("derived value {0} refers to itself")]
    RecursiveDerivedValue(String),
    #[error("{context}: expected {expected} bits, got {actual}")]
    WidthMismatch {
        context: &'static str,
        expected: u16,
        actual: u16,
    },
    #[error("{context}: unsupported width {width}")]
    InvalidWidth { context: &'static str, width: u32 },
    #[error("cannot extract bits {high}:{low} from {width} bits")]
    InvalidExtract { high: u16, low: u16, width: u16 },
    #[error("ISA has no {width}-bit register {} with a {}-bit identifier", selector.value, selector.width)]
    UnknownRegister { selector: BitWord, width: u16 },
    #[error("register {}: {fault}", selector.value)]
    Register { selector: BitWord, fault: Fault },
    #[error("memory {address:#x}: {fault}")]
    Memory { address: u128, fault: Fault },
    #[error("register {} is written twice", selector.value)]
    ConflictingRegisterWrite { selector: BitWord },
    #[error("memory {address:#x} is written twice")]
    ConflictingMemoryWrite { address: u128 },
}

type Result<T> = std::result::Result<T, EvalError>;

/// Read side of a machine state.
///
/// A register selector carries its identifier width because that width is part
/// of the register's name in an `ISA`. An adapter with one flat register
/// file can use `selector.value` alone.
pub trait ReadState {
    fn read_register(&self, selector: BitWord) -> std::result::Result<BitWord, Fault>;
    /// Width of the register, whether or not it holds a value yet.
    fn register_width(&self, selector: BitWord) -> std::result::Result<u16, Fault>;
    fn read_byte(&self, address: u128) -> std::result::Result<u8, Fault>;
    /// Reports whether one byte can be stored. Called before any write commits.
    fn check_store(&self, address: u128) -> std::result::Result<(), Fault>;
    /// Checks a whole load or store. The semantics leave alignment to the ISA,
    /// so an adapter that must reject misaligned accesses does it here.
    fn check_access(&self, _address: u128, _bytes: u16) -> std::result::Result<(), Fault> {
        Ok(())
    }
}

/// Write side of a machine state. Writes have already passed every check.
pub trait State: ReadState {
    fn write_register(&mut self, selector: BitWord, value: BitWord);
    fn write_byte(&mut self, address: u128, value: u8);
}

/// Sparse state. An absent entry is an error to read, and to write as well:
/// insert a placeholder for each location that a program may define.
/// Registers are keyed by identifier alone, so identifiers must be unique.
/// Only 8-bit memory entries are used.
impl ReadState for MachineState {
    fn read_register(&self, selector: BitWord) -> std::result::Result<BitWord, Fault> {
        self.registers
            .get(&selector.value)
            .copied()
            .ok_or(Fault::Unmapped)
    }

    fn register_width(&self, selector: BitWord) -> std::result::Result<u16, Fault> {
        self.read_register(selector).map(|value| value.width)
    }

    fn read_byte(&self, address: u128) -> std::result::Result<u8, Fault> {
        self.memory
            .get(&(address, 8))
            .map(|byte| byte.value as u8)
            .ok_or(Fault::Unmapped)
    }

    fn check_store(&self, address: u128) -> std::result::Result<(), Fault> {
        self.read_byte(address).map(|_| ())
    }
}

impl State for MachineState {
    fn write_register(&mut self, selector: BitWord, value: BitWord) {
        self.registers.insert(selector.value, value);
    }

    fn write_byte(&mut self, address: u128, value: u8) {
        self.memory
            .insert((address, 8), BitWord::new(value.into(), 8));
    }
}

/// Simultaneous writes of one instruction. Reuse it to avoid allocation.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WriteSet {
    registers: Vec<(BitWord, BitWord)>,
    memory: Vec<(u128, u8)>,
    pc: Option<u128>,
}

impl WriteSet {
    /// `(selector, value)` pairs in effect order, including any PC write.
    pub fn registers(&self) -> &[(BitWord, BitWord)] {
        &self.registers
    }

    /// `(address, byte)` pairs in effect order, low byte first.
    pub fn memory(&self) -> &[(u128, u8)] {
        &self.memory
    }

    /// Value written to the ISA's PC register, or `None` if the instruction
    /// left it alone. `None` does not say where execution continues.
    pub fn pc(&self) -> Option<u128> {
        self.pc
    }

    pub fn commit(&self, state: &mut impl State) {
        for &(selector, value) in &self.registers {
            state.write_register(selector, value);
        }
        for &(address, value) in &self.memory {
            state.write_byte(address, value);
        }
    }
}

/// Effects of one decoded instruction with its fields and derived values
/// substituted and its widths checked.
#[derive(Clone, Debug)]
pub struct PreparedInstruction {
    effects: Vec<Effect>,
    pc: BitWord,
}

impl PreparedInstruction {
    /// Resolves and validates the effects that this encoding can perform.
    ///
    /// Conditions fixed by the encoding are decided here. A `Select` arm or
    /// effect they rule out is not part of the decoded instruction and is not
    /// checked, so one definition can serve encodings of different widths.
    pub fn new(instruction: &DecodedInstruction, isa: &ISA) -> Result<Self> {
        let definition = isa
            .instructions
            .iter()
            .find(|candidate| candidate.name == instruction.name)
            .ok_or_else(|| EvalError::UnknownInstruction(instruction.name.clone()))?;
        let mut effects = Vec::with_capacity(definition.effects.len());
        for effect in &definition.effects {
            let (Effect::WriteRegister { guard, .. } | Effect::WriteMemory { guard, .. }) = effect;
            let guard = resolve(guard.clone(), instruction, 0)?;
            expect_width("guard", 1, check_width(&guard)?)?;
            if statically_false(&guard) {
                continue;
            }
            let part = |expr: &Expr| {
                let expr = resolve(expr.clone(), instruction, 0)?;
                let width = check_width(&expr)?;
                check_registers(&expr, isa)?;
                Ok((expr, width))
            };
            check_registers(&guard, isa)?;
            effects.push(match effect {
                Effect::WriteRegister {
                    register, value, ..
                } => {
                    let (register, _) = part(register)?;
                    let (value, width) = part(value)?;
                    check_selector(&register, width, isa)?;
                    Effect::WriteRegister {
                        guard,
                        register,
                        value,
                    }
                }
                Effect::WriteMemory {
                    address,
                    value,
                    width,
                    ..
                } => {
                    let (address, _) = part(address)?;
                    let (value, value_width) = part(value)?;
                    check_memory_width(*width)?;
                    expect_width("stored value", *width, value_width)?;
                    Effect::WriteMemory {
                        guard,
                        address,
                        value,
                        width: *width,
                    }
                }
            });
        }
        Ok(Self {
            effects,
            pc: BitWord::new(isa.pc.identifier.into(), isa.pc.identifier_width.into()),
        })
    }

    /// Computes every write from `state` without changing it.
    pub fn writes(&self, state: &impl ReadState) -> Result<WriteSet> {
        let mut writes = WriteSet::default();
        self.writes_into(state, &mut writes)?;
        Ok(writes)
    }

    /// Like [`Self::writes`], reusing the buffers in `writes`. Its contents are
    /// meaningless after an error.
    pub fn writes_into(&self, state: &impl ReadState, writes: &mut WriteSet) -> Result<()> {
        writes.registers.clear();
        writes.memory.clear();
        writes.pc = None;
        for effect in &self.effects {
            let (Effect::WriteRegister { guard, .. } | Effect::WriteMemory { guard, .. }) = effect;
            // A disabled effect has no reads, so a predicated load cannot fault.
            if eval(guard, state)?.value == 0 {
                continue;
            }
            match effect {
                Effect::WriteRegister {
                    register, value, ..
                } => {
                    let selector = eval(register, state)?;
                    let value = eval(value, state)?;
                    let width = state
                        .register_width(selector)
                        .map_err(|fault| EvalError::Register { selector, fault })?;
                    expect_width("register write", width, value.width)?;
                    if writes.registers.iter().any(|(other, _)| *other == selector) {
                        return Err(EvalError::ConflictingRegisterWrite { selector });
                    }
                    if selector == self.pc {
                        writes.pc = Some(value.value);
                    }
                    writes.registers.push((selector, value));
                }
                Effect::WriteMemory {
                    address,
                    value,
                    width,
                    ..
                } => {
                    let address = eval(address, state)?;
                    let value = eval(value, state)?;
                    check_access(state, address, width / 8)?;
                    for index in 0..width / 8 {
                        let address = byte_address(address, index);
                        state
                            .check_store(address)
                            .map_err(|fault| EvalError::Memory { address, fault })?;
                        if writes.memory.iter().any(|(other, _)| *other == address) {
                            return Err(EvalError::ConflictingMemoryWrite { address });
                        }
                        let byte = (value.value >> (index * 8)) as u8;
                        writes.memory.push((address, byte));
                    }
                }
            }
        }
        Ok(())
    }

    /// Applies all writes together, or none of them on error.
    ///
    /// The PC is an ordinary register here: reads see what the caller stored
    /// and nothing advances it. Returns the value written to it, if any. Use
    /// [`PcConvention::step`] for sequential execution.
    pub fn execute(&self, state: &mut impl State) -> Result<Option<u128>> {
        let writes = self.writes(state)?;
        writes.commit(state);
        Ok(writes.pc)
    }
}

/// Supplies the fallthrough rule that the effects do not define.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcConvention {
    /// Added to the instruction's address when an effect reads the PC.
    /// ARM state uses 8 because its definitions assume PC+8. RISC-V uses 0.
    pub read_offset: u32,
    pub instruction_bytes: u32,
}

impl PcConvention {
    pub const ARM: Self = Self {
        read_offset: 8,
        instruction_bytes: 4,
    };
    pub const RV32: Self = Self {
        read_offset: 0,
        instruction_bytes: 4,
    };

    /// Runs one instruction. Between steps the PC register holds the address of
    /// the next instruction, without `read_offset`. Returns the value the
    /// instruction wrote to the PC, or `None` when it fell through. The state
    /// is unchanged on error. Target alignment and mode bits are unchecked.
    pub fn step(
        &self,
        instruction: &PreparedInstruction,
        state: &mut impl State,
    ) -> Result<Option<u128>> {
        let selector = instruction.pc;
        let address = read_register_checked(state, selector)?;
        let offset =
            |bytes: u32| BitWord::new(address.value.wrapping_add(u128::from(bytes)), address.width);
        let writes = instruction.writes(&PcView {
            state,
            selector,
            value: offset(self.read_offset),
        })?;
        writes.commit(state);
        if writes.pc.is_none() {
            state.write_register(selector, offset(self.instruction_bytes));
        }
        Ok(writes.pc)
    }
}

/// Overrides PC reads without touching the underlying state.
struct PcView<'a, S> {
    state: &'a S,
    selector: BitWord,
    value: BitWord,
}

impl<S: ReadState> ReadState for PcView<'_, S> {
    fn read_register(&self, selector: BitWord) -> std::result::Result<BitWord, Fault> {
        if selector == self.selector {
            Ok(self.value)
        } else {
            self.state.read_register(selector)
        }
    }

    fn register_width(&self, selector: BitWord) -> std::result::Result<u16, Fault> {
        self.state.register_width(selector)
    }

    fn read_byte(&self, address: u128) -> std::result::Result<u8, Fault> {
        self.state.read_byte(address)
    }

    fn check_store(&self, address: u128) -> std::result::Result<(), Fault> {
        self.state.check_store(address)
    }

    fn check_access(&self, address: u128, bytes: u16) -> std::result::Result<(), Fault> {
        self.state.check_access(address, bytes)
    }
}

/// Evaluates one expression that has no instruction fields or derived values.
///
/// Widths are checked over the whole tree. Reads happen only in the `Select`
/// arm that is taken.
pub fn evaluate(expr: &Expr, state: &impl ReadState) -> Result<BitWord> {
    check_width(expr)?;
    eval(expr, state)
}

fn expect_width(context: &'static str, expected: u16, actual: u16) -> Result<()> {
    if expected == actual {
        Ok(())
    } else {
        Err(EvalError::WidthMismatch {
            context,
            expected,
            actual,
        })
    }
}

fn valid_width(context: &'static str, width: u32) -> Result<u16> {
    if (1..=128).contains(&width) {
        Ok(width as u16)
    } else {
        Err(EvalError::InvalidWidth { context, width })
    }
}

fn check_memory_width(width: u16) -> Result<()> {
    valid_width("memory access", width.into())?;
    if width.is_multiple_of(8) {
        Ok(())
    } else {
        Err(EvalError::InvalidWidth {
            context: "memory access",
            width: width.into(),
        })
    }
}

/// Validates a resolved tree and returns its width. `eval` relies on this.
fn check_width(expr: &Expr) -> Result<u16> {
    let pair = |context, lhs: &Expr, rhs: &Expr| {
        let width = check_width(lhs)?;
        expect_width(context, width, check_width(rhs)?)?;
        Ok(width)
    };
    match expr {
        Expr::Const { width, .. } => valid_width("constant", (*width).into()),
        Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
            register,
            identifier_width,
        })) => {
            let width = valid_width("register identifier", (*identifier_width).into())?;
            // Truncating the identifier would silently name another register.
            if u128::from(register.0) & !bit_mask(width) != 0 {
                return Err(EvalError::InvalidWidth {
                    context: "register identifier",
                    width: width.into(),
                });
            }
            Ok(width)
        }
        Expr::Operand(OperandRef::RegisterField(RegisterRef::FromField(name)))
        | Expr::Operand(OperandRef::ImmediateField(name)) => {
            Err(EvalError::Unresolved(format!("field {name}")))
        }
        Expr::DerivedValue(name) => Err(EvalError::Unresolved(format!("derived value {}", name.0))),
        Expr::ReadRegister { register, width } => {
            check_width(register)?;
            valid_width("register read", (*width).into())
        }
        Expr::ReadMemory { address, width } => {
            check_width(address)?;
            check_memory_width(*width)?;
            Ok(*width)
        }
        Expr::Add(lhs, rhs)
        | Expr::Sub(lhs, rhs)
        | Expr::Mul(lhs, rhs)
        | Expr::UnsignedDivide(lhs, rhs)
        | Expr::UnsignedRemainder(lhs, rhs)
        | Expr::And(lhs, rhs)
        | Expr::Or(lhs, rhs)
        | Expr::Xor(lhs, rhs) => pair("binary operand", lhs, rhs),
        Expr::ShiftLeft(value, amount)
        | Expr::LogicalShiftRight(value, amount)
        | Expr::ArithmeticShiftRight(value, amount)
        | Expr::RotateRight(value, amount) => pair("shift amount", value, amount),
        Expr::Equal(lhs, rhs)
        | Expr::UnsignedLessThan(lhs, rhs)
        | Expr::SignedLessThan(lhs, rhs) => pair("comparison operand", lhs, rhs).map(|_| 1),
        Expr::Not(value) | Expr::CountOnes(value) => check_width(value),
        Expr::Extract { value, high, low } => {
            let width = check_width(value)?;
            if high < low || *high >= width {
                return Err(EvalError::InvalidExtract {
                    high: *high,
                    low: *low,
                    width,
                });
            }
            Ok(high - low + 1)
        }
        Expr::Concat(values) => {
            let mut width = 0;
            for value in values {
                width += u32::from(check_width(value)?);
            }
            valid_width("concatenation", width)
        }
        Expr::ZeroExtend { value, to_width } | Expr::SignExtend { value, to_width } => {
            let actual = check_width(value)?;
            let expected = valid_width("extension", (*to_width).into())?;
            if actual > expected {
                expect_width("extension", expected, actual)?;
            }
            Ok(expected)
        }
        Expr::AddCarryOut {
            lhs,
            rhs,
            carry_in: flag,
            width,
        }
        | Expr::AddOverflow {
            lhs,
            rhs,
            carry_in: flag,
            width,
        }
        | Expr::SubCarryOut {
            lhs,
            rhs,
            borrow_in: flag,
            width,
        }
        | Expr::SubOverflow {
            lhs,
            rhs,
            borrow_in: flag,
            width,
        } => {
            expect_width("flag operand", *width, pair("flag operand", lhs, rhs)?)?;
            expect_width("carry or borrow input", 1, check_width(flag)?)?;
            Ok(1)
        }
        Expr::Select {
            condition,
            when_true,
            when_false,
        } => {
            expect_width("select condition", 1, check_width(condition)?)?;
            pair("select arm", when_true, when_false)
        }
    }
}

/// Substitutes instruction fields and derived values, then folds subtrees that
/// read no state.
///
/// Unlike `Expr::collapse`, it reports malformed input and never simplifies a
/// state read away (`read & 0`), since that read might be an error.
fn resolve(expr: Expr, instruction: &DecodedInstruction, depth: usize) -> Result<Expr> {
    let expr = match expr {
        Expr::Const { .. } => return Ok(expr),
        Expr::Operand(
            OperandRef::ImmediateField(name)
            | OperandRef::RegisterField(RegisterRef::FromField(name)),
        ) => {
            let pattern = instruction
                .field_value(&name)
                .filter(|pattern| pattern.bits.iter().all(|bit| bit.is_concrete()))
                .ok_or_else(|| EvalError::Unresolved(format!("field {name}")))?;
            let width = u32::try_from(pattern.len()).unwrap_or(u32::MAX);
            let width = valid_width("instruction field", width)?;
            return Ok(constant(pattern.to_int(), width));
        }
        Expr::DerivedValue(name) => {
            let values = &instruction.form.derived_values;
            // A longer chain than there are definitions must repeat one.
            if depth >= values.len() && values.iter().any(|value| value.name == name) {
                return Err(EvalError::RecursiveDerivedValue(name.0));
            }
            let definition = values
                .iter()
                .find(|value| value.name == name)
                .ok_or_else(|| EvalError::Unresolved(format!("derived value {}", name.0)))?;
            return resolve(definition.value.clone(), instruction, depth + 1);
        }
        Expr::Select {
            condition,
            when_true,
            when_false,
        } => {
            let condition = resolve(*condition, instruction, depth)?;
            if let Expr::Const { value, width } = condition {
                expect_width("select condition", 1, width)?;
                let taken = if value & 1 == 1 {
                    when_true
                } else {
                    when_false
                };
                return resolve(*taken, instruction, depth);
            }
            Expr::Select {
                condition: Box::new(condition),
                when_true: Box::new(resolve(*when_true, instruction, depth)?),
                when_false: Box::new(resolve(*when_false, instruction, depth)?),
            }
        }
        expr => {
            // `map_children` is infallible, so carry the first error out of it.
            let mut error = None;
            let expr = expr.map_children(|child| {
                resolve(child, instruction, depth).unwrap_or_else(|reason| {
                    error.get_or_insert(reason);
                    constant(0, 1)
                })
            });
            match error {
                Some(error) => return Err(error),
                None => expr,
            }
        }
    };
    let mut foldable = !matches!(expr, Expr::ReadRegister { .. } | Expr::ReadMemory { .. });
    expr.visit_children(|child| foldable &= matches!(child, Expr::Const { .. }));
    if !foldable {
        return Ok(expr);
    }
    check_width(&expr)?;
    let BitWord { value, width } = eval(&expr, &NoState)?;
    Ok(constant(value, width))
}

/// Recognizes a guard that the encoding alone rules out. ARM guards have the
/// form `condition & load_bit`, so the other conjunct can depend on state.
fn statically_false(guard: &Expr) -> bool {
    match guard {
        Expr::Const { value, .. } => value & 1 == 0,
        Expr::And(lhs, rhs) => statically_false(lhs) || statically_false(rhs),
        _ => false,
    }
}

fn check_registers(expr: &Expr, isa: &ISA) -> Result<()> {
    if let Expr::ReadRegister { register, width } = expr {
        check_selector(register, *width, isa)?;
    }
    let mut result = Ok(());
    expr.visit_children(|child| {
        if result.is_ok() {
            result = check_registers(child, isa);
        }
    });
    result
}

/// Requires a register named by the encoding to exist with these exact widths.
/// The Z3 model would otherwise treat it as a separate register. A selector
/// computed from state is left to the state adapter.
fn check_selector(selector: &Expr, width: u16, isa: &ISA) -> Result<()> {
    let &Expr::Const {
        value,
        width: selector_width,
    } = selector
    else {
        return Ok(());
    };
    let selector = BitWord::new(value, selector_width);
    isa.registers
        .iter()
        .chain([&isa.sp.register, &isa.pc])
        .any(|register| {
            u128::from(register.identifier) == selector.value
                && u16::from(register.identifier_width) == selector.width
                && u16::from(register.width) == width
        })
        .then_some(())
        .ok_or(EvalError::UnknownRegister { selector, width })
}

/// Placeholder for folding expressions without state reads.
struct NoState;

impl ReadState for NoState {
    fn read_register(&self, _: BitWord) -> std::result::Result<BitWord, Fault> {
        Err(Fault::Unmapped)
    }
    fn register_width(&self, _: BitWord) -> std::result::Result<u16, Fault> {
        Err(Fault::Unmapped)
    }
    fn read_byte(&self, _: u128) -> std::result::Result<u8, Fault> {
        Err(Fault::Unmapped)
    }
    fn check_store(&self, _: u128) -> std::result::Result<(), Fault> {
        Err(Fault::Unmapped)
    }
}

fn byte_address(address: BitWord, index: u16) -> u128 {
    address.value.wrapping_add(index.into()) & bit_mask(address.width)
}

fn check_access(state: &impl ReadState, address: BitWord, bytes: u16) -> Result<()> {
    let address = address.value;
    state
        .check_access(address, bytes)
        .map_err(|fault| EvalError::Memory { address, fault })
}

fn read_register_checked(state: &impl ReadState, selector: BitWord) -> Result<BitWord> {
    state
        .read_register(selector)
        .map_err(|fault| EvalError::Register { selector, fault })
}

/// Evaluates a tree that passed `check_width`. Only state values still need a
/// width check.
fn eval(expr: &Expr, state: &impl ReadState) -> Result<BitWord> {
    let pair = |lhs: &Expr, rhs: &Expr, op: fn(u128, u128, u16) -> u128| {
        let lhs = eval(lhs, state)?;
        let rhs = eval(rhs, state)?;
        Ok(BitWord::new(op(lhs.value, rhs.value, lhs.width), lhs.width))
    };
    let compare = |lhs: &Expr, rhs: &Expr, op: fn(u128, u128, u16) -> bool| {
        let lhs = eval(lhs, state)?;
        let rhs = eval(rhs, state)?;
        Ok(BitWord::bool(op(lhs.value, rhs.value, lhs.width)))
    };
    let flag =
        |lhs: &Expr, rhs: &Expr, flag: &Expr, width: u16, op: fn(u128, u128, u128, u16) -> bool| {
            let lhs = eval(lhs, state)?.value;
            let rhs = eval(rhs, state)?.value;
            let flag = eval(flag, state)?.value;
            Ok(BitWord::bool(op(lhs, rhs, flag, width)))
        };
    match expr {
        Expr::Const { value, width } => Ok(BitWord::new(*value, *width)),
        Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
            register,
            identifier_width,
        })) => Ok(BitWord::new(register.0.into(), *identifier_width)),
        Expr::Operand(_) | Expr::DerivedValue(_) => {
            unreachable!("check_width rejects unresolved {expr:?}")
        }
        Expr::ReadRegister { register, width } => {
            let value = read_register_checked(state, eval(register, state)?)?;
            expect_width("register read", *width, value.width)?;
            Ok(value)
        }
        Expr::ReadMemory { address, width } => {
            let address = eval(address, state)?;
            check_access(state, address, width / 8)?;
            let mut value = 0;
            for index in 0..width / 8 {
                let address = byte_address(address, index);
                let byte = state
                    .read_byte(address)
                    .map_err(|fault| EvalError::Memory { address, fault })?;
                value |= u128::from(byte) << (index * 8);
            }
            Ok(BitWord::new(value, *width))
        }
        Expr::Add(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs.wrapping_add(rhs)),
        Expr::Sub(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs.wrapping_sub(rhs)),
        Expr::Mul(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs.wrapping_mul(rhs)),
        Expr::UnsignedDivide(lhs, rhs) => pair(lhs, rhs, Expr::unsigned_divide_const),
        Expr::UnsignedRemainder(lhs, rhs) => pair(lhs, rhs, Expr::unsigned_remainder_const),
        Expr::And(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs & rhs),
        Expr::Or(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs | rhs),
        Expr::Xor(lhs, rhs) => pair(lhs, rhs, |lhs, rhs, _| lhs ^ rhs),
        Expr::ShiftLeft(value, amount) => pair(value, amount, Expr::shift_left_const),
        Expr::LogicalShiftRight(value, amount) => {
            pair(value, amount, Expr::logical_shift_right_const)
        }
        Expr::ArithmeticShiftRight(value, amount) => {
            pair(value, amount, Expr::arithmetic_shift_right_const)
        }
        Expr::RotateRight(value, amount) => pair(value, amount, Expr::rotate_right_const),
        Expr::Equal(lhs, rhs) => compare(lhs, rhs, |lhs, rhs, _| lhs == rhs),
        Expr::UnsignedLessThan(lhs, rhs) => compare(lhs, rhs, |lhs, rhs, _| lhs < rhs),
        Expr::SignedLessThan(lhs, rhs) => compare(lhs, rhs, |lhs, rhs, width| {
            Expr::signed_value(lhs, width) < Expr::signed_value(rhs, width)
        }),
        Expr::Not(value) => {
            let value = eval(value, state)?;
            Ok(BitWord::new(!value.value, value.width))
        }
        Expr::CountOnes(value) => {
            let value = eval(value, state)?;
            Ok(BitWord::new(value.value.count_ones().into(), value.width))
        }
        Expr::Extract { value, high, low } => {
            let value = eval(value, state)?.value;
            Ok(BitWord::new(value >> low, high - low + 1))
        }
        Expr::Concat(values) => {
            let mut bits = 0;
            let mut width = 0;
            for value in values {
                let value = eval(value, state)?;
                // A 128-bit chunk must be the only one; avoid shifting by 128.
                bits = if value.width == 128 {
                    value.value
                } else {
                    bits << value.width | value.value
                };
                width += value.width;
            }
            Ok(BitWord::new(bits, width))
        }
        Expr::ZeroExtend { value, to_width } => {
            Ok(BitWord::new(eval(value, state)?.value, *to_width))
        }
        Expr::SignExtend { value, to_width } => {
            let value = eval(value, state)?;
            Ok(BitWord::new(
                Expr::sign_extend_const(value.value, value.width, *to_width),
                *to_width,
            ))
        }
        Expr::AddCarryOut {
            lhs,
            rhs,
            carry_in,
            width,
        } => flag(lhs, rhs, carry_in, *width, Expr::add_carry_out_const),
        Expr::AddOverflow {
            lhs,
            rhs,
            carry_in,
            width,
        } => flag(lhs, rhs, carry_in, *width, Expr::add_overflow_const),
        Expr::SubCarryOut {
            lhs,
            rhs,
            borrow_in,
            width,
        } => flag(lhs, rhs, borrow_in, *width, Expr::sub_carry_out_const),
        Expr::SubOverflow {
            lhs,
            rhs,
            borrow_in,
            width,
        } => flag(lhs, rhs, borrow_in, *width, Expr::sub_overflow_const),
        Expr::Select {
            condition,
            when_true,
            when_false,
        } => {
            if eval(condition, state)?.value == 1 {
                eval(when_true, state)
            } else {
                eval(when_false, state)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        bit::BitPattern,
        instruction_semantics::*,
        isa_specification::{
            ArchitecturalRegister, DerivedValue, Instruction, InstructionField, InstructionForm,
            StackDirection, StackPointer,
        },
    };

    fn gpr(identifier: u8) -> ArchitecturalRegister {
        ArchitecturalRegister {
            identifier,
            identifier_width: 4,
            width: 32,
        }
    }

    fn reg(identifier: u8) -> Expr {
        fixed_register(Register(identifier), 4)
    }

    fn read(identifier: u8) -> Expr {
        read_register(reg(identifier), 32)
    }

    /// R15 is the PC. Registers 0 to 3 hold 10 times their index.
    fn state() -> MachineState {
        let mut state = MachineState::default();
        for id in 0..4 {
            state.registers.insert(id, BitWord::new(id * 10, 32));
        }
        state.registers.insert(15, BitWord::new(0x100, 32));
        for address in 0x20..0x28 {
            state.memory.insert((address, 8), BitWord::new(address, 8));
        }
        state
    }

    fn prepare_form(
        form: InstructionForm,
        bits: &str,
        effects: Vec<Effect>,
    ) -> Result<PreparedInstruction> {
        let mut instruction = Instruction::new("I", bits.len()).form(form);
        instruction.effects = effects;
        let decoded = instruction
            .find_match(&BitPattern::parse(bits).bits)
            .expect("fixture decodes");
        let isa = ISA {
            registers: (0..4).map(gpr).collect(),
            instructions: vec![instruction],
            sp: StackPointer {
                register: gpr(13),
                stack_size: 16,
                direction: StackDirection::Downwards,
            },
            pc: gpr(15),
        };
        PreparedInstruction::new(&decoded, &isa)
    }

    fn prepare(effects: Vec<Effect>) -> Result<PreparedInstruction> {
        prepare_form(InstructionForm::new("plain"), "", effects)
    }

    #[test]
    fn effects_read_the_pre_state_and_commit_together() {
        let swap = prepare(vec![
            Effect::write_register(reg(1), read(2)),
            Effect::write_register(reg(2), read_memory(constant(0x20, 32), 32)),
            Effect::write_memory(constant(0x22, 32), extract(read(1), 15, 0), 16),
        ])
        .unwrap();
        let mut state = state();
        assert_eq!(swap.execute(&mut state), Ok(None));
        assert_eq!(state.registers[&1].value, 20);
        assert_eq!(state.registers[&2].value, 0x2322_2120);
        assert_eq!(state.memory[&(0x22, 8)].value, 10);
        assert_eq!(state.memory[&(0x23, 8)].value, 0);
    }

    #[test]
    fn errors_leave_the_state_unchanged() {
        let unmapped = |address| EvalError::Memory {
            address,
            fault: Fault::Unmapped,
        };
        let cases = [
            // The last byte of the access is missing.
            (
                Effect::write_register(reg(2), read_memory(constant(0x25, 32), 32)),
                unmapped(0x28),
            ),
            (
                Effect::write_memory(constant(0x27, 32), constant(0, 16), 16),
                unmapped(0x28),
            ),
            (
                Effect::write_register(reg(1), constant(5, 32)),
                EvalError::ConflictingRegisterWrite {
                    selector: BitWord::new(1, 4),
                },
            ),
            // R13 exists in the ISA but has no value in this state.
            (
                Effect::write_register(reg(2), read(13)),
                EvalError::Register {
                    selector: BitWord::new(13, 4),
                    fault: Fault::Unmapped,
                },
            ),
        ];
        for (effect, error) in cases {
            let first = Effect::write_register(reg(1), constant(5, 32));
            let instruction = prepare(vec![first, effect]).unwrap();
            let mut after = state();
            assert_eq!(instruction.execute(&mut after), Err(error.clone()));
            assert_eq!(PcConvention::ARM.step(&instruction, &mut after), Err(error));
            assert_eq!(after, state());
        }
    }

    #[test]
    fn partial_memory_overlap_conflicts() {
        let instruction = prepare(vec![
            Effect::write_memory(constant(0x20, 32), constant(0, 32), 32),
            Effect::write_memory(constant(0x23, 32), constant(0, 8), 8),
        ])
        .unwrap();
        assert_eq!(
            instruction.writes(&state()),
            Err(EvalError::ConflictingMemoryWrite { address: 0x23 })
        );
    }

    #[test]
    fn disabled_effects_and_untaken_arms_do_not_read_state() {
        let bad_load = || read_memory(constant(0x9000, 32), 32);
        let taken = equal(read(1), constant(10, 32));
        let instruction = prepare(vec![
            Effect::write_register_if(not_expr(taken.clone()), reg(1), bad_load()),
            Effect::write_register(reg(1), select(taken, constant(7, 32), bad_load())),
        ])
        .unwrap();
        let mut state = state();
        instruction.execute(&mut state).unwrap();
        assert_eq!(state.registers[&1].value, 7);
        // Neither branch is taken on the second run, so both loads are live.
        assert!(matches!(
            instruction.execute(&mut state),
            Err(EvalError::Memory {
                address: 0x9000,
                ..
            })
        ));
    }

    #[test]
    fn a_masked_read_must_still_succeed() {
        let masked = and_expr(read_memory(constant(0x9000, 32), 32), constant(0, 32));
        let instruction = prepare(vec![Effect::write_register(reg(1), masked)]).unwrap();
        assert!(instruction.execute(&mut state()).is_err());
    }

    #[test]
    fn malformed_semantics_are_rejected_before_execution() {
        let width = |context, expected, actual| EvalError::WidthMismatch {
            context,
            expected,
            actual,
        };
        let value = |expr| Effect::write_register(reg(1), expr);
        let cases = [
            (
                value(add(read(1), constant(1, 8))),
                width("binary operand", 32, 8),
            ),
            (
                value(shift_left(read(1), constant(1, 5))),
                width("shift amount", 32, 5),
            ),
            (
                value(select(read(1), read(1), read(2))),
                width("select condition", 1, 32),
            ),
            // The mismatched arm is untaken for every state, but not statically.
            (
                value(select(equal(read(1), read(2)), read(1), constant(0, 16))),
                width("select arm", 32, 16),
            ),
            (
                value(zero_extend(read_memory(read(1), 64), 32)),
                width("extension", 32, 64),
            ),
            (
                Effect::write_memory(read(1), read(2), 8),
                width("stored value", 8, 32),
            ),
            (
                Effect::write_register_if(read(1), reg(1), read(2)),
                width("guard", 1, 32),
            ),
            (
                value(extract(read(1), 32, 1)),
                EvalError::InvalidExtract {
                    high: 32,
                    low: 1,
                    width: 32,
                },
            ),
            (
                value(read_memory(read(1), 12)),
                EvalError::InvalidWidth {
                    context: "memory access",
                    width: 12,
                },
            ),
            (
                value(concat([])),
                EvalError::InvalidWidth {
                    context: "concatenation",
                    width: 0,
                },
            ),
            (
                value(read_register(fixed_register(Register(1), 5), 32)),
                EvalError::UnknownRegister {
                    selector: BitWord::new(1, 5),
                    width: 32,
                },
            ),
            (
                value(constant(0, 16)),
                EvalError::UnknownRegister {
                    selector: BitWord::new(1, 4),
                    width: 16,
                },
            ),
            (
                value(read_register(reg(16), 32)),
                EvalError::InvalidWidth {
                    context: "register identifier",
                    width: 4,
                },
            ),
            (
                value(immediate_field("imm")),
                EvalError::Unresolved("field imm".into()),
            ),
            (
                value(add(derived_value("x"), read(1))),
                EvalError::Unresolved("derived value x".into()),
            ),
        ];
        for (effect, error) in cases {
            assert_eq!(prepare(vec![effect]).unwrap_err(), error);
        }
        let recursive = InstructionForm::new("loop").derived_value(DerivedValue {
            name: ValueName("x".into()),
            value: add(derived_value("x"), constant(1, 32)),
        });
        assert_eq!(
            prepare_form(recursive, "", vec![value(derived_value("x"))]).unwrap_err(),
            EvalError::RecursiveDerivedValue("x".into())
        );
        assert_eq!(
            evaluate(&immediate_field("imm"), &state()),
            Err(EvalError::Unresolved("field imm".into()))
        );
    }

    /// One definition covers byte and word stores, as in the ARM port. The bit
    /// in the encoding chooses the width and removes the other effect.
    #[test]
    fn encoding_selects_among_widths() {
        let is_byte = || field_is("byte", 1, 1);
        let always = || equal(read(0), constant(0, 32));
        let value = || {
            select(
                is_byte(),
                extract(derived_value("data"), 7, 0),
                derived_value("data"),
            )
        };
        let effects = vec![
            Effect::write_memory_if(
                and_expr(always(), is_byte()),
                constant(0x20, 32),
                value(),
                8,
            ),
            Effect::write_memory_if(
                and_expr(always(), not_expr(is_byte())),
                constant(0x20, 32),
                value(),
                32,
            ),
        ];
        let form = InstructionForm::new("store")
            .field(InstructionField::variable("byte", 1))
            .field(InstructionField::variable("rd", 4))
            .derived_value(DerivedValue {
                name: ValueName("data".into()),
                value: add(read_register_field("rd", 32), constant(1, 32)),
            });
        for (bits, bytes) in [("10010", 1), ("00010", 4)] {
            let store = prepare_form(form.clone(), bits, effects.clone()).unwrap();
            let writes = store.writes(&state()).unwrap();
            assert_eq!(writes.memory().len(), bytes);
            assert_eq!(writes.memory()[0], (0x20, 21));
        }
    }

    #[test]
    fn pc_is_explicit() {
        let branch = prepare(vec![
            Effect::write_register_if(
                equal(read(1), constant(10, 32)),
                reg(15),
                add(read(15), constant(0x40, 32)),
            ),
            Effect::write_register(reg(1), read(15)),
        ])
        .unwrap();

        let mut raw = state();
        assert_eq!(branch.execute(&mut raw), Ok(Some(0x140)));
        assert_eq!(branch.execute(&mut raw), Ok(None));
        assert_eq!(raw.registers[&15].value, 0x140, "execute never advances");

        let mut arm = state();
        assert_eq!(PcConvention::ARM.step(&branch, &mut arm), Ok(Some(0x148)));
        assert_eq!(arm.registers[&1].value, 0x108);
        assert_eq!(PcConvention::ARM.step(&branch, &mut arm), Ok(None));
        assert_eq!(arm.registers[&1].value, 0x150);
        assert_eq!(arm.registers[&15].value, 0x14c);

        let mut rv = state();
        assert_eq!(PcConvention::RV32.step(&branch, &mut rv), Ok(Some(0x140)));
        assert_eq!(rv.registers[&1].value, 0x100);
    }

    #[test]
    fn fallthrough_wraps_at_the_pc_width() {
        let mut state = state();
        state.registers.insert(15, BitWord::new(0xffff_fffc, 32));
        let nop = prepare(vec![]).unwrap();
        assert_eq!(PcConvention::RV32.step(&nop, &mut state), Ok(None));
        assert_eq!(state.registers[&15].value, 0);
    }

    /// An adapter can reject misalignment and distinguish read-only memory.
    #[test]
    fn state_adapters_control_memory_faults() {
        struct Rom;
        impl ReadState for Rom {
            fn read_register(&self, _: BitWord) -> std::result::Result<BitWord, Fault> {
                Err(Fault::Uninitialized)
            }
            fn register_width(&self, _: BitWord) -> std::result::Result<u16, Fault> {
                Ok(32)
            }
            fn read_byte(&self, address: u128) -> std::result::Result<u8, Fault> {
                Ok(address as u8)
            }
            fn check_store(&self, _: u128) -> std::result::Result<(), Fault> {
                Err(Fault::ReadOnly)
            }
            fn check_access(&self, address: u128, bytes: u16) -> std::result::Result<(), Fault> {
                if address.is_multiple_of(bytes.into()) {
                    Ok(())
                } else {
                    Err(Fault::Misaligned)
                }
            }
        }
        let load = |address, width| evaluate(&read_memory(constant(address, 32), width), &Rom);
        assert_eq!(load(2, 16).unwrap().value, 0x0302);
        let fault = |address, fault| EvalError::Memory { address, fault };
        assert_eq!(load(2, 32), Err(fault(2, Fault::Misaligned)));
        let store = prepare(vec![Effect::write_memory(
            constant(4, 32),
            constant(0, 32),
            32,
        )]);
        assert_eq!(store.unwrap().writes(&Rom), Err(fault(4, Fault::ReadOnly)));
        // Writing needs a register to exist, not to be initialized.
        let define = prepare(vec![Effect::write_register(reg(1), constant(3, 32))]).unwrap();
        let mut reused = WriteSet::default();
        define.writes_into(&Rom, &mut reused).unwrap();
        define.writes_into(&Rom, &mut reused).unwrap();
        assert_eq!(
            reused.registers(),
            [(BitWord::new(1, 4), BitWord::new(3, 32))]
        );
        assert!(evaluate(&read(1), &Rom).is_err());
    }
}
