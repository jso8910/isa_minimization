//! Solver-backed validation of rewrite bodies against TAILOR's instruction effects.
#[cfg(test)]
use std::collections::HashSet;
use std::{collections::HashMap, time::Duration};
use z3::{
    Config as Z3Config, Model as Z3Model, SatResult, Solver, Sort,
    ast::{Array as Z3Array, BV, Bool},
    with_z3_config,
};

use crate::{
    decoded_program::Program,
    instruction_semantics::{Effect, Expr, OperandRef, RegisterRef},
    isa_specification::{ArchitecturalRegister, DecodedInstruction, ISA, StackDirection},
};

/// Z3-backed equivalence checker for decoded instruction sequences.
///
/// The checker symbolically
/// executes each instruction in order, keeping register files and memory as Z3
/// arrays, then asks whether any original/left write destination can differ in
/// the final state.
pub struct Z3EquivalenceManager<'a> {
    left: Program,
    right: Program,
    isa: &'a ISA,
    live_out_registers: Vec<ArchitecturalRegister>,
    timeout: Option<Duration>,
}

impl<'a> Z3EquivalenceManager<'a> {
    #[cfg(test)]
    fn from_instructions(left: &Program, right: &Program, isa: &'a ISA) -> Self {
        Self::from_instructions_with_live_out_registers(
            left,
            right,
            isa,
            Self::left_register_destinations(left, isa),
        )
    }

    pub fn from_instructions_with_live_out_registers(
        left: &Program,
        right: &Program,
        isa: &'a ISA,
        live_out_registers: Vec<ArchitecturalRegister>,
    ) -> Self {
        Self {
            left: left.clone(),
            right: right.clone(),
            isa,
            live_out_registers,
            timeout: Some(Duration::from_millis(5_000)),
        }
    }

    #[cfg(test)]
    fn replace_right_instruction(&mut self, program: &Program) {
        self.right = program.clone();
    }

    #[cfg(test)]
    fn compare_instructions(&mut self) -> Equivalence {
        self.try_compare(Duration::from_secs(5))
            .expect("Z3 returned unknown")
    }

    /// Bounded search must treat timeouts as inconclusive, never as equivalence.
    pub fn try_compare(&mut self, limit: Duration) -> Option<Equivalence> {
        let mut cfg = Z3Config::new();
        if let Some(timeout) = self.timeout {
            cfg.set_timeout_msec(
                timeout
                    .min(limit)
                    .as_millis()
                    .max(1)
                    .try_into()
                    .unwrap_or(u64::MAX),
            );
        }

        with_z3_config(&cfg, || {
            let initial = Z3State::new();
            let (left_final, mut observations) =
                self.execute_program_observing(&initial, &self.left, Z3ObservationSide::Left);
            let (right_final, right_observations) =
                self.execute_program_observing(&initial, &self.right, Z3ObservationSide::Right);
            observations.extend(right_observations);
            observations.extend(self.live_out_register_observations());
            let solver = Solver::new();

            let differences =
                self.destination_differences(&observations, &left_final, &right_final);
            if differences.is_empty() {
                return Some(Equivalence::Equal);
            }

            let difference_refs = differences.iter().collect::<Vec<_>>();
            solver.assert(&Bool::or(&difference_refs));

            match solver.check() {
                SatResult::Unsat => Some(Equivalence::Equal),
                SatResult::Sat => {
                    let model = solver
                        .get_model()
                        .expect("SAT result should provide a Z3 model");
                    Some(Equivalence::Unequal(
                        self.model_to_machine_state(&model, &initial),
                    ))
                }
                SatResult::Unknown => None,
            }
        })
    }

    fn destination_differences(
        &self,
        observations: &[Z3Observation],
        left_final: &Z3State,
        right_final: &Z3State,
    ) -> Vec<Bool> {
        observations
            .iter()
            .map(|observation| match observation {
                Z3Observation::Register { selector, width } => {
                    let left_value = left_final.read_register(selector, *width);
                    let right_value = right_final.read_register(selector, *width);
                    left_value.ne(&right_value)
                }
                Z3Observation::Memory { address, width } => {
                    let left_value = left_final.read_memory(address, *width);
                    let right_value = right_final.read_memory(address, *width);
                    left_value.ne(&right_value)
                }
            })
            .collect()
    }

    fn execute_program_observing(
        &self,
        initial: &Z3State,
        program: &Program,
        side: Z3ObservationSide,
    ) -> (Z3State, Vec<Z3Observation>) {
        let mut state = initial.clone();
        let mut observations = Vec::new();

        for instruction in program.iter_instructions() {
            let before = state.clone();
            let mut after = state.clone();

            for effect in instruction_effects(instruction, self.isa).iter().cloned() {
                let effect = collapse_effect(effect, instruction);
                if self.effect_destination_is_observable(&effect, side) {
                    observations.push(Z3State::observe_effect_destination(&effect, &before));
                }
                after.apply_collapsed_effect(&effect, &before);
            }

            state = after;
        }

        (state, observations)
    }

    fn effect_destination_is_observable(&self, effect: &Effect, side: Z3ObservationSide) -> bool {
        match effect {
            Effect::WriteRegister { .. } => false,
            Effect::WriteMemory { address, .. } => {
                side == Z3ObservationSide::Left
                    || !is_allowed_stack_scratch_address(address, self.isa)
            }
        }
    }

    fn live_out_register_observations(&self) -> Vec<Z3Observation> {
        self.live_out_registers
            .iter()
            .map(|register| Z3Observation::Register {
                selector: bv_const(
                    register.identifier as u128,
                    register.identifier_width.into(),
                ),
                width: register.width.into(),
            })
            .collect()
    }

    #[cfg(test)]
    fn left_register_destinations(left: &Program, isa: &ISA) -> Vec<ArchitecturalRegister> {
        let mut live_out_registers = Vec::new();
        let mut seen = HashSet::new();
        for instruction in left.iter_instructions() {
            for effect in instruction_effects(instruction, isa).iter().cloned() {
                let Effect::WriteRegister {
                    register, value, ..
                } = collapse_effect(effect, instruction)
                else {
                    continue;
                };
                let Some(identifier) = register_destination(&register) else {
                    continue;
                };
                if !seen.insert(identifier) {
                    continue;
                }
                live_out_registers.push(ArchitecturalRegister {
                    identifier: identifier
                        .try_into()
                        .expect("architectural register identifiers should fit in u8"),
                    identifier_width: register
                        .expr_width()
                        .expect("register selector should have width")
                        .try_into()
                        .expect("register identifier width should fit in u8"),
                    width: value
                        .expr_width()
                        .expect("register write value should have width")
                        .try_into()
                        .expect("register value width should fit in u8"),
                });
            }
        }
        live_out_registers
    }

    fn model_to_machine_state(&self, model: &Z3Model, initial: &Z3State) -> MachineState {
        let mut state = MachineState::default();

        for register in &self.isa.registers {
            let selector = bv_const(
                register.identifier as u128,
                register.identifier_width.into(),
            );
            let value = initial.read_register(&selector, register.width.into());
            if let Some(value) = eval_model_bv(model, &value) {
                state.registers.insert(register.identifier as u128, value);
            }
        }

        self.add_program_state_points(&mut state, model, initial, &self.left);
        self.add_program_state_points(&mut state, model, initial, &self.right);

        state
    }

    fn add_program_state_points(
        &self,
        state: &mut MachineState,
        model: &Z3Model,
        initial: &Z3State,
        program: &Program,
    ) {
        let mut symbolic_state = initial.clone();
        for instruction in program.iter_instructions() {
            let before = symbolic_state.clone();
            let mut after = symbolic_state.clone();
            for effect in instruction_effects(instruction, self.isa).iter().cloned() {
                let effect = collapse_effect(effect, instruction);
                self.add_effect_state_points(state, model, initial, &before, &effect);
                after.apply_collapsed_effect(&effect, &before);
            }
            symbolic_state = after;
        }
    }

    fn add_effect_state_points(
        &self,
        state: &mut MachineState,
        model: &Z3Model,
        initial: &Z3State,
        context: &Z3State,
        effect: &Effect,
    ) {
        match effect {
            Effect::WriteRegister {
                guard,
                register,
                value,
            } => {
                self.add_expr_state_points(state, model, initial, context, guard);
                self.add_expr_state_points(state, model, initial, context, register);
                self.add_expr_state_points(state, model, initial, context, value);
                self.add_register_point(
                    state,
                    model,
                    initial,
                    context,
                    register,
                    value.expr_width(),
                );
            }
            Effect::WriteMemory {
                guard,
                address,
                value,
                width,
            } => {
                self.add_expr_state_points(state, model, initial, context, guard);
                self.add_expr_state_points(state, model, initial, context, address);
                self.add_expr_state_points(state, model, initial, context, value);
                self.add_memory_point(state, model, initial, context, address, *width);
            }
        }
    }

    fn add_expr_state_points(
        &self,
        state: &mut MachineState,
        model: &Z3Model,
        initial: &Z3State,
        context: &Z3State,
        expr: &Expr,
    ) {
        expr.visit_children(|child| {
            self.add_expr_state_points(state, model, initial, context, child);
        });
        match expr {
            Expr::ReadRegister { register, width } => {
                self.add_register_point(state, model, initial, context, register, Some(*width));
            }
            Expr::ReadMemory { address, width } => {
                self.add_memory_point(state, model, initial, context, address, *width);
            }
            _ => {}
        }
    }

    fn add_register_point(
        &self,
        state: &mut MachineState,
        model: &Z3Model,
        initial: &Z3State,
        context: &Z3State,
        register: &Expr,
        value_width: Option<u16>,
    ) {
        let Some(width) = value_width else {
            return;
        };
        let selector = Z3State::lower_expr(register, context);
        let Some(selector_value) = eval_model_bv(model, &selector) else {
            return;
        };
        let value = initial.read_register(&selector, width);
        if let Some(value) = eval_model_bv(model, &value) {
            state.registers.insert(selector_value.value, value);
        }
    }

    fn add_memory_point(
        &self,
        state: &mut MachineState,
        model: &Z3Model,
        initial: &Z3State,
        context: &Z3State,
        address: &Expr,
        width: u16,
    ) {
        let address = Z3State::lower_expr(address, context);

        assert_eq!(width % 8, 0, "Memory width must be byte-aligned");
        for byte_index in 0..(width / 8) {
            let byte_address = bv_add_const(&address, byte_index as u128);
            let byte_value = initial.read_memory(&byte_address, 8);
            if let (Some(byte_address), Some(byte_value)) = (
                eval_model_bv(model, &byte_address),
                eval_model_bv(model, &byte_value),
            ) {
                state
                    .memory
                    .insert((byte_address.value, 8), BitWord::new(byte_value.value, 8));
            }
        }
    }
}

#[derive(Clone)]
struct Z3State {
    registers: HashMap<(u16, u16), Z3Array>,
    memory: HashMap<u16, Z3Array>,
}

enum Z3Observation {
    Register { selector: BV, width: u16 },
    Memory { address: BV, width: u16 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Z3ObservationSide {
    Left,
    Right,
}

impl Z3State {
    fn new() -> Self {
        Self {
            registers: HashMap::new(),
            memory: HashMap::new(),
        }
    }

    fn observe_effect_destination(effect: &Effect, before: &Self) -> Z3Observation {
        match effect {
            Effect::WriteRegister {
                register, value, ..
            } => Z3Observation::Register {
                selector: Self::lower_expr(register, before),
                width: value
                    .expr_width()
                    .expect("Register write value needs width"),
            },
            Effect::WriteMemory { address, width, .. } => Z3Observation::Memory {
                address: Self::lower_expr(address, before),
                width: *width,
            },
        }
    }

    fn apply_collapsed_effect(&mut self, effect: &Effect, before: &Self) {
        match effect {
            Effect::WriteRegister {
                guard,
                register,
                value,
            } => {
                let guard = Self::lower_guard(guard, before);
                let register = Self::lower_expr(register, before);
                let value = Self::lower_expr(value, before);
                let key = (register.get_size() as u16, value.get_size() as u16);
                let old_file = self.register_file(key.0, key.1);
                let written_file = old_file.store(&register, &value);
                let next_file = guard.ite(&written_file, &old_file);
                self.registers.insert(key, next_file);
            }
            Effect::WriteMemory {
                guard,
                address,
                value,
                width,
            } => {
                let guard = Self::lower_guard(guard, before);
                let address = Self::lower_expr(address, before);
                let value = Self::lower_expr(value, before);
                let address_width = address.get_size() as u16;
                let old_memory = self.memory_array(address_width);
                let written_memory =
                    self.write_memory_unconditional(&old_memory, &address, &value, *width);
                let next_memory = guard.ite(&written_memory, &old_memory);
                self.memory.insert(address_width, next_memory);
            }
        }
    }

    fn lower_expr(expr: &Expr, state: &Self) -> BV {
        match expr {
            Expr::Const { value, width } => bv_const(*value, *width),
            Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
                register,
                identifier_width,
            })) => bv_const(register.0 as u128, *identifier_width),
            Expr::Operand(_) | Expr::DerivedValue(_) => {
                unreachable!("Z3 lowering expects collapsed effects, got {expr:?}")
            }
            Expr::ReadRegister { register, width } => {
                let register = Self::lower_expr(register, state);
                state.read_register(&register, *width)
            }
            Expr::ReadMemory { address, width } => {
                let address = Self::lower_expr(address, state);
                state.read_memory(&address, *width)
            }
            Expr::Add(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvadd(&Self::lower_expr(rhs, state))
            }
            Expr::Sub(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvsub(&Self::lower_expr(rhs, state))
            }
            Expr::Mul(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvmul(&Self::lower_expr(rhs, state))
            }
            Expr::UnsignedDivide(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvudiv(&Self::lower_expr(rhs, state))
            }
            Expr::UnsignedRemainder(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvurem(&Self::lower_expr(rhs, state))
            }
            Expr::And(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvand(&Self::lower_expr(rhs, state))
            }
            Expr::Or(lhs, rhs) => Self::lower_expr(lhs, state).bvor(&Self::lower_expr(rhs, state)),
            Expr::Xor(lhs, rhs) => {
                Self::lower_expr(lhs, state).bvxor(&Self::lower_expr(rhs, state))
            }
            Expr::Not(value) => Self::lower_expr(value, state).bvnot(),
            Expr::ShiftLeft(value, amount) => {
                Self::lower_expr(value, state).bvshl(&Self::lower_expr(amount, state))
            }
            Expr::LogicalShiftRight(value, amount) => {
                Self::lower_expr(value, state).bvlshr(&Self::lower_expr(amount, state))
            }
            Expr::ArithmeticShiftRight(value, amount) => {
                Self::lower_expr(value, state).bvashr(&Self::lower_expr(amount, state))
            }
            Expr::RotateRight(value, amount) => {
                Self::lower_expr(value, state).bvrotr(&Self::lower_expr(amount, state))
            }
            Expr::Equal(lhs, rhs) => {
                bool_to_bv(&Self::lower_expr(lhs, state).eq(&Self::lower_expr(rhs, state)))
            }
            Expr::UnsignedLessThan(lhs, rhs) => {
                bool_to_bv(&Self::lower_expr(lhs, state).bvult(&Self::lower_expr(rhs, state)))
            }
            Expr::SignedLessThan(lhs, rhs) => {
                bool_to_bv(&Self::lower_expr(lhs, state).bvslt(&Self::lower_expr(rhs, state)))
            }
            Expr::Extract { value, high, low } => {
                Self::lower_expr(value, state).extract((*high).into(), (*low).into())
            }
            Expr::Concat(values) => {
                let mut values = values.iter().map(|value| Self::lower_expr(value, state));
                let first = values
                    .next()
                    .expect("Concat must contain at least one value");
                values.fold(first, |acc, value| acc.concat(&value))
            }
            Expr::ZeroExtend { value, to_width } => {
                let value = Self::lower_expr(value, state);
                value.zero_ext(u32::from(*to_width) - value.get_size())
            }
            Expr::SignExtend { value, to_width } => {
                let value = Self::lower_expr(value, state);
                value.sign_ext(u32::from(*to_width) - value.get_size())
            }
            Expr::CountOnes(value) => {
                let value = Self::lower_expr(value, state);
                let width = value.get_size();
                (0..width).fold(BV::from_u64(0, width), |sum, bit| {
                    let bit_value = value.extract(bit, bit).zero_ext(width - 1);
                    sum.bvadd(&bit_value)
                })
            }
            Expr::AddCarryOut {
                lhs,
                rhs,
                carry_in,
                width,
            } => {
                let lhs = Self::lower_expr(lhs, state).zero_ext(1);
                let rhs = Self::lower_expr(rhs, state).zero_ext(1);
                let carry_in = Self::lower_expr(carry_in, state).zero_ext(u32::from(*width));
                let sum = lhs.bvadd(&rhs).bvadd(&carry_in);
                sum.extract(u32::from(*width), u32::from(*width))
            }
            Expr::AddOverflow {
                lhs,
                rhs,
                carry_in,
                width,
            } => {
                let lhs = Self::lower_expr(lhs, state);
                let rhs = Self::lower_expr(rhs, state);
                let carry_in = Self::lower_expr(carry_in, state).zero_ext(u32::from(*width) - 1);
                let result = lhs.bvadd(&rhs).bvadd(&carry_in);
                signed_add_overflow(&lhs, &rhs, &result, *width)
            }
            Expr::SubCarryOut {
                lhs,
                rhs,
                borrow_in,
                width,
            } => {
                let lhs = Self::lower_expr(lhs, state).zero_ext(1);
                let rhs = Self::lower_expr(rhs, state).zero_ext(1);
                let borrow_in = Self::lower_expr(borrow_in, state).zero_ext(u32::from(*width));
                bool_to_bv(&rhs.bvadd(&borrow_in).bvule(&lhs))
            }
            Expr::SubOverflow {
                lhs,
                rhs,
                borrow_in,
                width,
            } => {
                let lhs = Self::lower_expr(lhs, state);
                let rhs = Self::lower_expr(rhs, state);
                let borrow_in = Self::lower_expr(borrow_in, state).zero_ext(u32::from(*width) - 1);
                let result = lhs.bvsub(&rhs).bvsub(&borrow_in);
                signed_sub_overflow(&lhs, &rhs, &result, *width)
            }
            Expr::Select {
                condition,
                when_true,
                when_false,
            } => {
                let condition = Self::lower_guard(condition, state);
                let when_true = Self::lower_expr(when_true, state);
                let when_false = Self::lower_expr(when_false, state);
                condition.ite(&when_true, &when_false)
            }
        }
    }

    fn lower_guard(expr: &Expr, state: &Self) -> Bool {
        let value = Self::lower_expr(expr, state);
        assert_eq!(value.get_size(), 1, "Guard expressions must be 1 bit");
        value.eq(BV::from_u64(1, 1))
    }

    fn read_register(&self, selector: &BV, width: u16) -> BV {
        self.register_file(selector.get_size() as u16, width)
            .select(selector)
            .as_bv()
            .expect("Register file select should produce a bit-vector")
    }

    fn read_memory(&self, address: &BV, width: u16) -> BV {
        assert_eq!(width % 8, 0, "Memory read width must be byte-aligned");
        if width == 8 {
            return self
                .memory_array(address.get_size() as u16)
                .select(address)
                .as_bv()
                .expect("Memory select should produce an 8-bit bit-vector");
        }

        let bytes = (0..(width / 8)).rev().map(|byte_index| {
            let byte_address = bv_add_const(address, byte_index as u128);
            self.memory_array(address.get_size() as u16)
                .select(&byte_address)
                .as_bv()
                .expect("Memory select should produce an 8-bit bit-vector")
        });
        concat_bvs(bytes)
    }

    fn write_memory_unconditional(
        &self,
        memory: &Z3Array,
        address: &BV,
        value: &BV,
        width: u16,
    ) -> Z3Array {
        assert_eq!(width % 8, 0, "Memory write width must be byte-aligned");
        let value = if value.get_size() < u32::from(width) {
            value.zero_ext(u32::from(width) - value.get_size())
        } else {
            value.clone()
        };
        let mut written = memory.clone();
        for byte_index in 0..(width / 8) {
            let low = u32::from(byte_index * 8);
            let byte = value.extract(low + 7, low);
            let byte_address = bv_add_const(address, byte_index as u128);
            written = written.store(&byte_address, &byte);
        }
        written
    }

    fn register_file(&self, identifier_width: u16, value_width: u16) -> Z3Array {
        self.registers
            .get(&(identifier_width, value_width))
            .cloned()
            .unwrap_or_else(|| {
                Z3Array::new_const(
                    format!("initial_reg_{identifier_width}_{value_width}"),
                    &Sort::bitvector(identifier_width.into()),
                    &Sort::bitvector(value_width.into()),
                )
            })
    }

    fn memory_array(&self, address_width: u16) -> Z3Array {
        self.memory.get(&address_width).cloned().unwrap_or_else(|| {
            Z3Array::new_const(
                format!("initial_mem_{address_width}"),
                &Sort::bitvector(address_width.into()),
                &Sort::bitvector(8),
            )
        })
    }
}

fn bool_to_bv(value: &Bool) -> BV {
    value.ite(&BV::from_u64(1, 1), &BV::from_u64(0, 1))
}

fn bv_const(value: u128, width: u16) -> BV {
    let value = value & bit_mask(width);
    if let Ok(value) = u64::try_from(value) {
        BV::from_u64(value, width.into())
    } else {
        BV::from_str(width.into(), &value.to_string())
            .expect("u128 decimal literal should construct a Z3 bit-vector")
    }
}

fn bv_add_const(value: &BV, rhs: u128) -> BV {
    value.bvadd(&bv_const(rhs, value.get_size() as u16))
}

fn concat_bvs(values: impl IntoIterator<Item = BV>) -> BV {
    let mut values = values.into_iter();
    let first = values.next().expect("At least one bit-vector is required");
    values.fold(first, |acc, value| acc.concat(&value))
}

fn signed_add_overflow(lhs: &BV, rhs: &BV, result: &BV, width: u16) -> BV {
    let sign_bit = u32::from(width - 1);
    let lhs_sign = lhs.extract(sign_bit, sign_bit);
    let rhs_sign = rhs.extract(sign_bit, sign_bit);
    let result_sign = result.extract(sign_bit, sign_bit);
    let signs_same = lhs_sign.bvxor(&rhs_sign).eq(BV::from_u64(0, 1));
    let result_changed = lhs_sign.bvxor(&result_sign).eq(BV::from_u64(1, 1));
    bool_to_bv(&Bool::and(&[&signs_same, &result_changed]))
}

fn signed_sub_overflow(lhs: &BV, rhs: &BV, result: &BV, width: u16) -> BV {
    let sign_bit = u32::from(width - 1);
    let lhs_sign = lhs.extract(sign_bit, sign_bit);
    let rhs_sign = rhs.extract(sign_bit, sign_bit);
    let result_sign = result.extract(sign_bit, sign_bit);
    let signs_differ = lhs_sign.bvxor(&rhs_sign).eq(BV::from_u64(1, 1));
    let result_changed = lhs_sign.bvxor(&result_sign).eq(BV::from_u64(1, 1));
    bool_to_bv(&Bool::and(&[&signs_differ, &result_changed]))
}

fn eval_model_bv(model: &Z3Model, value: &BV) -> Option<BitWord> {
    let evaluated = model.eval(value, true)?;
    z3_bv_to_u128(&evaluated).map(|value| BitWord::new(value, evaluated.get_size() as u16))
}

fn z3_bv_to_u128(value: &BV) -> Option<u128> {
    if let Some(value) = value.as_u64() {
        return Some(value.into());
    }

    let text = value.to_string();
    if let Some(hex) = text.strip_prefix("#x") {
        return u128::from_str_radix(hex, 16).ok();
    }
    if let Some(binary) = text.strip_prefix("#b") {
        return u128::from_str_radix(binary, 2).ok();
    }
    text.parse().ok()
}

fn collapse_effect(effect: Effect, instruction: &DecodedInstruction) -> Effect {
    match effect {
        Effect::WriteRegister {
            guard,
            register,
            value,
        } => Effect::WriteRegister {
            guard: guard.collapse(instruction).canonicalize(),
            register: register.collapse(instruction).canonicalize(),
            value: value.collapse(instruction).canonicalize(),
        },
        Effect::WriteMemory {
            guard,
            address,
            value,
            width,
        } => Effect::WriteMemory {
            guard: guard.collapse(instruction).canonicalize(),
            address: address.collapse(instruction).canonicalize(),
            value: value.collapse(instruction).canonicalize(),
            width,
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Equivalence {
    Equal,
    /// A concrete state witnessing inequality.
    Unequal(MachineState),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitWord {
    pub value: u128,
    pub width: u16,
}

impl BitWord {
    pub fn new(value: u128, width: u16) -> Self {
        assert!(
            width > 0 && width <= 128,
            "BitWord width must be in 1..=128"
        );
        Self {
            value: value & bit_mask(width),
            width,
        }
    }

    pub fn bool(value: bool) -> Self {
        Self::new(value as u128, 1)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MachineState {
    /// Register values keyed by the evaluated register identifier.
    ///
    /// For fixed registers this is the numeric register id; for symbolic
    /// register expressions it is the concrete identifier produced by a
    /// counterexample assignment.
    pub registers: HashMap<u128, BitWord>,
    /// Memory values keyed by `(byte_address, width_in_bits)`.
    ///
    /// Counterexamples and the evaluator store bytes, so the width is always 8.
    /// Wider accesses are assembled little-endian.
    pub memory: HashMap<(u128, u16), BitWord>,
}

fn is_allowed_stack_scratch_address(address: &Expr, isa: &ISA) -> bool {
    let Some((direction, offset)) = stack_pointer_relative_offset(address, isa.sp.register) else {
        return false;
    };

    let stack_size = isa.sp.stack_size as u128;
    if offset == 0 || offset > stack_size {
        return false;
    }

    direction == isa.sp.direction
}

fn stack_pointer_relative_offset(
    address: &Expr,
    sp: ArchitecturalRegister,
) -> Option<(StackDirection, u128)> {
    if is_stack_pointer_value(address, sp) {
        return Some((StackDirection::Upwards, 0));
    }

    match address {
        Expr::Add(lhs, rhs) => sp_relative_add_offset(lhs, rhs, sp),
        Expr::Sub(lhs, rhs) if is_stack_pointer_value(lhs, sp) => {
            constant_value(rhs).map(|(value, _)| (StackDirection::Downwards, value))
        }
        _ => None,
    }
}

fn sp_relative_add_offset(
    lhs: &Expr,
    rhs: &Expr,
    sp: ArchitecturalRegister,
) -> Option<(StackDirection, u128)> {
    if is_stack_pointer_value(lhs, sp) {
        constant_value(rhs).and_then(twos_complement_offset)
    } else if is_stack_pointer_value(rhs, sp) {
        constant_value(lhs).and_then(twos_complement_offset)
    } else {
        None
    }
}

fn twos_complement_offset((value, width): (u128, u16)) -> Option<(StackDirection, u128)> {
    let mask = checked_bit_mask(width)?;
    let value = value & mask;
    if value == 0 {
        return Some((StackDirection::Upwards, 0));
    }

    let sign_bit = 1u128.checked_shl((width - 1) as u32)?;
    if value & sign_bit == 0 {
        Some((StackDirection::Upwards, value))
    } else {
        Some((StackDirection::Downwards, ((!value).wrapping_add(1)) & mask))
    }
}

fn is_stack_pointer_value(expr: &Expr, sp: ArchitecturalRegister) -> bool {
    match expr {
        Expr::ReadRegister { register, .. } => register_destination(register)
            .is_some_and(|destination| destination == sp.identifier as u128),
        _ => false,
    }
}

fn register_destination(register: &Expr) -> Option<u128> {
    match register {
        Expr::Const { value, .. } => Some(*value),
        Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed { register, .. })) => {
            Some(register.0 as u128)
        }
        _ => None,
    }
}

fn constant_value(expr: &Expr) -> Option<(u128, u16)> {
    match expr {
        Expr::Const { value, width } => Some((*value, *width)),
        _ => None,
    }
}

fn checked_bit_mask(width: u16) -> Option<u128> {
    if width == 0 || width > 128 {
        return None;
    }
    Some(if width == 128 {
        !0
    } else {
        (1u128 << width) - 1
    })
}

pub fn bit_mask(width: u16) -> u128 {
    assert!(
        width > 0 && width <= 128,
        "Bit-vector width must be in 1..=128"
    );
    if width == 128 {
        !0
    } else {
        (1u128 << width) - 1
    }
}

fn instruction_effects<'a>(instruction: &DecodedInstruction, isa: &'a ISA) -> &'a [Effect] {
    let instruction_name = &instruction.name;
    &isa.instructions
        .iter()
        .find(|candidate| candidate.name == *instruction_name)
        .unwrap_or_else(|| {
            panic!(
                "Instruction in sequence should match with an instruction in the ISA, but {instruction_name} did not match!"
            )
        })
        .effects
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        evaluator::{self, PreparedInstruction},
        instruction_semantics::*,
        isa_specification::{Instruction, InstructionForm, StackPointer},
    };
    use rand::{RngExt, SeedableRng, rngs::StdRng};
    use z3::ast::Ast;

    fn decoded(name: &str) -> DecodedInstruction {
        DecodedInstruction {
            name: name.to_owned(),
            form: InstructionForm::new(format!("{name}_form")),
            bits: Vec::new(),
            fields: Vec::new(),
        }
    }

    /// Runs straight-line code. A counterexample must define every location used.
    fn execute_program_concrete(
        program: &Program,
        isa: &ISA,
        state: &MachineState,
    ) -> MachineState {
        let mut state = state.clone();
        for instruction in program.iter_instructions() {
            PreparedInstruction::new(instruction, isa)
                .and_then(|instruction| instruction.execute(&mut state))
                .unwrap_or_else(|error| panic!("{}: {error}", instruction.name));
        }
        state
    }

    /// Lowers a ground expression and lets Z3 reduce it to a literal.
    fn z3_value(expr: &Expr, state: &Z3State) -> BitWord {
        let value = Z3State::lower_expr(expr, state).simplify();
        BitWord::new(
            z3_bv_to_u128(&value).unwrap_or_else(|| panic!("{expr:?} gave {value}")),
            value.get_size() as u16,
        )
    }

    /// Every non-leaf operator applied to the same operands.
    fn operator_cases(a: &Expr, b: &Expr, flag: &Expr, width: u16) -> Vec<Expr> {
        let (a, b, flag) = (|| a.clone(), || b.clone(), || flag.clone());
        let mut cases = vec![
            add(a(), b()),
            sub(a(), b()),
            mul(a(), b()),
            unsigned_divide(a(), b()),
            unsigned_remainder(a(), b()),
            riscv_signed_divide(a(), b(), width),
            riscv_signed_remainder(a(), b(), width),
            and_expr(a(), b()),
            or_expr(a(), b()),
            xor_expr(a(), b()),
            not_expr(a()),
            shift_left(a(), b()),
            logical_shift_right(a(), b()),
            arithmetic_shift_right(a(), b()),
            rotate_right(a(), b()),
            equal(a(), b()),
            unsigned_less_than(a(), b()),
            signed_less_than(a(), b()),
            extract(a(), width - 1, width / 2),
            extract(a(), width / 2, 0),
            zero_extend(a(), 128),
            sign_extend(a(), 128),
            count_ones(a()),
            add_carry_out(a(), b(), flag(), width),
            add_overflow(a(), b(), flag(), width),
            sub_carry_out(a(), b(), flag(), width),
            sub_overflow(a(), b(), flag(), width),
            select(flag(), a(), b()),
        ];
        if width <= 64 {
            cases.push(concat([a(), b()]));
        }
        cases
    }

    #[test]
    fn evaluator_matches_z3_on_every_operator() {
        let mut rng = StdRng::seed_from_u64(0x6e7a_2026);
        let state = Z3State::new();
        let concrete = MachineState::default();
        let mut compared = 0;
        for width in [1, 2, 7, 8, 32, 64, 127, 128] {
            let mask = bit_mask(width);
            let sign = 1 << (width - 1);
            let mut values = vec![
                0,
                1,
                sign - 1,
                sign,
                mask - 1,
                mask,
                u128::from(width) & mask,
            ];
            values.sort_unstable();
            values.dedup();
            let mut pairs: Vec<(u128, u128)> = values
                .iter()
                .flat_map(|&a| values.iter().map(move |&b| (a, b)))
                .collect();
            for _ in 0..24 {
                let (a, b) = (rng.random::<u128>() & mask, rng.random::<u128>() & mask);
                // Small second operands exercise in-range shifts and quotients.
                pairs.extend([(a, b), (a, b % u128::from(width))]);
            }
            for (a, b) in pairs {
                for flag in [false, true] {
                    let operands = (constant(a, width), constant(b, width));
                    for expr in operator_cases(&operands.0, &operands.1, &bool_const(flag), width) {
                        assert_eq!(
                            evaluator::evaluate(&expr, &concrete),
                            Ok(z3_value(&expr, &state)),
                            "{expr:?}"
                        );
                        compared += 1;
                    }
                }
            }
        }
        assert!(compared > 20_000, "only {compared} comparisons");
    }

    /// Division must also agree when Z3 has to reason symbolically.
    #[test]
    fn z3_proves_division_rules_for_all_inputs() {
        with_z3_config(&Z3Config::new(), || {
            let state = Z3State::new();
            let (a, b) = (read_register(reg(0), 8), read_register(reg(1), 8));
            let [x, y] = [&a, &b].map(|value| Z3State::lower_expr(value, &state));
            let lower = |expr: Expr| Z3State::lower_expr(&expr, &state);
            let zero = y.eq(BV::from_u64(0, 8));
            // bvsdiv differs from RISC-V only for a zero divisor.
            let quotient = zero.ite(&BV::from_u64(0xff, 8), &x.bvsdiv(&y));
            let solver = Solver::new();
            solver.assert(&Bool::or(&[
                &lower(riscv_signed_divide(a.clone(), b.clone(), 8)).ne(&quotient),
                &lower(riscv_signed_remainder(a, b, 8)).ne(&x.bvsrem(&y)),
            ]));
            assert_eq!(solver.check(), SatResult::Unsat);
        });
    }

    /// Covers state reads, guards and simultaneous commits in both models.
    #[test]
    fn evaluator_matches_z3_on_instruction_effects() {
        let mut rng = StdRng::seed_from_u64(0x57a7e);
        let r = |id| read_register(reg(id), 32);
        // Four overlapping word addresses, including two that wrap to zero.
        let address = |id| or_expr(zero_extend(extract(r(id), 2, 0), 8), constant(0xf8, 8));
        let isa = test_isa(
            (0..4).map(|id| test_arch_register(id, 8, 32)).collect(),
            vec![isa_instruction(
                "MIX",
                vec![
                    Effect::write_register(reg(0), read_memory(address(1), 32)),
                    Effect::write_register_if(
                        signed_less_than(r(0), r(1)),
                        reg(1),
                        unsigned_divide(r(2), r(0)),
                    ),
                    Effect::write_register(
                        // The destination depends on state.
                        add(constant(2, 8), zero_extend(extract(r(3), 0, 0), 8)),
                        sign_extend(read_memory(address(2), 16), 32),
                    ),
                    Effect::write_memory_if(
                        unsigned_less_than(r(2), r(3)),
                        address(3),
                        xor_expr(r(0), r(2)),
                        32,
                    ),
                ],
            )],
        );
        let program = decoded_sequence(&["MIX"; 4]);
        for _ in 0..64 {
            let mut concrete = MachineState::default();
            let mut initial = Vec::new();
            for id in 0..4 {
                let value = rng.random::<u32>().into();
                concrete.registers.insert(id, BitWord::new(value, 32));
                initial.push(Effect::write_register(reg(id as u8), constant(value, 32)));
            }
            for byte in (0..8).chain(0xf8..0x100) {
                let value = rng.random::<u8>().into();
                concrete.memory.insert((byte, 8), BitWord::new(value, 8));
                initial.push(Effect::write_memory(
                    constant(byte, 8),
                    constant(value, 8),
                    8,
                ));
            }
            let mut symbolic = Z3State::new();
            for effect in &initial {
                let before = symbolic.clone();
                symbolic.apply_collapsed_effect(effect, &before);
            }
            let manager = Z3EquivalenceManager::from_instructions(&program, &program, &isa);
            let (symbolic, _) =
                manager.execute_program_observing(&symbolic, &program, Z3ObservationSide::Left);
            let concrete = execute_program_concrete(&program, &isa, &concrete);
            for (&id, &value) in &concrete.registers {
                assert_eq!(value, z3_value(&r(id as u8), &symbolic));
            }
            for (&(byte, _), &value) in &concrete.memory {
                let read = read_memory(constant(byte, 8), 8);
                assert_eq!(value, z3_value(&read, &symbolic));
            }
        }
    }

    fn isa_instruction(name: &str, effects: Vec<Effect>) -> Instruction {
        let mut instruction = Instruction::new(name, 0);
        instruction.effects = effects;
        instruction
    }

    fn reg(register: u8) -> Expr {
        fixed_register(Register(register), 8)
    }

    fn read_reg(register: u8) -> Expr {
        read_register(reg(register), 32)
    }

    fn test_arch_register(
        identifier: u8,
        identifier_width: u8,
        width: u8,
    ) -> ArchitecturalRegister {
        ArchitecturalRegister {
            identifier,
            identifier_width,
            width,
        }
    }

    fn test_isa(registers: Vec<ArchitecturalRegister>, instructions: Vec<Instruction>) -> ISA {
        let sp = test_arch_register(254, 8, 32);
        ISA {
            registers,
            instructions,
            sp: StackPointer {
                register: sp,
                stack_size: 16,
                direction: StackDirection::Downwards,
            },
            pc: test_arch_register(253, 8, 32),
        }
    }

    fn equivalence_test_isa(width: u8, instructions: Vec<Instruction>) -> ISA {
        test_isa(
            (0u8..8)
                .map(|identifier| test_arch_register(identifier, 8, width))
                .collect(),
            instructions,
        )
    }

    fn decoded_sequence(names: &[&str]) -> Program {
        Program::from_instructions(names.iter().map(|name| decoded(name)).collect())
    }

    #[test]
    fn z3_equivalence_manager_compares_register_effects() {
        let isa = equivalence_test_isa(
            8,
            vec![
                isa_instruction(
                    "WRITE_R0_ONE",
                    vec![Effect::write_register(reg(0), constant(1, 8))],
                ),
                isa_instruction(
                    "WRITE_R0_ONE_AGAIN",
                    vec![Effect::write_register(reg(0), constant(1, 8))],
                ),
                isa_instruction(
                    "WRITE_R0_TWO",
                    vec![Effect::write_register(reg(0), constant(2, 8))],
                ),
            ],
        );
        let left = decoded_sequence(&["WRITE_R0_ONE"]);
        let equal_right = decoded_sequence(&["WRITE_R0_ONE_AGAIN"]);
        let unequal_right = decoded_sequence(&["WRITE_R0_TWO"]);
        let mut manager = Z3EquivalenceManager::from_instructions(&left, &equal_right, &isa);

        assert_eq!(manager.compare_instructions(), Equivalence::Equal);

        manager.replace_right_instruction(&unequal_right);
        let Equivalence::Unequal(counterexample) = manager.compare_instructions() else {
            panic!("expected Z3 to find a register counterexample");
        };
        assert_eq!(
            execute_program_concrete(&left, &isa, &counterexample).registers[&0].value,
            1
        );
        assert_eq!(
            execute_program_concrete(&unequal_right, &isa, &counterexample).registers[&0].value,
            2
        );
    }

    #[test]
    fn z3_equivalence_manager_observes_only_live_out_registers() {
        let isa = equivalence_test_isa(
            8,
            vec![
                isa_instruction(
                    "WRITE_R1_ONE",
                    vec![Effect::write_register(reg(1), constant(1, 8))],
                ),
                isa_instruction(
                    "WRITE_R1_TWO",
                    vec![Effect::write_register(reg(1), constant(2, 8))],
                ),
            ],
        );
        let left = decoded_sequence(&["WRITE_R1_ONE"]);
        let right = decoded_sequence(&["WRITE_R1_TWO"]);

        let mut scratch_manager = Z3EquivalenceManager::from_instructions_with_live_out_registers(
            &left,
            &right,
            &isa,
            vec![],
        );
        assert_eq!(scratch_manager.compare_instructions(), Equivalence::Equal);

        let mut live_out_manager = Z3EquivalenceManager::from_instructions_with_live_out_registers(
            &left,
            &right,
            &isa,
            vec![test_arch_register(1, 8, 8)],
        );
        assert!(matches!(
            live_out_manager.compare_instructions(),
            Equivalence::Unequal(_)
        ));
    }

    #[test]
    fn z3_equivalence_manager_uses_stack_scratch_memory_policy() {
        let sp = Expr::ReadRegister {
            register: Box::new(fixed_register(Register(254), 8)),
            width: 32,
        };
        let stack_scratch_address = sub(sp, constant(4, 32));
        let arbitrary_address = read_reg(0);
        let isa = equivalence_test_isa(
            8,
            vec![
                isa_instruction("NOP", vec![]),
                isa_instruction(
                    "STACK_SCRATCH",
                    vec![Effect::write_memory(
                        stack_scratch_address.clone(),
                        constant(0xaa, 8),
                        8,
                    )],
                ),
                isa_instruction(
                    "ARBITRARY_MEMORY",
                    vec![Effect::write_memory(
                        arbitrary_address,
                        constant(0xaa, 8),
                        8,
                    )],
                ),
            ],
        );
        let empty = decoded_sequence(&["NOP"]);
        let stack_scratch = decoded_sequence(&["STACK_SCRATCH"]);
        let arbitrary_memory = decoded_sequence(&["ARBITRARY_MEMORY"]);

        let mut right_scratch_manager =
            Z3EquivalenceManager::from_instructions_with_live_out_registers(
                &empty,
                &stack_scratch,
                &isa,
                vec![],
            );
        assert_eq!(
            right_scratch_manager.compare_instructions(),
            Equivalence::Equal
        );

        let mut right_arbitrary_manager =
            Z3EquivalenceManager::from_instructions_with_live_out_registers(
                &empty,
                &arbitrary_memory,
                &isa,
                vec![],
            );
        assert!(matches!(
            right_arbitrary_manager.compare_instructions(),
            Equivalence::Unequal(_)
        ));

        let mut left_scratch_manager =
            Z3EquivalenceManager::from_instructions_with_live_out_registers(
                &stack_scratch,
                &empty,
                &isa,
                vec![],
            );
        assert!(matches!(
            left_scratch_manager.compare_instructions(),
            Equivalence::Unequal(_)
        ));
    }

    #[test]
    fn z3_equivalence_manager_handles_wide_memory_write_aliasing() {
        let address = constant(0x20, 8);
        let value = constant(0x4433_2211, 32);
        let isa = equivalence_test_isa(
            8,
            vec![
                isa_instruction(
                    "STORE32",
                    vec![Effect::write_memory(address.clone(), value.clone(), 32)],
                ),
                isa_instruction(
                    "STORE32_BYTES",
                    vec![
                        Effect::write_memory(address.clone(), extract(value.clone(), 7, 0), 8),
                        Effect::write_memory(
                            add(address.clone(), constant(1, 8)),
                            extract(value.clone(), 15, 8),
                            8,
                        ),
                        Effect::write_memory(
                            add(address.clone(), constant(2, 8)),
                            extract(value.clone(), 23, 16),
                            8,
                        ),
                        Effect::write_memory(
                            add(address.clone(), constant(3, 8)),
                            extract(value.clone(), 31, 24),
                            8,
                        ),
                    ],
                ),
                isa_instruction(
                    "STORE32_BAD_BYTE_1",
                    vec![
                        Effect::write_memory(address.clone(), extract(value.clone(), 7, 0), 8),
                        Effect::write_memory(
                            add(address.clone(), constant(1, 8)),
                            constant(0, 8),
                            8,
                        ),
                        Effect::write_memory(
                            add(address.clone(), constant(2, 8)),
                            extract(value.clone(), 23, 16),
                            8,
                        ),
                        Effect::write_memory(
                            add(address.clone(), constant(3, 8)),
                            extract(value, 31, 24),
                            8,
                        ),
                    ],
                ),
            ],
        );
        let left = decoded_sequence(&["STORE32"]);
        let equal_right = decoded_sequence(&["STORE32_BYTES"]);
        let unequal_right = decoded_sequence(&["STORE32_BAD_BYTE_1"]);
        let mut manager = Z3EquivalenceManager::from_instructions(&left, &equal_right, &isa);

        assert_eq!(manager.compare_instructions(), Equivalence::Equal);

        manager.replace_right_instruction(&unequal_right);
        let Equivalence::Unequal(counterexample) = manager.compare_instructions() else {
            panic!("expected Z3 to find a memory counterexample");
        };
        let left_output = execute_program_concrete(&left, &isa, &counterexample);
        let right_output = execute_program_concrete(&unequal_right, &isa, &counterexample);

        assert_eq!(left_output.memory[&(0x21, 8)].value, 0x22);
        assert_eq!(right_output.memory[&(0x21, 8)].value, 0);
    }

    #[test]
    fn z3_equivalence_manager_random_counterexamples_match_concrete_execution() {
        let r0 = read_register(reg(0), 8);
        let r1 = read_register(reg(1), 8);
        let r2 = read_register(reg(2), 8);
        let mem20 = read_memory(constant(0x20, 8), 8);
        let mem21 = read_memory(constant(0x21, 8), 8);
        let isa = equivalence_test_isa(
            8,
            vec![
                isa_instruction(
                    "MOV_R0_R1",
                    vec![Effect::write_register(reg(0), r1.clone())],
                ),
                isa_instruction(
                    "MOV_R0_R2",
                    vec![Effect::write_register(reg(0), r2.clone())],
                ),
                isa_instruction(
                    "ADD_R0_R1_R2",
                    vec![Effect::write_register(reg(0), add(r1.clone(), r2.clone()))],
                ),
                isa_instruction(
                    "SUB_R0_R1_R2",
                    vec![Effect::write_register(reg(0), sub(r1.clone(), r2.clone()))],
                ),
                isa_instruction(
                    "XOR_R0_R1_R2",
                    vec![Effect::write_register(
                        reg(0),
                        xor_expr(r1.clone(), r2.clone()),
                    )],
                ),
                isa_instruction(
                    "LOW_R0",
                    vec![Effect::write_register(reg(0), constant(0x3c, 8))],
                ),
                isa_instruction(
                    "HIGH_R0",
                    vec![Effect::write_register(reg(0), constant(0xc3, 8))],
                ),
                isa_instruction(
                    "GUARDED_R0",
                    vec![Effect::write_register_if(
                        unsigned_less_than(r1.clone(), r2.clone()),
                        reg(0),
                        constant(0x5a, 8),
                    )],
                ),
                isa_instruction(
                    "STORE20_R0",
                    vec![Effect::write_memory(constant(0x20, 8), r0.clone(), 8)],
                ),
                isa_instruction(
                    "STORE21_R1",
                    vec![Effect::write_memory(constant(0x21, 8), r1.clone(), 8)],
                ),
                isa_instruction(
                    "LOAD20_R0",
                    vec![Effect::write_register(reg(0), mem20.clone())],
                ),
                isa_instruction(
                    "LOAD21_R0",
                    vec![Effect::write_register(reg(0), mem21.clone())],
                ),
            ],
        );
        let instruction_names = [
            "MOV_R0_R1",
            "MOV_R0_R2",
            "ADD_R0_R1_R2",
            "SUB_R0_R1_R2",
            "XOR_R0_R1_R2",
            "LOW_R0",
            "HIGH_R0",
            "GUARDED_R0",
            "STORE20_R0",
            "STORE21_R1",
            "LOAD20_R0",
            "LOAD21_R0",
        ];
        let mut rng = StdRng::seed_from_u64(0x5a3c_2026);
        let mut checked_counterexamples = 0;

        for _ in 0..96 {
            let left = random_decoded_sequence(&instruction_names, &mut rng);
            let right = random_decoded_sequence(&instruction_names, &mut rng);
            let mut manager = Z3EquivalenceManager::from_instructions(&left, &right, &isa);

            if let Equivalence::Unequal(counterexample) = manager.compare_instructions() {
                let left_output = execute_program_concrete(&left, &isa, &counterexample);
                let right_output = execute_program_concrete(&right, &isa, &counterexample);
                assert_ne!(
                    left_output, right_output,
                    "Z3 counterexample did not separate left={left:?} right={right:?} state={counterexample:?}"
                );
                checked_counterexamples += 1;
            }
        }

        assert!(
            checked_counterexamples > 0,
            "randomized Z3/concrete test should exercise at least one counterexample"
        );
    }

    fn random_decoded_sequence(instruction_names: &[&str], rng: &mut StdRng) -> Program {
        let len = rng.random_range(1..=4);
        let instructions = (0..len)
            .map(|_| {
                let idx = rng.random_range(0..instruction_names.len());
                decoded(instruction_names[idx])
            })
            .collect();
        Program::from_instructions(instructions)
    }
}
