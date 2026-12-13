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

    #[cfg(test)]
    fn bool(value: bool) -> Self {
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
    /// The `u128` is the concrete byte address produced by evaluating a memory
    /// address expression. The `u16` is the access width, in bits, from the
    /// corresponding memory read or write. Width is part of the key because the
    /// evaluator looks up exactly the value requested by `ReadMemory`; when
    /// callers need byte-level aliasing, they should lower wider accesses first.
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
mod concrete {
    use super::*;
    use crate::instruction_semantics::*;
    fn sign_bit(width: u16) -> u128 {
        1u128 << (width - 1)
    }

    fn sign_extend_to_u128(value: u128, width: u16) -> u128 {
        let value = value & bit_mask(width);
        if value & sign_bit(width) == 0 {
            value
        } else {
            value | !bit_mask(width)
        }
    }

    fn signed_value(value: u128, width: u16) -> i128 {
        sign_extend_to_u128(value, width) as i128
    }

    fn same_width(lhs: BitWord, rhs: BitWord) -> Option<u16> {
        (lhs.width == rhs.width).then_some(lhs.width)
    }

    fn bool_word(value: bool) -> BitWord {
        BitWord::bool(value)
    }

    pub fn evaluate_expr(expr: &Expr, state: &MachineState) -> Option<BitWord> {
        match expr {
            Expr::Const { value, width } => Some(BitWord::new(*value, *width)),
            Expr::Operand(OperandRef::RegisterField(RegisterRef::Fixed {
                register,
                identifier_width,
            })) => Some(BitWord::new(register.0 as u128, *identifier_width)),
            Expr::Operand(_) | Expr::DerivedValue(_) => None,
            Expr::ReadRegister { register, width } => {
                let register = evaluate_expr(register, state)?;
                let value = state.registers.get(&register.value)?;
                (value.width == *width).then_some(*value)
            }
            Expr::ReadMemory { address, width } => {
                let address = evaluate_expr(address, state)?;
                read_concrete_memory(state, address, *width)
            }
            Expr::Add(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value.wrapping_add(rhs.value), width))
            }
            Expr::Sub(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value.wrapping_sub(rhs.value), width))
            }
            Expr::Mul(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value.wrapping_mul(rhs.value), width))
            }
            Expr::And(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value & rhs.value, width))
            }
            Expr::Or(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value | rhs.value, width))
            }
            Expr::Xor(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(BitWord::new(lhs.value ^ rhs.value, width))
            }
            Expr::Not(value) => {
                let value = evaluate_expr(value, state)?;
                Some(BitWord::new(!value.value, value.width))
            }
            Expr::ShiftLeft(value, amount) => {
                let value = evaluate_expr(value, state)?;
                let amount = evaluate_expr(amount, state)?;
                let width = same_width(value, amount)?;
                let shifted = if amount.value >= width as u128 {
                    0
                } else {
                    value.value << amount.value as u32
                };
                Some(BitWord::new(shifted, width))
            }
            Expr::LogicalShiftRight(value, amount) => {
                let value = evaluate_expr(value, state)?;
                let amount = evaluate_expr(amount, state)?;
                let width = same_width(value, amount)?;
                let shifted = if amount.value >= width as u128 {
                    0
                } else {
                    value.value >> amount.value as u32
                };
                Some(BitWord::new(shifted, width))
            }
            Expr::ArithmeticShiftRight(value, amount) => {
                let value = evaluate_expr(value, state)?;
                let amount = evaluate_expr(amount, state)?;
                let width = same_width(value, amount)?;
                let shifted = if amount.value >= width as u128 {
                    if value.value & sign_bit(width) == 0 {
                        0
                    } else {
                        bit_mask(width)
                    }
                } else {
                    (sign_extend_to_u128(value.value, width) as i128 >> amount.value as u32) as u128
                };
                Some(BitWord::new(shifted, width))
            }
            Expr::RotateRight(value, amount) => {
                let value = evaluate_expr(value, state)?;
                let amount = evaluate_expr(amount, state)?;
                let width = same_width(value, amount)?;
                let shift = (amount.value % width as u128) as u32;
                let rotated = if shift == 0 {
                    value.value
                } else {
                    (value.value >> shift) | (value.value << (width as u32 - shift))
                };
                Some(BitWord::new(rotated, width))
            }
            Expr::Equal(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                same_width(lhs, rhs)?;
                Some(bool_word(lhs.value == rhs.value))
            }
            Expr::UnsignedLessThan(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                same_width(lhs, rhs)?;
                Some(bool_word(lhs.value < rhs.value))
            }
            Expr::SignedLessThan(lhs, rhs) => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let width = same_width(lhs, rhs)?;
                Some(bool_word(
                    signed_value(lhs.value, width) < signed_value(rhs.value, width),
                ))
            }
            Expr::Extract { value, high, low } => {
                let value = evaluate_expr(value, state)?;
                if high < low || *high >= value.width {
                    return None;
                }
                let width = high - low + 1;
                Some(BitWord::new(value.value >> *low as u32, width))
            }
            Expr::Concat(values) => {
                let mut width = 0u16;
                let mut result = 0u128;
                for value in values {
                    let value = evaluate_expr(value, state)?;
                    width = width.checked_add(value.width)?;
                    if width > 128 {
                        return None;
                    }
                    result = (result << value.width as u32) | value.value;
                }
                Some(BitWord::new(result, width))
            }
            Expr::ZeroExtend { value, to_width } => {
                let value = evaluate_expr(value, state)?;
                (value.width <= *to_width).then_some(BitWord::new(value.value, *to_width))
            }
            Expr::SignExtend { value, to_width } => {
                let value = evaluate_expr(value, state)?;
                if value.width > *to_width {
                    return None;
                }
                Some(BitWord::new(
                    sign_extend_to_u128(value.value, value.width),
                    *to_width,
                ))
            }
            Expr::CountOnes(value) => {
                let value = evaluate_expr(value, state)?;
                Some(BitWord::new(
                    (value.value & bit_mask(value.width)).count_ones() as u128,
                    value.width,
                ))
            }
            Expr::AddCarryOut {
                lhs,
                rhs,
                carry_in,
                width,
            } => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let carry_in = evaluate_expr(carry_in, state)?;
                if lhs.width != *width || rhs.width != *width || carry_in.width != 1 {
                    return None;
                }
                let carry = if *width == 128 {
                    let (sum, carry1) = lhs.value.overflowing_add(rhs.value);
                    let (_, carry2) = sum.overflowing_add(carry_in.value & 1);
                    carry1 || carry2
                } else {
                    (lhs.value & bit_mask(*width))
                        + (rhs.value & bit_mask(*width))
                        + (carry_in.value & 1)
                        > bit_mask(*width)
                };
                Some(bool_word(carry))
            }
            Expr::AddOverflow {
                lhs,
                rhs,
                carry_in,
                width,
            } => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let carry_in = evaluate_expr(carry_in, state)?;
                if lhs.width != *width || rhs.width != *width || carry_in.width != 1 {
                    return None;
                }
                let result = lhs
                    .value
                    .wrapping_add(rhs.value)
                    .wrapping_add(carry_in.value & 1)
                    & bit_mask(*width);
                Some(bool_word(
                    (!(lhs.value ^ rhs.value) & (lhs.value ^ result) & sign_bit(*width)) != 0,
                ))
            }
            Expr::SubCarryOut {
                lhs,
                rhs,
                borrow_in,
                width,
            } => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let borrow_in = evaluate_expr(borrow_in, state)?;
                if lhs.width != *width || rhs.width != *width || borrow_in.width != 1 {
                    return None;
                }
                let lhs = lhs.value & bit_mask(*width);
                let rhs = rhs.value & bit_mask(*width);
                let (diff, borrow1) = lhs.overflowing_sub(rhs);
                let (_, borrow2) = diff.overflowing_sub(borrow_in.value & 1);
                Some(bool_word(!(borrow1 || borrow2)))
            }
            Expr::SubOverflow {
                lhs,
                rhs,
                borrow_in,
                width,
            } => {
                let lhs = evaluate_expr(lhs, state)?;
                let rhs = evaluate_expr(rhs, state)?;
                let borrow_in = evaluate_expr(borrow_in, state)?;
                if lhs.width != *width || rhs.width != *width || borrow_in.width != 1 {
                    return None;
                }
                let result = lhs
                    .value
                    .wrapping_sub(rhs.value)
                    .wrapping_sub(borrow_in.value & 1)
                    & bit_mask(*width);
                Some(bool_word(
                    ((lhs.value ^ rhs.value) & (lhs.value ^ result) & sign_bit(*width)) != 0,
                ))
            }
            Expr::Select {
                condition,
                when_true,
                when_false,
            } => {
                let condition = evaluate_expr(condition, state)?;
                let when_true = evaluate_expr(when_true, state)?;
                let when_false = evaluate_expr(when_false, state)?;
                if condition.width != 1 || when_true.width != when_false.width {
                    return None;
                }
                Some(if condition.value & 1 != 0 {
                    when_true
                } else {
                    when_false
                })
            }
        }
    }

    fn read_concrete_memory(state: &MachineState, address: BitWord, width: u16) -> Option<BitWord> {
        if let Some(value) = state.memory.get(&(address.value, width)) {
            return Some(*value);
        }
        if width == 8 || width % 8 != 0 {
            return None;
        }

        let mut value = 0u128;
        for byte_index in 0..(width / 8) {
            let byte_address = (address.value + u128::from(byte_index)) & bit_mask(address.width);
            let byte = state.memory.get(&(byte_address, 8))?;
            if byte.width != 8 {
                return None;
            }
            value |= (byte.value & 0xff) << u32::from(byte_index * 8);
        }
        Some(BitWord::new(value, width))
    }

    pub fn execute_program_concrete(
        instructions: &Program,
        isa: &ISA,
        state: &MachineState,
    ) -> MachineState {
        ConcreteProgram::from_program(instructions, isa).execute(state)
    }

    #[derive(Clone, Debug)]
    pub struct ConcreteProgram {
        instructions: Vec<Vec<Effect>>,
    }

    impl ConcreteProgram {
        pub fn from_program(instructions: &Program, isa: &ISA) -> Self {
            Self {
                instructions: instructions
                    .iter_instructions()
                    .map(|instruction| {
                        instruction_effects(instruction, isa)
                            .iter()
                            .cloned()
                            .map(|effect| {
                                collapse_effect_for_concrete_execution(effect, instruction)
                            })
                            .collect()
                    })
                    .collect(),
            }
        }

        pub fn execute(&self, state: &MachineState) -> MachineState {
            let mut current_state = state.clone();

            for instruction_effects in &self.instructions {
                let mut register_writes = Vec::new();
                let mut memory_writes = Vec::new();

                for effect in instruction_effects.iter() {
                    match effect {
                        Effect::WriteRegister {
                            guard,
                            register,
                            value,
                        } => {
                            if evaluate_expr(&guard, &current_state)
                                .is_none_or(|guard| guard.value == 0)
                            {
                                continue;
                            }

                            if let (Some(register), Some(value)) = (
                                evaluate_expr(&register, &current_state),
                                evaluate_expr(&value, &current_state),
                            ) {
                                register_writes.push((register.value, value));
                            }
                        }
                        Effect::WriteMemory {
                            guard,
                            address,
                            value,
                            width,
                        } => {
                            if evaluate_expr(&guard, &current_state)
                                .is_none_or(|guard| guard.value == 0)
                            {
                                continue;
                            }

                            if let (Some(address), Some(value)) = (
                                evaluate_expr(&address, &current_state),
                                evaluate_expr(&value, &current_state),
                            ) {
                                collect_concrete_memory_writes(
                                    &mut memory_writes,
                                    address,
                                    value,
                                    *width,
                                );
                            }
                        }
                    }
                }

                for (register, value) in register_writes {
                    current_state.registers.insert(register, value);
                }
                for (key, value) in memory_writes {
                    current_state.memory.insert(key, value);
                }
            }

            current_state
        }
    }

    fn collapse_effect_for_concrete_execution(
        effect: Effect,
        instruction: &DecodedInstruction,
    ) -> Effect {
        match effect {
            Effect::WriteRegister {
                guard,
                register,
                value,
            } => Effect::WriteRegister {
                guard: guard.collapse(instruction),
                register: register.collapse(instruction),
                value: value.collapse(instruction),
            },
            Effect::WriteMemory {
                guard,
                address,
                value,
                width,
            } => Effect::WriteMemory {
                guard: guard.collapse(instruction),
                address: address.collapse(instruction),
                value: value.collapse(instruction),
                width,
            },
        }
    }

    fn collect_concrete_memory_writes(
        writes: &mut Vec<((u128, u16), BitWord)>,
        address: BitWord,
        value: BitWord,
        width: u16,
    ) {
        if width == 8 {
            writes.push(((address.value, 8), BitWord::new(value.value, 8)));
            return;
        }

        assert_eq!(width % 8, 0, "Memory write width must be byte-aligned");
        for byte_index in 0..(width / 8) {
            let byte_address = (address.value + u128::from(byte_index)) & bit_mask(address.width);
            let byte_value = (value.value >> u32::from(byte_index * 8)) & 0xff;
            writes.push(((byte_address, 8), BitWord::new(byte_value, 8)));
        }
    }
}
#[cfg(test)]
mod tests {
    use super::concrete::execute_program_concrete;
    use super::*;
    use crate::{
        instruction_semantics::*,
        isa_specification::{Instruction, InstructionForm, StackPointer},
    };
    use rand::{RngExt, SeedableRng, rngs::StdRng};

    fn decoded(name: &str) -> DecodedInstruction {
        DecodedInstruction {
            name: name.to_owned(),
            form: InstructionForm::new(format!("{name}_form")),
            bits: Vec::new(),
            fields: Vec::new(),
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
