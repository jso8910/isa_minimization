//! ISA-independent lowering of word logic and predicates into a small set
//! of primitives. A target supplies encodings and register allocation.
use std::{
    collections::{HashSet, VecDeque},
    sync::OnceLock,
};

pub const AND: u8 = 0b1000;
pub const OR: u8 = 0b1110;
pub const XOR: u8 = 0b0110;
pub const AND_NOT: u8 = 0b0100;

#[derive(Clone, Copy)]
pub enum Logic {
    Not(usize),
    And(usize, usize),
}

#[derive(Clone)]
pub struct LogicProgram {
    pub steps: Vec<(usize, Logic)>,
    pub result: usize,
}

/// Search register states over four truth-table bits. The two input
/// registers are read-only and the other two may be overwritten. Unit
/// costs make the first program found for each table shortest.
pub fn logic(table: u8) -> &'static LogicProgram {
    static PROGRAMS: OnceLock<[LogicProgram; 16]> = OnceLock::new();
    &PROGRAMS.get_or_init(|| {
        let start = [0b1100, 0b1010, 16, 16];
        let mut seen = HashSet::from([start]);
        let mut queue = VecDeque::from([(start, Vec::new())]);
        let mut result: [Option<LogicProgram>; 16] = std::array::from_fn(|_| None);
        let mut remaining = result.len();
        while let Some((state, steps)) = queue.pop_front() {
            for (slot, &value) in state.iter().enumerate().filter(|(_, v)| **v < 16) {
                if result[value as usize].is_none() {
                    result[value as usize] = Some(LogicProgram {
                        steps: steps.clone(),
                        result: slot,
                    });
                    remaining -= 1;
                }
            }
            if remaining == 0 {
                break;
            }
            for (a, &av) in state.iter().enumerate().filter(|(_, v)| **v < 16) {
                for (value, op) in std::iter::once((av ^ 15, Logic::Not(a))).chain(
                    state
                        .iter()
                        .enumerate()
                        .skip(a)
                        .filter(|(_, v)| **v < 16)
                        .map(|(b, &bv)| (av & bv, Logic::And(a, b))),
                ) {
                    for d in [2, 3] {
                        let mut next = state;
                        next[d] = value;
                        if seen.insert(next) {
                            let mut body = steps.clone();
                            body.push((d, op));
                            queue.push_back((next, body));
                        }
                    }
                }
            }
        }
        result.map(Option::unwrap)
    })[table as usize]
}

pub trait Additive {
    type Reg: Copy;

    fn complement(&mut self, dest: Self::Reg, value: Self::Reg);
    fn add(&mut self, dest: Self::Reg, a: Self::Reg, b: Self::Reg);
}

/// a - b = a + (~b + 1) modulo the word width. The scratch register
/// must be distinct from the operands and may alias the destination.
pub fn subtract<E: Additive>(
    e: &mut E,
    dest: E::Reg,
    a: E::Reg,
    b: E::Reg,
    tmp: E::Reg,
    increment: impl FnOnce(&mut E, E::Reg),
) {
    e.complement(tmp, b);
    increment(e, tmp);
    e.add(dest, a, tmp);
}

pub fn shift_left<E: Additive>(e: &mut E, dest: E::Reg, src: E::Reg, count: u32) {
    debug_assert!(count != 0);
    e.add(dest, src, src);
    for _ in 1..count {
        e.add(dest, dest, dest);
    }
}

/// Compile both exits of a truth table over [Z,C,N,V]. A test chooses a
/// flag that minimizes the total number of tests after both cofactors.
#[derive(Clone)]
pub enum Decision {
    Exit(bool),
    Test(usize, Box<Decision>, Box<Decision>),
}

pub fn condition(table: u16) -> Decision {
    fn build(table: u16, inputs: u16, available: u8) -> (usize, Decision) {
        if table & inputs == 0 {
            return (0, Decision::Exit(false));
        }
        if table & inputs == inputs {
            return (0, Decision::Exit(true));
        }
        (0..4)
            .filter(|i| available >> i & 1 != 0)
            .map(|flag| {
                let high = (0..16)
                    .filter(|value| value >> flag & 1 != 0)
                    .fold(0, |mask, v| mask | 1 << v);
                let next = available & !(1 << flag);
                let (low_cost, low) = build(table, inputs & !high, next);
                let (high_cost, high) = build(table, inputs & high, next);
                (
                    1 + low_cost + high_cost,
                    Decision::Test(flag, Box::new(low), Box::new(high)),
                )
            })
            .min_by_key(|(cost, _)| *cost)
            .unwrap()
    }
    build(table, u16::MAX, 15).1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthesizes_every_two_operand_boolean_function() {
        for table in 0..16 {
            let program = logic(table);
            let mut regs = [0b1100, 0b1010, 0, 0];
            for &(d, expr) in &program.steps {
                regs[d] = match expr {
                    Logic::Not(a) => 15 ^ regs[a],
                    Logic::And(a, b) => regs[a] & regs[b],
                };
            }
            assert_eq!(regs[program.result], table);
        }
    }
}
