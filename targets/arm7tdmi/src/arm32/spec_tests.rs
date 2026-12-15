//! Cross-checks the ARM-state specification (`definitions.rs`), run by the
//! strict evaluator, against the reference interpreter (`arm.rs`) and the
//! encoding policy `isa/arm.json`, for the testbench and supervisor core
//! profiles (`core_profile.rs`).
//!
//! Every remaining difference is an [`Outcome`] or a named decode gap,
//! asserted per instruction and printed with
//! `cargo test -p tailor-arm7tdmi spec_tests -- --nocapture`. docs/porting.md
//! ("ARM7TDMI specification") lists them.
use std::cell::Cell;
use std::collections::BTreeMap;

use rand::{RngExt, SeedableRng, rngs::StdRng};
use tailor_core::evaluator::{
    EvalError, Fault, PcConvention, PreparedInstruction, ReadState, State,
};
use tailor_core::semantic_matching::BitWord;

use super::arm::{Cpu, Flags, condition_table};
use super::core_profile::{
    BANKED, CONTROL, CONTROL_IDENTIFIER_BASE, MODE_SVC, MODE_SYS, MODE_UND, MODE_USR, Profile,
    SPSR_SVC, SPSR_UND, Supervisor, VECTOR_SWI, VECTOR_UNDEFINED, core_definition, core_isa,
    undefined_word,
};
use super::definitions::{decode_word, isa};
use super::derived_effects_tests::{bits, word_of};
use crate::isa_specification::ISA;

/// RAM visible to both executions. It is above the interpreter's 0x8000
/// floor and below `EXTRA`.
const WINDOW: u32 = 0x9000;
const WINDOW_BYTES: u32 = 256;

/// Evaluator state: R0-R15 (R15 holds the instruction address), NZCV, the
/// supervisor control registers and the RAM window.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Arm {
    regs: [u32; 16],
    flags: [bool; 4],
    /// Present only in the supervisor profile.
    ctl: Option<[u32; 9]>,
    window: Vec<u8>,
    /// When set, every address is mapped, reads return zero and the lowest
    /// address accessed is recorded. Used to place memory operands.
    probe: Option<Cell<u128>>,
}

impl Arm {
    fn byte(&self, address: u128) -> Result<usize, Fault> {
        if let Some(low) = &self.probe {
            low.set(low.get().min(address));
            return Ok(0);
        }
        let offset = address.wrapping_sub(WINDOW.into());
        (offset < WINDOW_BYTES.into())
            .then_some(offset as usize)
            .ok_or(Fault::Unmapped)
    }

    fn control(&self, selector: BitWord) -> Option<usize> {
        let index = selector.value.checked_sub(CONTROL_IDENTIFIER_BASE.into())? as usize;
        (selector.width == 5 && self.ctl.is_some() && index < 9).then_some(index)
    }
}

fn control_width(index: usize) -> u16 {
    if index == CONTROL { 8 } else { 32 }
}

impl ReadState for Arm {
    fn read_register(&self, selector: BitWord) -> Result<BitWord, Fault> {
        if let Some(i) = self.control(selector) {
            return Ok(BitWord::new(self.ctl.unwrap()[i].into(), control_width(i)));
        }
        match (selector.width, selector.value) {
            (4, r) => Ok(BitWord::new(self.regs[r as usize].into(), 32)),
            (5, f @ 16..=19) => Ok(BitWord::new(self.flags[f as usize - 16].into(), 1)),
            _ => Err(Fault::Unmapped),
        }
    }
    fn register_width(&self, selector: BitWord) -> Result<u16, Fault> {
        if let Some(i) = self.control(selector) {
            return Ok(control_width(i));
        }
        match (selector.width, selector.value) {
            (4, _) => Ok(32),
            (5, 16..=19) => Ok(1),
            _ => Err(Fault::Unmapped),
        }
    }
    fn read_byte(&self, address: u128) -> Result<u8, Fault> {
        let i = self.byte(address)?;
        Ok(if self.probe.is_some() {
            0
        } else {
            self.window[i]
        })
    }
    fn check_store(&self, address: u128) -> Result<(), Fault> {
        self.byte(address).map(|_| ())
    }
}

impl State for Arm {
    fn write_register(&mut self, selector: BitWord, value: BitWord) {
        if let Some(i) = self.control(selector) {
            self.ctl.as_mut().unwrap()[i] = value.value as u32;
            return;
        }
        match (selector.width, selector.value) {
            (4, r) => self.regs[r as usize] = value.value as u32,
            (5, f @ 16..=19) => self.flags[f as usize - 16] = value.value != 0,
            _ => panic!("unknown register {selector:?}"),
        }
    }
    fn write_byte(&mut self, address: u128, value: u8) {
        if self.probe.is_none() {
            let i = self.byte(address).expect("checked store");
            self.window[i] = value;
        }
    }
}

/// Register values at the edges of shifts (0, 1, 31, 32, 33, 255, 256),
/// arithmetic (carry and overflow) and sign.
const EDGES: [u32; 13] = [
    0,
    1,
    2,
    31,
    32,
    33,
    0xff,
    0x100,
    0x7fff_ffff,
    0x8000_0000,
    0x8000_0001,
    0xffff_fffe,
    0xffff_ffff,
];

fn pick(rng: &mut StdRng) -> u32 {
    if rng.random::<bool>() {
        EDGES[rng.random_range(0..EDGES.len())]
    } else {
        rng.random()
    }
}

/// How the two executions of one word compared.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Outcome {
    Same,
    /// A PC write whose bits 1:0 are not zero. The interpreter clears them,
    /// as ARM state ignores them; the specification writes the value as is.
    PcLowBits,
    /// BX to an odd address: the interpreter stops (Thumb is not
    /// supported); the specification writes the odd PC.
    ThumbTarget,
    /// MUL or MULL with a destination of R15, which the manual forbids. The
    /// specification writes the PC; the interpreter's R15 write is lost.
    MultiplyToPc,
    /// MULL with RdHi = RdLo, which the manual forbids. The specification
    /// writes one register twice, which the evaluator rejects.
    MultiplySameDestinations,
}

/// One execution: the word, the instruction address and the state.
struct Case {
    word: u32,
    pc: u32,
    regs: [u32; 16],
    flags: [bool; 4],
    ctl: Option<[u32; 9]>,
    window: Vec<u8>,
}

/// The decoded word ready to evaluate, or the undefined-instruction trap of
/// the supervisor profile.
fn prepare(isa: &ISA, profile: Profile, word: u32) -> PreparedInstruction {
    match decode_word(isa, word) {
        Some(decoded) => PreparedInstruction::new(&decoded, isa),
        None => {
            assert!(
                profile == Profile::Supervisor && undefined_word(word),
                "{word:08x} does not decode"
            );
            let definition = core_definition(profile);
            let trap = definition.trap("undefined").unwrap();
            let decoded = trap.decode(&bits(word)).unwrap();
            PreparedInstruction::new(&decoded, &trap.evaluation_isa(isa))
        }
    }
    .expect("well-formed definition")
}

/// Runs the case on both executions, panics on any difference that is not
/// an [`Outcome`], and returns the specification's final state.
fn compare(isa: &ISA, profile: Profile, case: &Case) -> (Outcome, Arm) {
    let Case {
        word,
        pc,
        regs,
        flags,
        ctl,
        ref window,
    } = *case;
    let prepared = prepare(isa, profile, word);
    let mut spec = Arm {
        regs,
        flags,
        ctl,
        window: window.clone(),
        probe: None,
    };
    spec.regs[15] = pc;
    let spec_result = PcConvention::ARM.step(&prepared, &mut spec);

    let mut mem = vec![0u8; (WINDOW + WINDOW_BYTES) as usize];
    mem[WINDOW as usize..].copy_from_slice(window);
    let mut cpu = Cpu {
        r: regs,
        f: Flags {
            n: flags[0],
            z: flags[1],
            c: flags[2],
            v: flags[3],
        },
        mem,
        status: None,
        output: vec![],
        core: ctl.map(|ctl| Supervisor { ctl }),
    };
    let native = cpu.step(word, pc);
    let at = format!("{word:08x} pc {pc:08x} regs {regs:08x?} flags {flags:?} ctl {ctl:08x?}");
    let multiply = word & 0x0f00_00f0 == 0x90;
    let next = match (spec_result, native) {
        (Err(EvalError::ConflictingRegisterWrite { .. }), Ok(_))
            if word & 0x0f80_00f0 == 0x0080_0090 && word >> 16 & 15 == word >> 12 & 15 =>
        {
            return (Outcome::MultiplySameDestinations, spec);
        }
        (Ok(Some(target)), Err(error)) if error.to_string().starts_with("Thumb jump") => {
            assert_eq!(target & 1, 1, "{at}");
            return (Outcome::ThumbTarget, spec);
        }
        (Ok(_), Ok(next)) => next,
        (spec, native) => panic!("{at}: spec {spec:?} native {native:?}"),
    };
    assert_eq!(spec.regs[..15], cpu.r[..15], "{at}: registers");
    assert_eq!(
        spec.flags,
        [cpu.f.n, cpu.f.z, cpu.f.c, cpu.f.v],
        "{at}: flags"
    );
    assert_eq!(spec.ctl, cpu.core.map(|c| c.ctl), "{at}: control registers");
    assert_eq!(spec.window, cpu.mem[WINDOW as usize..], "{at}: memory");
    assert!(cpu.output.is_empty() && cpu.status.is_none());
    let outcome = if spec.regs[15] == next {
        Outcome::Same
    } else if multiply && next == pc.wrapping_add(4) {
        Outcome::MultiplyToPc
    } else {
        assert_eq!(spec.regs[15] & !3, next, "{at}: next pc");
        Outcome::PcLowBits
    };
    (outcome, spec)
}

/// Moves the base register (or the PC for PC-relative words) so that every
/// access of the word lands inside the window. False if that is impossible,
/// e.g. when the offset register is also the base.
fn place(isa: &ISA, profile: Profile, rng: &mut StdRng, case: &mut Case) -> bool {
    let prepared = prepare(isa, profile, case.word);
    let lowest = |case: &Case| {
        let mut probe = Arm {
            regs: case.regs,
            flags: case.flags,
            ctl: case.ctl,
            window: vec![],
            probe: Some(Cell::new(u128::MAX)),
        };
        probe.regs[15] = case.pc;
        PcConvention::ARM.step(&prepared, &mut probe).ok();
        probe.probe.unwrap().get()
    };
    let low = lowest(case);
    if low == u128::MAX {
        return true;
    }
    // Blocks reach 64 bytes either side of the base; keep bits 1:0.
    let target = WINDOW + 96 + rng.random_range(0..8u32) * 4;
    let delta = target.wrapping_sub(low as u32 & !3);
    let rn = (case.word >> 16 & 15) as usize;
    if rn == 15 {
        case.pc = case.pc.wrapping_add(delta);
    } else {
        case.regs[rn] = case.regs[rn].wrapping_add(delta);
    }
    (u128::from(WINDOW)..u128::from(WINDOW + 128)).contains(&lowest(case))
}

fn random_case(rng: &mut StdRng, word: u32) -> Case {
    Case {
        word,
        pc: rng.random::<u32>() & !3,
        regs: std::array::from_fn(|_| pick(rng)),
        flags: rng.random(),
        ctl: None,
        window: (0..WINDOW_BYTES).map(|_| rng.random()).collect(),
    }
}

/// Outcomes each instruction may show besides `Same`.
fn allowed(instruction: &str, outcome: Outcome) -> bool {
    match outcome {
        Outcome::Same => true,
        Outcome::PcLowBits => {
            instruction.starts_with("branch_ops_") && instruction != "branch_ops_b"
        }
        Outcome::ThumbTarget => instruction == "branch_ops_bx",
        Outcome::MultiplyToPc => instruction.starts_with("multiply_ops_"),
        Outcome::MultiplySameDestinations => instruction == "multiply_ops_mull",
    }
}

/// Every form of every instruction from random states: all condition codes
/// and flag values, edge operands (shift amounts 0, 32 and above) and memory
/// operands placed in the window.
#[test]
fn evaluator_matches_interpreter() {
    let isa = isa();
    let mut rng = StdRng::seed_from_u64(11);
    let mut seen = BTreeMap::<(String, Outcome), usize>::new();
    let mut skipped = 0;
    let mut cases = 0;
    for instruction in &isa.instructions {
        for form in &instruction.forms {
            for _ in 0..100 {
                let word = word_of(form, &mut rng);
                let mut case = random_case(&mut rng, word);
                if !place(&isa, Profile::Testbench, &mut rng, &mut case) {
                    skipped += 1;
                    continue;
                }
                let (outcome, _) = compare(&isa, Profile::Testbench, &case);
                assert!(
                    allowed(&instruction.name, outcome),
                    "{} {:08x}: {outcome:?}",
                    instruction.name,
                    case.word
                );
                *seen.entry((instruction.name.clone(), outcome)).or_default() += 1;
                cases += 1;
            }
        }
    }
    assert!(skipped * 20 < cases, "{skipped} of {cases} cases unplaced");
    println!("{cases} cases, {skipped} unplaced; outcomes {seen:#?}");
}

/// Runs one word at PC 0x8000 and requires both executions to agree
/// exactly. The window holds bytes 0, 1, 2, ...
fn agree(word: u32, regs: [u32; 16], flags: [bool; 4]) -> Arm {
    let case = Case {
        word,
        pc: 0x8000,
        regs,
        flags,
        ctl: None,
        window: (0..WINDOW_BYTES).map(|b| b as u8).collect(),
    };
    let (outcome, spec) = compare(&isa(), Profile::Testbench, &case);
    assert_eq!(outcome, Outcome::Same, "{word:08x}");
    spec
}

fn regs(pairs: &[(usize, u32)]) -> [u32; 16] {
    let mut regs = [0x40; 16];
    for &(r, v) in pairs {
        regs[r] = v;
    }
    regs
}

fn word_at(state: &Arm, offset: usize) -> u32 {
    u32::from_le_bytes(state.window[offset..offset + 4].try_into().unwrap())
}

/// All 16 condition codes against all 16 NZCV values on MOV r0, #1.
#[test]
fn condition_codes() {
    for cond in 0..16u32 {
        let word = cond << 28 | 0x03a0_0001;
        for nzcv in 0..16u32 {
            // `condition_table` bits: Z = 1, C = 2, N = 4, V = 8.
            let flags = [nzcv & 4 != 0, nzcv & 1 != 0, nzcv & 2 != 0, nzcv & 8 != 0];
            let passes = condition_table(cond) >> nzcv & 1 != 0;
            if cond == 15 {
                // NV: never executed by the interpreter; the specification
                // and the policy reject it (a decode gap).
                assert!(decode_word(&isa(), word).is_none() && !passes);
                continue;
            }
            let state = agree(word, regs(&[(0, 7)]), flags);
            assert_eq!(state.regs[0], if passes { 1 } else { 7 }, "{word:08x}");
        }
    }
}

/// Register-specified shifts by 0, 1, 31, 32, 33, 255 and 256 (only the low
/// byte of Rs counts) for every shift type, immediate shifts including the
/// zero encodings (LSL #0, LSR #32, ASR #32, RRX), with the carry-out in C.
#[test]
fn shift_edges() {
    for shift_type in 0..4u32 {
        for amount in [0u32, 1, 31, 32, 33, 255, 256] {
            for value in [0x8000_0001u32, 0x7fff_fffe, 0xffff_ffff] {
                for carry in [false, true] {
                    // MOVS r0, r1, <type> r2
                    let word = 0xe1b0_0211 | shift_type << 5;
                    let state = (1, value);
                    agree(
                        word,
                        regs(&[state, (2, amount)]),
                        [false, false, carry, false],
                    );
                }
            }
        }
        for imm in [0u32, 1, 31] {
            for carry in [false, true] {
                // MOVS r0, r1, <type> #imm
                let word = 0xe1b0_0001 | shift_type << 5 | imm << 7;
                agree(
                    word,
                    regs(&[(1, 0x8000_0001)]),
                    [false, false, carry, false],
                );
            }
        }
    }
    // MOVS r0, #0x80 ROR 2: C is bit 31 of the rotated value. With no
    // rotation, C is unchanged.
    let movs = |rotate: u32| 0xe3b0_0080 | rotate << 8;
    assert!(!agree(movs(1), regs(&[]), [false, false, true, false]).flags[2]);
    assert!(agree(movs(4), regs(&[]), [false; 4]).flags[2]);
    assert!(agree(movs(0), regs(&[]), [false, false, true, false]).flags[2]);
}

/// The manual's PC values: PC+8 normally, PC+12 for register-specified
/// shifts (Rn and Rm, 4.5.5) and for stored PCs (4.9.4, 4.11).
#[test]
fn pc_operands() {
    // ADD r0, pc, r1, LSL r2 and ADD r0, r1, pc, LSL r2
    let zero = regs(&[(1, 0), (2, 0)]);
    assert_eq!(agree(0xe08f_0211, zero, [false; 4]).regs[0], 0x800c);
    assert_eq!(agree(0xe081_021f, zero, [false; 4]).regs[0], 0x800c);
    // ADD r0, pc, r1 (immediate shift) reads PC+8.
    assert_eq!(agree(0xe08f_0001, zero, [false; 4]).regs[0], 0x8008);
    // STR pc, [r1] and STMIA r1, {pc} store PC+12.
    let base = regs(&[(1, WINDOW + 16)]);
    assert_eq!(word_at(&agree(0xe581_f000, base, [false; 4]), 16), 0x800c);
    assert_eq!(word_at(&agree(0xe881_8000, base, [false; 4]), 16), 0x800c);
}

/// Base write-back conflicts (manual 4.11.6 and 10.7).
#[test]
fn base_writeback() {
    let base = WINDOW + 32;
    let at = regs(&[(1, base)]);
    // LDMIA r1!, {r0, r1}: the loaded value wins over the written-back base.
    let state = agree(0xe8b1_0003, at, [false; 4]);
    assert_eq!(state.regs[1], word_at(&state, 36));
    // STMIA r1!, {r1, r2}: base first, so the original base is stored.
    let state = agree(0xe8a1_0006, at, [false; 4]);
    assert_eq!((word_at(&state, 32), state.regs[1]), (base, base + 8));
    // STMIA r1!, {r0, r1}: base second, so the written-back base is stored.
    let state = agree(0xe8a1_0003, at, [false; 4]);
    assert_eq!(word_at(&state, 36), base + 8);
    // STMDB r1!, {r0, r1}: the same in decrementing order.
    let state = agree(0xe921_0003, at, [false; 4]);
    assert_eq!(word_at(&state, 28), base - 8);
    // LDR r1, [r1, #4]! and LDR r1, [r1], #4: the loaded value wins.
    let state = agree(0xe5b1_1004, at, [false; 4]);
    assert_eq!(state.regs[1], word_at(&state, 36));
    let state = agree(0xe491_1004, at, [false; 4]);
    assert_eq!(state.regs[1], word_at(&state, 32));
    // LDRH r1, [r1, #2]!
    let state = agree(0xe1f1_10b2, at, [false; 4]);
    assert_eq!(state.regs[1], word_at(&state, 34) & 0xffff);
    // STR r1, [r1, #4]! stores the original base.
    let state = agree(0xe5a1_1004, at, [false; 4]);
    assert_eq!((word_at(&state, 36), state.regs[1]), (base, base + 4));
}

/// The testbench profile has no SPSR: an S-form write to the PC changes
/// only the PC. A PC value with bits 1:0 set is an `Outcome`.
#[test]
fn s_form_pc_write() {
    // MOVS pc, r1 and SUBS pc, lr, #4
    let state = agree(0xe1b0_f001, regs(&[(1, 0x9000)]), [true; 4]);
    assert_eq!((state.regs[15], state.flags), (0x9000, [true; 4]));
    let state = agree(0xe25e_f004, regs(&[(14, 0x9004)]), [false; 4]);
    assert_eq!((state.regs[15], state.flags), (0x9000, [false; 4]));
    let case = Case {
        word: 0xe1b0_f001,
        pc: 0x8000,
        regs: regs(&[(1, 0x9002)]),
        flags: [false; 4],
        ctl: None,
        window: vec![0; WINDOW_BYTES as usize],
    };
    let outcome = compare(&isa(), Profile::Testbench, &case).0;
    assert_eq!(outcome, Outcome::PcLowBits);
}

/// Why the specification rejects a word that the interpreter executes. All
/// are encodings the manual forbids, reserves or marks "should be zero";
/// the interpreter executes them in the obvious way.
fn interpreter_only(word: u32) -> Option<&'static str> {
    let class = word >> 25 & 7;
    let (rn, rd, rm) = (word >> 16 & 15, word >> 12 & 15, word & 15);
    let (pre, writeback) = (word >> 24 & 1, word >> 21 & 1);
    let opcode = word >> 21 & 15;
    let multiply_space = class == 0 && word & 0x90 == 0x90;
    let transfer = class == 2 || class == 3 || multiply_space && word >> 5 & 3 != 0;
    if word >> 28 == 15 {
        Some("condition NV (interpreter: never)")
    } else if class <= 1 && !multiply_space && (8..=11).contains(&opcode) && rd != 0 {
        Some("TST/TEQ/CMP/CMN with SBZ Rd != 0")
    } else if class <= 1 && !multiply_space && (opcode == 13 || opcode == 15) && rn != 0 {
        Some("MOV/MVN with SBZ Rn != 0")
    } else if transfer && rn == 15 && (pre == 0 || writeback == 1) {
        Some("LDR/STR/LDRH/STRH with Rn = PC and write-back")
    } else if class == 4 && rn == 15 {
        Some("LDM/STM with Rn = PC")
    } else if class == 4 && word & 0xffff == 0 {
        Some("LDM/STM with an empty list")
    } else if (class == 3 || multiply_space && word >> 22 & 1 == 0) && rm == 15 {
        Some("LDR/STR/LDRH/STRH register offset with Rm = PC")
    } else if multiply_space && word >> 22 & 1 == 0 && word >> 8 & 15 != 0 {
        Some("LDRH/STRH register offset with SBZ bits 11:8 != 0")
    } else if word & 0x0fb0_0ff0 == 0x0100_0090 && (rn == 15 || rd == 15 || rm == 15) {
        Some("SWP with R15")
    } else {
        None
    }
}

/// Why `isa/arm.json` and the specification disagree on a word. The
/// policy accepts some words the manual forbids (as the interpreter does)
/// and enforces one "should be zero" field the specification ignores.
fn policy_gap(word: u32, in_policy: bool) -> Option<String> {
    if in_policy {
        interpreter_only(word).map(|gap| format!("policy only: {gap}"))
    } else if word & 0x0fe0_00f0 == 0x90 && word >> 12 & 15 != 0 {
        Some("spec only: MUL with SBZ Rn != 0".to_owned())
    } else {
        None
    }
}

/// Whether the interpreter decodes `word` when its condition passes.
fn interpreter_accepts(word: u32) -> bool {
    let nzcv = condition_table(word >> 28).trailing_zeros();
    let mut cpu = Cpu {
        r: [WINDOW; 16],
        f: Flags {
            z: nzcv & 1 != 0,
            c: nzcv & 2 != 0,
            n: nzcv & 4 != 0,
            v: nzcv & 8 != 0,
        },
        // No memory: transfers fail with an access error, not a decode error.
        mem: vec![],
        status: None,
        output: vec![],
        core: None,
    };
    match cpu.step(word, 0x8000) {
        Err(e) => !e.to_string().starts_with("unsupported instruction"),
        Ok(_) => true,
    }
}

/// The three decoders (specification, `isa/arm.json` policy BDD and the
/// interpreter) agree on random words, words of every form and their
/// one-bit neighbours, except for the named gaps.
#[test]
fn decode_agreement() {
    let isa = isa();
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../isa/arm.json");
    let policy = crate::load_isa(std::path::Path::new(path)).unwrap();
    let mut rng = StdRng::seed_from_u64(13);
    let mut words: Vec<u32> = (0..40_000).map(|_| rng.random()).collect();
    for form in isa.instructions.iter().flat_map(|i| &i.forms) {
        for _ in 0..40 {
            let word = word_of(form, &mut rng);
            words.extend([word, word ^ 1 << rng.random_range(0..32)]);
        }
    }
    let mut gaps = BTreeMap::<String, usize>::new();
    for word in words {
        let spec = decode_word(&isa, word).is_some();
        let in_policy = policy.b.test(policy.base, word);
        let interpreter = interpreter_accepts(word);
        assert!(!spec || interpreter, "{word:08x}: spec only");
        if interpreter && !spec {
            let gap =
                interpreter_only(word).unwrap_or_else(|| panic!("{word:08x}: interpreter only"));
            *gaps.entry(format!("interpreter only: {gap}")).or_default() += 1;
        }
        if in_policy != spec {
            let gap = policy_gap(word, in_policy)
                .unwrap_or_else(|| panic!("{word:08x}: policy {in_policy}, spec {spec}"));
            *gaps.entry(gap).or_default() += 1;
        }
    }
    println!("decode gaps: {gaps:#?}");
}

/// Random supervisor-profile state: one of the four modelled modes with
/// random I/F bits, SPSRs holding modelled modes and random banked values.
fn supervisor_ctl(rng: &mut StdRng) -> [u32; 9] {
    let modes = [MODE_USR, MODE_SYS, MODE_SVC, MODE_UND];
    let mut mode = || modes[rng.random_range(0..4)] | rng.random::<u32>() & 0xc0;
    let mut ctl = [mode(), mode(), mode(), 0, 0, 0, 0, 0, 0];
    ctl[SPSR_SVC] |= rng.random::<u32>() & 0xf000_0000;
    ctl[SPSR_UND] |= rng.random::<u32>() & 0xf000_0000;
    for slot in &mut ctl[BANKED..] {
        *slot = pick(rng);
    }
    ctl
}

/// SWI, undefined words and S-form PC writes in the supervisor profile
/// agree between the core layer of the specification and the interpreter,
/// in every mode, and other words behave as in the testbench profile.
#[test]
fn supervisor_profile_matches_interpreter() {
    let isa = core_isa(Profile::Supervisor);
    let mut rng = StdRng::seed_from_u64(14);
    let forms: Vec<_> = isa.instructions.iter().flat_map(|i| &i.forms).collect();
    let restore: Vec<_> = isa
        .instructions
        .iter()
        .find(|i| i.name == "branch_ops_dproc")
        .unwrap()
        .forms
        .iter()
        .filter(|f| f.name.contains("s_"))
        .collect();
    let mut entered = BTreeMap::<u32, usize>::new();
    let mut restored = 0;
    for round in 0..2400 {
        let cond = rng.random_range(0..15u32) << 28;
        let word = match round % 4 {
            0 => cond | 0x0f00_0000 | rng.random::<u32>() & 0xff_ffff,
            1 => loop {
                let word = cond | rng.random::<u32>() & 0x0fff_ffff;
                if undefined_word(word) {
                    break word;
                }
            },
            2 => word_of(restore[rng.random_range(0..restore.len())], &mut rng),
            _ => word_of(forms[rng.random_range(0..forms.len())], &mut rng),
        };
        let mut case = random_case(&mut rng, word);
        let ctl = supervisor_ctl(&mut rng);
        case.ctl = Some(ctl);
        if !place(&isa, Profile::Supervisor, &mut rng, &mut case) {
            continue;
        }
        let (_, spec) = compare(&isa, Profile::Supervisor, &case);
        if matches!(spec.regs[15], VECTOR_SWI | VECTOR_UNDEFINED) && round % 4 < 2 {
            *entered.entry(spec.regs[15]).or_default() += 1;
        }
        if round % 4 == 2 && spec.ctl.unwrap()[CONTROL] != ctl[CONTROL] {
            restored += 1;
        }
    }
    assert!(
        entered.len() == 2 && entered.values().all(|&n| n > 200),
        "{entered:?}"
    );
    assert!(restored > 100, "{restored}");
    println!("trap entries {entered:?}, SPSR restores {restored}");
}

/// Hand-checked supervisor sequences: SWI from User mode banks R13/R14,
/// MOVS pc, lr returns and restores CPSR and the User bank, and a nested
/// undefined trap in Undefined mode keeps the bank.
#[test]
fn supervisor_swi_round_trip() {
    let isa = core_isa(Profile::Supervisor);
    let run = |word: u32, pc: u32, regs: [u32; 16], flags: [bool; 4], ctl: [u32; 9]| {
        let case = Case {
            word,
            pc,
            regs,
            flags,
            ctl: Some(ctl),
            window: vec![0; WINDOW_BYTES as usize],
        };
        let (outcome, state) = compare(&isa, Profile::Supervisor, &case);
        assert_eq!(outcome, Outcome::Same);
        (state.regs, state.flags, state.ctl.unwrap())
    };
    let mut ctl = [0; 9];
    ctl[CONTROL] = MODE_USR;
    ctl[BANKED + 2] = 0x5000; // R13_svc
    let user = regs(&[(13, 0x7000), (14, 0x1234)]);
    let nzcv = [true, false, true, false];
    // SWI #1
    let (r, _, ctl) = run(0xef00_0001, 0x8000, user, nzcv, ctl);
    assert_eq!((r[13], r[14], r[15]), (0x5000, 0x8004, VECTOR_SWI));
    assert_eq!(ctl[CONTROL], 0x80 | MODE_SVC);
    assert_eq!(ctl[SPSR_SVC], 0xa000_0000 | MODE_USR);
    assert_eq!((ctl[BANKED], ctl[BANKED + 1]), (0x7000, 0x1234));
    // MOVS pc, lr
    let (r, flags, ctl) = run(0xe1b0_f00e, VECTOR_SWI, r, [false; 4], ctl);
    assert_eq!((r[13], r[14], r[15]), (0x7000, 0x1234, 0x8004));
    assert_eq!((flags, ctl[CONTROL]), (nzcv, MODE_USR));
    // In User mode there is no SPSR: MOVS pc, lr leaves CPSR alone.
    let (_, flags, after) = run(0xe1b0_f00e, 0x8000, user, [false; 4], ctl);
    assert_eq!((flags, after), ([false; 4], ctl));
    // An undefined word in Undefined mode keeps the bank and nests.
    let mut ctl = [0; 9];
    ctl[CONTROL] = MODE_UND;
    let (r, _, ctl) = run(0xe600_0010, 0x8000, regs(&[(13, 0x6000)]), [false; 4], ctl);
    assert_eq!((r[13], r[14], r[15]), (0x6000, 0x8004, VECTOR_UNDEFINED));
    assert_eq!((ctl[SPSR_UND], ctl[CONTROL]), (MODE_UND, 0x80 | MODE_UND));
}

/// The testbench profile adds nothing: its ISA is the base specification,
/// in which SWI does not decode.
#[test]
fn testbench_profile_is_the_base_isa() {
    let testbench = core_definition(Profile::Testbench).apply(isa()).unwrap();
    assert_eq!(testbench.instructions, isa().instructions);
    assert_eq!(testbench.registers, isa().registers);
    assert!(decode_word(&isa(), 0xef00_0000).is_none());
    assert!(decode_word(&core_isa(Profile::Supervisor), 0xef00_0000).is_some());
}
