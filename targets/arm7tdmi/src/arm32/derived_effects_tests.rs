//! Compares the decode index with the linear scan, and the access sets derived
//! from the ARM definitions with the hand-written ones in `flow.rs`.
//!
//! This is a unit test module because `flow.rs` keeps its sets private to
//! `arm32`.
use std::collections::{BTreeMap, HashSet};

use rand::{RngExt, SeedableRng, rngs::StdRng};
use tailor_core::effect_analysis::{Accesses, KnownAccesses, analyze, analyze_effects};

use super::{
    definitions::{REG_C, REG_LR, REG_N, REG_PC, REG_V, REG_Z, decode_word, isa},
    flow::{ALL, Analysis, FLAGS, unconditional_effects},
};
use crate::{
    bit::Bit,
    isa_specification::{ArchitecturalRegister, ISA, InstructionForm},
};

const PC: u32 = 1 << REG_PC.0;
const LR: u32 = 1 << REG_LR.0;
const AL: u32 = 14 << 28;
const CARRY: u32 = 1 << REG_C.0;
/// NZCV as separate bits 16 to 19. `flow.rs` tracks them as one bit.
const NZCV: u32 = 1 << REG_N.0 | 1 << REG_Z.0 | CARRY | 1 << REG_V.0;

pub(super) fn bits(word: u32) -> [Bit; 32] {
    std::array::from_fn(|i| {
        if word >> (31 - i) & 1 != 0 {
            Bit::High
        } else {
            Bit::Low
        }
    })
}

/// A random encoding which satisfies every field predicate of `form`. Values
/// with all free bits equal are common, to reach special shifts and registers.
pub(super) fn word_of(form: &InstructionForm, rng: &mut StdRng) -> u32 {
    let mut word = 0;
    let mut start = 0;
    for field in &form.fields {
        let name = field.name.as_deref().unwrap_or("");
        let mut choices = form.constrain_variable_bits(&field.pattern, start, name);
        // The choices come from a HashSet. Sort them so the seed alone fixes
        // the words, and the set of differences found is reproducible.
        choices.sort_by_cached_key(|choice| format!("{choice:?}"));
        let fill = rng.random_range(0..6);
        for bit in &choices[rng.random_range(0..choices.len())].bits {
            let set = match bit {
                Bit::High => true,
                Bit::Low => false,
                _ if fill < 2 => fill == 1,
                _ => rng.random(),
            };
            word = word << 1 | u32::from(set);
        }
        start += field.width();
    }
    word
}

fn structured_words(isa: &ISA, per_form: usize, rng: &mut StdRng) -> Vec<u32> {
    let forms = isa.instructions.iter().flat_map(|i| &i.forms);
    forms
        .flat_map(|form| {
            (0..per_form)
                .map(|_| word_of(form, rng))
                .collect::<Vec<_>>()
        })
        .collect()
}

#[test]
fn indexed_decode_matches_linear_scan() {
    let isa = isa();
    let index = isa.decode_index();
    let mut rng = StdRng::seed_from_u64(8);
    let structured = structured_words(&isa, 40, &mut rng);
    let mut words: Vec<u32> = (0..20_000).map(|_| rng.random()).collect();
    words.extend([0, u32::MAX, 0xe1a0_0000, 0xe12f_ff1e, 0xe800_0000]);
    for &word in &structured {
        // A single changed bit crosses between neighboring forms and gaps.
        words.extend([word, word ^ 1 << rng.random_range(0..32)]);
    }
    let mut reached = HashSet::new();
    let mut rejected = 0;
    for word in words {
        let linear = decode_word(&isa, word);
        assert_eq!(index.decode(&bits(word)), linear, "{word:08x}");
        match linear {
            Some(decoded) => _ = reached.insert((decoded.name, decoded.form.name)),
            None => rejected += 1,
        }
    }
    let forms: usize = isa.instructions.iter().map(|i| i.forms.len()).sum();
    assert_eq!(reached.len(), forms, "every form must be exercised");
    assert!(rejected > 1_000);

    // Queries with variable bits take a separate path through the index.
    for word in structured.iter().step_by(7) {
        let mut query = bits(*word);
        query[rng.random_range(0..32)] = Bit::Var;
        assert_eq!(index.decode(&query), isa.decode(&query), "{query:?}");
    }
}

fn mask(registers: &HashSet<ArchitecturalRegister>) -> u32 {
    registers.iter().fold(0, |m, r| m | 1 << r.identifier)
}

/// Join the NZCV bits into the single bit used by `flow.rs`. A group read needs
/// any flag, but a group overwrite needs all four.
fn group(set: u32, needed: u32) -> u32 {
    set & 0xffff | if needed != 0 { FLAGS } else { 0 }
}

fn derived(isa: &ISA, word: u32) -> KnownAccesses {
    let decoded = decode_word(isa, word).unwrap();
    match analyze(isa, &decoded) {
        Accesses::Known(known) => known,
        Accesses::Unknown(reason) => panic!("{word:08x}: {reason:?}"),
    }
}

/// `flow.rs` sets for any condition. Only the unconditional ones are visible
/// here, so check the rule for predicated words against its liveness result.
fn handwritten(word: u32) -> (u32, u32) {
    let (reads, kills) = unconditional_effects(word & 0x0fff_ffff | AL);
    if word >> 28 == 14 {
        return (reads, kills);
    }
    if word >> 25 & 7 != 5 && kills & PC == 0 {
        // The loop after the word needs no registers, so exactly the word's
        // reads are live before it.
        let code = [(0, 0xe1a0_0000), (4, word), (8, 0xeaff_fffe)];
        assert_eq!(Analysis::new(&code).live_out[0], reads | FLAGS);
        // Unknown code after the word needs everything, which the word does
        // not kill.
        assert_eq!(Analysis::new(&code[..2]).live_out[0], ALL);
    }
    (reads | FLAGS, 0)
}

/// Every difference between the hand-written and derived sets has one of the
/// causes below. An unexplained difference fails the test, and so does a cause
/// which no longer occurs.
#[test]
fn derived_accesses_explain_every_difference_from_flow() {
    let isa = isa();
    let mut rng = StdRng::seed_from_u64(16);
    let mut causes: BTreeMap<&str, usize> = BTreeMap::new();
    let words = structured_words(&isa, 60, &mut rng);
    for word in words {
        let bit = |n: u32| word >> n & 1 != 0;
        let reg = |n: u32| 1u32 << (word >> n & 15);
        let decoded = decode_word(&isa, word).unwrap();
        let known = derived(&isa, word);
        let reads = mask(&known.registers_read);
        let writes = mask(&known.registers_definitely_written);
        let (flow_reads, flow_kills) = handwritten(word);

        let name = decoded.name.as_str();
        let predicated = word >> 28 != 14;
        let branch = name == "branch_ops_b";
        let dproc = decoded.field_value("data_proc_opcode").is_some();
        let opcode = word >> 21 & 15;
        let logical = dproc && !matches!(opcode, 2..=7 | 10 | 11);
        let shift_by_immediate = decoded.form.name.ends_with("_register_immediate_shift")
            || decoded.form.name.starts_with("register_offset") && bit(26);
        // Immediate LSR #0 encodes LSR #32, whose result is always zero.
        let lsr_32 = shift_by_immediate && word >> 4 & 0xff == 2;
        let zero_operand = dproc && (lsr_32 || bit(25) && word & 0xff == 0);
        let sets_flags = dproc && bit(20) && reg(12) != PC;

        let mut note = |cause| *causes.entry(cause).or_default() += 1;

        // Reads in flow.rs only. These make flow.rs conservative.
        let extra = flow_reads & !group(reads, reads & NZCV);
        let mut explained = 0;
        if lsr_32 && extra & reg(0) != 0 {
            note("flow reads Rm of LSR #32, but the result is zero");
            explained |= reg(0);
        }
        if zero_operand && matches!(opcode, 0 | 8) && extra & reg(16) != 0 {
            note("flow reads Rn of AND or TST with zero, but the result is zero");
            explained |= reg(16);
        }
        // Manual 10.7: with Rd = Rn the loaded value replaces the written-back
        // base, so the offset register only matters for the address.
        let load = name.contains("load_ops") || name == "branch_ops_data_tfr";
        let writes_back = !bit(24) || bit(21);
        let unused_offset = load && writes_back && reg(12) == reg(16) && !bit(24);
        if unused_offset && extra & reg(0) != 0 {
            note(
                "flow reads the post-index offset Rm of a load whose Rd = Rn replaces the write-back",
            );
            explained |= reg(0);
        }
        assert_eq!(extra & !explained, 0, "{word:08x} {name}: extra flow reads");

        // Reads in the specification only.
        let missing = group(reads, reads & NZCV) & !flow_reads;
        let mut explained = 0;
        if branch && missing & PC != 0 {
            note("flow omits the PC read by B and BL, and handles the target itself");
            explained |= PC;
        }
        if logical && sets_flags && missing & FLAGS != 0 {
            // Safe in flow.rs: it does not kill the flags here, so the old
            // value stays live if it is needed after the instruction.
            assert_eq!(reads & NZCV, CARRY);
            assert_eq!(flow_kills & FLAGS, 0);
            note("flow omits the old C which a flag-setting logical form can copy");
            explained |= FLAGS;
        }
        assert_eq!(missing & !explained, 0, "{word:08x} {name}: missing reads");

        // Definite writes. flow.rs kills the flags only as a complete group.
        let writes_group = group(writes, u32::from(writes & NZCV == NZCV));
        let extra = flow_kills & !writes_group;
        let mut explained = 0;
        if dproc && reg(12) == PC && bit(20) && extra & FLAGS != 0 {
            // The testbench core profile has no SPSR, so the write leaves
            // NZCV unchanged; the supervisor profile (core_profile.rs) moves
            // SPSR to CPSR. The linked-image frontend must not rely on it.
            note("flow kills the flags for an arithmetic S form that writes PC");
            explained |= FLAGS;
        }
        assert_eq!(extra & !explained, 0, "{word:08x} {name}: extra flow kills");

        let missing = writes_group & !flow_kills;
        let mut explained = 0;
        if branch && missing & PC != 0 {
            note("flow omits the PC written by B and BL, and tracks control flow instead");
            explained |= PC;
        }
        assert_eq!(missing & !explained, 0, "{word:08x} {name}: missing kills");
        if writes & NZCV != 0 && writes & NZCV != NZCV {
            note("flow has no kill for a write of some but not all flags");
            assert_eq!(flow_kills & FLAGS, 0);
        }

        // A predicated form makes the same writes as AL, but none definitely.
        let always = derived(&isa, word & 0x0fff_ffff | AL);
        assert_eq!(
            always.registers_possibly_written,
            always.registers_definitely_written
        );
        assert_eq!(
            known.registers_possibly_written,
            always.registers_possibly_written
        );
        assert_eq!(known.may_write_pc, always.may_write_pc);
        if predicated {
            assert_eq!(writes, 0);
            assert!(reads & NZCV != 0 && reads & !mask(&always.registers_read) & !NZCV == 0);
        }

        check_memory(word, name, &known);
        causes_for_link(word, branch, &known);
    }
    let listed: Vec<_> = causes.keys().copied().collect();
    assert_eq!(
        listed,
        [
            "flow has no kill for a write of some but not all flags",
            "flow kills the flags for an arithmetic S form that writes PC",
            "flow omits the PC read by B and BL, and handles the target itself",
            "flow omits the PC written by B and BL, and tracks control flow instead",
            "flow omits the old C which a flag-setting logical form can copy",
            "flow reads Rm of LSR #32, but the result is zero",
            "flow reads Rn of AND or TST with zero, but the result is zero",
            "flow reads the post-index offset Rm of a load whose Rd = Rn replaces the write-back",
        ],
        "{causes:#?}"
    );
}

fn causes_for_link(word: u32, branch: bool, known: &KnownAccesses) {
    if branch {
        let link = if word >> 24 & 1 != 0 { LR } else { 0 };
        assert_eq!(mask(&known.registers_possibly_written), PC | link);
    }
}

/// `flow.rs` has no memory sets, so check these against the encoding fields.
fn check_memory(word: u32, name: &str, known: &KnownAccesses) {
    let bit = |n: u32| word >> n & 1 != 0;
    let definite = word >> 28 == 14;
    let byte = if bit(22) { 8 } else { 32 };
    let half = if word >> 5 & 3 == 2 { 8 } else { 16 };
    let list = (word & 0xffff).count_ones() as usize;
    let (loads, stores, width) = match name {
        "load_ops" | "branch_ops_data_tfr" => (1, 0, byte),
        "store_ops" => (0, 1, byte),
        "hwtfr_load_ops" | "branch_ops_hwtfr" => (1, 0, half),
        "hwtfr_store_ops" => (0, 1, half),
        "block_load_ops" | "branch_ops_block_tfr" => (list, 0, 32),
        "block_store_ops" => (0, list, 32),
        "swap_ops" => (1, 1, byte),
        _ => (0, 0, 0),
    };
    assert_eq!(known.memory_reads.len(), loads, "{word:08x} {name}");
    assert_eq!(known.memory_writes.len(), stores, "{word:08x} {name}");
    for access in known.memory_reads.iter().chain(&known.memory_writes) {
        assert_eq!(
            (access.width, access.definite),
            (width, definite),
            "{word:08x}"
        );
    }
}

#[test]
fn match_and_name_lookup_give_the_same_accesses() {
    let isa = isa();
    let index = isa.decode_index();
    let mut rng = StdRng::seed_from_u64(24);
    for word in structured_words(&isa, 2, &mut rng) {
        let query = bits(word);
        let found = index.find(&query).unwrap();
        let decoded = found.decode(&query);
        assert_eq!(
            analyze_effects(&isa, &found.instruction.effects, &decoded),
            analyze(&isa, &decoded)
        );
    }
}
