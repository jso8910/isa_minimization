//! Cross-checks of the RV32IM specification against the forms table and the
//! native interpreter in `machine.rs`.
use super::*;
use crate::isa::{self as table, Op, imm_i, imm_s, rs1};
use crate::machine::{Step, step};
use crate::program::DATA;
use rand::{RngExt, SeedableRng, rngs::StdRng};
use tailor_core::effect_analysis::{Accesses, KnownAccesses, analyze};
use tailor_core::evaluator::{Fault, PcConvention, PreparedInstruction, ReadState, State};
use tailor_core::semantic_matching::BitWord;

fn bits(word: u32) -> [Bit; 32] {
    std::array::from_fn(|i| {
        if word & (1 << (31 - i)) != 0 {
            Bit::High
        } else {
            Bit::Low
        }
    })
}

/// Random words of one form: free bits random, fixed bits from the table.
fn word_of(rng: &mut StdRng, mask: u32, fixed: u32) -> u32 {
    (rng.random::<u32>() & !mask) | fixed
}

#[test]
fn decode_matches_forms_table() {
    let isa = isa();
    let index = isa.decode_index();
    let mut rng = StdRng::seed_from_u64(10);
    let forms: Vec<_> = table::forms().collect();
    let mut words: Vec<u32> = (0..100_000).map(|_| rng.random()).collect();
    for &(_, _, mask, fixed) in &forms {
        for _ in 0..2_000 {
            let word = word_of(&mut rng, mask, fixed);
            words.push(word);
            // Near misses: one fixed bit flipped.
            let fixed_bits: Vec<u32> = (0..32).filter(|b| mask & (1 << b) != 0).collect();
            let flip = fixed_bits[rng.random::<u32>() as usize % fixed_bits.len()];
            words.push(word ^ (1 << flip));
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    for word in words {
        let expected = table::decode(word)
            .map(|op| forms.iter().find(|f| f.0 == op).unwrap().1)
            .filter(|name| !UNSUPPORTED_BY_SPEC.contains(name));
        let decoded = index.decode(&bits(word));
        assert_eq!(
            decoded.as_ref().map(|d| d.name.as_str()),
            expected,
            "word {word:08x}"
        );
        // The index and the reference scan agree.
        assert_eq!(decoded, decode_word(&isa, word), "word {word:08x}");
        seen.extend(expected);
    }
    // Every supported table row decoded at least once.
    let supported: std::collections::BTreeSet<_> = forms
        .iter()
        .map(|f| f.1)
        .filter(|name| !UNSUPPORTED_BY_SPEC.contains(name))
        .collect();
    assert_eq!(seen, supported);
    assert_eq!(isa.instructions.len(), supported.len());
}

#[test]
fn unsupported_encodings_are_explicit() {
    let isa = isa();
    for (op, name, _, fixed) in table::forms() {
        let listed = UNSUPPORTED_BY_SPEC.contains(&name);
        assert_eq!(listed, matches!(op, Op::Ecall | Op::Ebreak), "{name}");
        assert_eq!(decode_word(&isa, fixed).is_none(), listed, "{name}");
    }
}

/// Window of RAM visible to both executions.
const WINDOW: u32 = DATA;
const WINDOW_BYTES: u32 = 64;

/// Dense evaluator state. `x0` is absent: the specification must never read
/// or write it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rv {
    regs: [u32; 32],
    pc: u32,
    window: Vec<u8>,
}

impl Rv {
    fn gpr(selector: BitWord) -> Option<usize> {
        (selector.width == 5 && (1..32).contains(&selector.value))
            .then_some(selector.value as usize)
    }
    fn is_pc(selector: BitWord) -> bool {
        selector == BitWord::new(REG_PC.0.into(), 6)
    }
    fn byte(&self, address: u128) -> Result<usize, Fault> {
        let offset = address.wrapping_sub(WINDOW.into());
        (offset < WINDOW_BYTES.into())
            .then_some(offset as usize)
            .ok_or(Fault::Unmapped)
    }
}

impl ReadState for Rv {
    fn read_register(&self, selector: BitWord) -> Result<BitWord, Fault> {
        if Self::is_pc(selector) {
            return Ok(BitWord::new(self.pc.into(), 32));
        }
        let index = Self::gpr(selector).ok_or(Fault::Unmapped)?;
        Ok(BitWord::new(self.regs[index].into(), 32))
    }
    fn register_width(&self, selector: BitWord) -> Result<u16, Fault> {
        (Self::is_pc(selector) || Self::gpr(selector).is_some())
            .then_some(32)
            .ok_or(Fault::Unmapped)
    }
    fn read_byte(&self, address: u128) -> Result<u8, Fault> {
        self.byte(address).map(|i| self.window[i])
    }
    fn check_store(&self, address: u128) -> Result<(), Fault> {
        self.byte(address).map(|_| ())
    }
}

impl State for Rv {
    fn write_register(&mut self, selector: BitWord, value: BitWord) {
        if Self::is_pc(selector) {
            self.pc = value.value as u32;
        } else {
            let index = Self::gpr(selector).expect("write to x0 or unknown register");
            self.regs[index] = value.value as u32;
        }
    }
    fn write_byte(&mut self, address: u128, value: u8) {
        let i = self.byte(address).expect("checked store");
        self.window[i] = value;
    }
}

const EDGES: [u32; 12] = [
    0,
    1,
    2,
    31,
    32,
    0x7fff_ffff,
    0x8000_0000,
    0x8000_0001,
    0xffff_fffe,
    0xffff_ffff,
    0x1234_5678,
    0xfffff800,
];

/// How the interpreter and the specification disagreed on one case.
#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Same,
    /// The interpreter rejects a jump or taken branch to a target that is not
    /// 4-byte aligned. The specification has no alignment rule.
    MisalignedTarget,
}

/// Runs `word` at `pc` on both executions from the same state.
fn compare(
    isa: &ISA,
    word: u32,
    pc: u32,
    regs: [u32; 32],
    window: &[u8],
    ram: &mut [u8],
) -> Outcome {
    let decoded = decode_word(isa, word).expect("supported word");
    let prepared = PreparedInstruction::new(&decoded, isa).expect("well-formed definition");
    let mut spec = Rv {
        regs,
        pc,
        window: window.to_vec(),
    };
    let spec_result = PcConvention::RV32.step(&prepared, &mut spec);

    let range = WINDOW as usize..(WINDOW + WINDOW_BYTES) as usize;
    ram[range.clone()].copy_from_slice(window);
    let mut native = regs;
    let mut stdout = vec![];
    let native_result = step(word, pc, &mut native, ram, &mut stdout);
    let case = format!("{} {word:08x} pc {pc:08x} regs {regs:08x?}", decoded.name);
    let spec_result = spec_result.unwrap_or_else(|e| panic!("{case}: spec error {e}"));
    match native_result {
        Ok(Step::Next(next)) => {
            assert_eq!(spec.pc, next, "{case}: next pc");
            assert_eq!(spec.regs[1..], native[1..], "{case}: registers");
            assert_eq!(spec.window, ram[range], "{case}: memory");
            assert!(stdout.is_empty());
            Outcome::Same
        }
        Ok(Step::Exit(_)) => panic!("{case}: unexpected exit"),
        Err(error) => {
            let message = error.to_string();
            assert!(
                message.contains("misaligned RV instruction address"),
                "{case}: {message}"
            );
            let target = spec_result.expect("only control transfers misalign") as u32;
            assert_ne!(target % 4, 0, "{case}");
            Outcome::MisalignedTarget
        }
    }
}

/// Picks registers so that loads and stores hit the shared window.
fn place_memory_operands(rng: &mut StdRng, op: Op, mut word: u32, regs: &mut [u32; 32]) -> u32 {
    let offset = match op {
        Op::Lb | Op::Lh | Op::Lw | Op::Lbu | Op::Lhu => imm_i(word),
        Op::Sb | Op::Sh | Op::Sw => imm_s(word),
        _ => return word,
    };
    // A zero base would address the immediate alone, outside the window.
    if rs1(word) == 0 {
        word |= (1 + rng.random::<u32>() % 31) << 15;
    }
    let address = WINDOW + rng.random::<u32>() % (WINDOW_BYTES - 3);
    regs[rs1(word)] = address.wrapping_sub(offset);
    word
}

#[test]
fn evaluator_matches_interpreter() {
    let isa = isa();
    let mut rng = StdRng::seed_from_u64(11);
    let mut ram = vec![0u8; (WINDOW + WINDOW_BYTES) as usize];
    let mut misaligned = std::collections::BTreeMap::<&str, usize>::new();
    let mut cases = 0;
    for (op, name, mask, fixed) in table::forms() {
        if UNSUPPORTED_BY_SPEC.contains(&name) {
            continue;
        }
        // Edge operands in x1 and x2 for every pair, then random words.
        let pinned = (3 << 7) | (1 << 15) | (2 << 20);
        let mut runs: Vec<(u32, u32, u32)> = EDGES
            .iter()
            .flat_map(|&a| EDGES.iter().map(move |&b| (a, b)))
            .map(|(a, b)| (pinned, a, b))
            .collect();
        for _ in 0..400 {
            let pick = |rng: &mut StdRng| {
                if rng.random::<bool>() {
                    EDGES[rng.random::<u32>() as usize % EDGES.len()]
                } else {
                    rng.random()
                }
            };
            let (a, b) = (pick(&mut rng), pick(&mut rng));
            runs.push((rng.random(), a, b));
        }
        for (free, a, b) in runs {
            let word = (free & !mask) | fixed;
            let mut regs: [u32; 32] = rng.random();
            regs[0] = 0;
            regs[crate::isa::rs1(word)] = a;
            regs[crate::isa::rs2(word)] = b;
            regs[0] = 0;
            let word = place_memory_operands(&mut rng, op, word, &mut regs);
            let window: Vec<u8> = (0..WINDOW_BYTES).map(|_| rng.random()).collect();
            // PCs near zero and the top exercise wrapping targets.
            let pc = match rng.random::<u32>() % 4 {
                0 => 0,
                1 => 0xffff_fffc,
                _ => rng.random::<u32>() & !3,
            };
            if compare(&isa, word, pc, regs, &window, &mut ram) == Outcome::MisalignedTarget {
                *misaligned.entry(name).or_default() += 1;
            }
            cases += 1;
        }
    }
    assert!(cases > 40 * 500);
    // Only control transfers can produce a misaligned target. Report counts so
    // the difference stays visible in `cargo test -- --nocapture`.
    for name in misaligned.keys() {
        assert!(
            matches!(
                *name,
                "jal" | "jalr" | "beq" | "bne" | "blt" | "bge" | "bltu" | "bgeu"
            ),
            "{name}"
        );
    }
    println!("misaligned targets rejected only by the interpreter: {misaligned:?}");
}

/// Writes to `x0` vanish, and reads of `x0` are the constant zero.
#[test]
fn x0_is_hardwired_zero() {
    let isa = isa();
    let mut regs = [7u32; 32];
    regs[0] = 0;
    let mut ram = vec![0u8; (WINDOW + WINDOW_BYTES) as usize];
    let window = vec![0u8; WINDOW_BYTES as usize];
    // add x0, x1, x2 ; addi x5, x0, 5 ; lui x0, 1 ; jal x0, 8
    for word in [0x0020_8033, 0x0050_0293, 0x0000_1037, 0x0080_006f] {
        assert_eq!(
            compare(&isa, word, 0x100, regs, &window, &mut ram),
            Outcome::Same
        );
    }
}

fn known(isa: &ISA, word: u32) -> KnownAccesses {
    match analyze(isa, &decode_word(isa, word).unwrap()) {
        Accesses::Known(known) => known,
        Accesses::Unknown(reason) => panic!("{word:08x}: {reason:?}"),
    }
}

fn set(
    registers: impl IntoIterator<Item = ArchitecturalRegister>,
) -> std::collections::HashSet<ArchitecturalRegister> {
    registers.into_iter().collect()
}

#[test]
fn effect_analysis_is_sane() {
    let isa = isa();
    let pc = pc_register();

    // add x3, x1, x2
    let add = known(&isa, 0x0020_81b3);
    assert_eq!(add.registers_read, set([gpr(1), gpr(2)]));
    assert_eq!(add.registers_definitely_written, set([gpr(3)]));
    assert_eq!(add.registers_possibly_written, set([gpr(3)]));
    assert!(!add.may_write_pc && add.memory_reads.is_empty() && add.memory_writes.is_empty());

    // add x0, x1, x2 does nothing; add x3, x0, x2 reads only x2.
    let discard = known(&isa, 0x0020_8033);
    assert!(discard.registers_read.is_empty() && discard.registers_possibly_written.is_empty());
    assert_eq!(known(&isa, 0x0020_01b3).registers_read, set([gpr(2)]));

    // beq x1, x2, 8 may write the PC.
    let beq = known(&isa, 0x0020_8463);
    assert_eq!(beq.registers_read, set([gpr(1), gpr(2), pc]));
    assert_eq!(beq.registers_possibly_written, set([pc]));
    assert!(beq.registers_definitely_written.is_empty() && beq.may_write_pc);

    // jal x1, 8 always writes the link register and the PC.
    let jal = known(&isa, 0x0080_00ef);
    assert_eq!(jal.registers_read, set([pc]));
    assert_eq!(jal.registers_definitely_written, set([gpr(1), pc]));

    // lw x5, 4(x2)
    let lw = known(&isa, 0x0041_2283);
    assert_eq!(lw.registers_read, set([gpr(2)]));
    assert_eq!(lw.registers_definitely_written, set([gpr(5)]));
    assert_eq!(lw.memory_reads.len(), 1);
    assert!(lw.memory_reads[0].definite && lw.memory_reads[0].width == 32);

    // sw x5, 8(x2)
    let sw = known(&isa, 0x0051_2423);
    assert_eq!(sw.registers_read, set([gpr(2), gpr(5)]));
    assert!(sw.registers_possibly_written.is_empty());
    assert_eq!(sw.memory_writes.len(), 1);
    assert_eq!(sw.memory_writes[0].width, 32);

    // fence has no effects.
    let fence = known(&isa, 0x0ff0_000f);
    assert!(fence.registers_read.is_empty() && fence.registers_possibly_written.is_empty());
    assert!(fence.memory_reads.is_empty() && fence.memory_writes.is_empty());
}
