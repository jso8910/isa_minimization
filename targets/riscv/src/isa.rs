//! The RV32IM specification (`definitions.rs`, with the core profile)
//! drives decoding and policy forms; this adds the search metadata.
use crate::core_profile::Core;
use crate::definitions;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::sync::LazyLock;
use tailor_core::bdd::Bdd;
use tailor_core::capability::{Capability, Rule, RuleSet, Width};
use tailor_core::isa::{Definition, Expr, Isa, Policy, SearchSpace, spec_forms};
use tailor_core::isa_specification::Instruction;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    #[serde(default = "default_extensions")]
    pub extensions: Vec<String>,
    #[serde(default = "default_gcc")]
    pub gcc: String,
    #[serde(default)]
    pub libc: Option<std::path::PathBuf>,
    /// Optional newlib `libm.a` for `<math.h>` users. Absent means no libm
    /// is linked (the previous behavior), so existing configs are unchanged.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub libm: Option<std::path::PathBuf>,
    /// Optional libgcc archive replacing `-lgcc`, e.g. the soft-float
    /// rv32im/ilp32 multilib when GCC's default multilib uses hard float.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub libgcc: Option<std::path::PathBuf>,
    /// Implementation-defined behavior of the core (CSRs, traps). Absent
    /// means the testbench profile, so existing configurations and saved
    /// runs are unchanged.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub core: Option<crate::core_profile::CoreConfig>,
}

fn default_extensions() -> Vec<String> {
    vec!["I".into(), "M".into()]
}
fn default_gcc() -> String {
    "riscv32-unknown-elf-gcc".into()
}

impl Default for Config {
    fn default() -> Self {
        Self {
            extensions: default_extensions(),
            gcc: default_gcc(),
            libc: None,
            libm: None,
            libgcc: None,
            core: None,
        }
    }
}

impl Config {
    pub fn validate(&mut self) -> Result<()> {
        self.extensions.sort();
        self.extensions.dedup();
        ensure!(
            self.extensions == ["I"] || self.extensions == ["I", "M"],
            "unsupported extensions {:?}; expected I or I+M",
            self.extensions
        );
        for lib in [&mut self.libc, &mut self.libm, &mut self.libgcc] {
            if let Some(path) = lib {
                *path = std::path::absolute(&*path)?;
            }
        }
        // Reject malformed CSR declarations before any work starts.
        crate::core_profile::Core::new(self.core.as_ref())?;
        Ok(())
    }

    /// Whether the selected core defines Zicsr and MRET.
    #[cfg(test)]
    pub fn machine_mode(&self) -> bool {
        self.core
            .as_ref()
            .is_some_and(|c| c.profile == crate::core_profile::Profile::Machine)
    }

    pub fn has_m(&self) -> bool {
        self.extensions.iter().any(|s| s == "M")
    }
    pub fn march(&self) -> &str {
        if self.has_m() { "rv32im" } else { "rv32i" }
    }
}

macro_rules! ops {
    ($($op:ident $name:literal,)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Op { $($op),* }
        /// The operation of each specification instruction, by name.
        const OPS: &[(Op, &str)] = &[$((Op::$op, $name)),*];
    }
}

// Encodings, fields and extensions come from `definitions.rs`; this only
// names the operations that the interpreter and rewriter match on.
ops! {
    Lui "lui", Auipc "auipc", Jal "jal", Jalr "jalr",
    Beq "beq", Bne "bne", Blt "blt", Bge "bge", Bltu "bltu", Bgeu "bgeu",
    Lb "lb", Lh "lh", Lw "lw", Lbu "lbu", Lhu "lhu", Sb "sb", Sh "sh", Sw "sw",
    Addi "addi", Slti "slti", Sltiu "sltiu", Xori "xori", Ori "ori", Andi "andi",
    Slli "slli", Srli "srli", Srai "srai",
    Add "add", Sub "sub", Sll "sll", Slt "slt", Sltu "sltu", Xor "xor",
    Srl "srl", Sra "sra", Or "or", And "and",
    Fence "fence", FenceTso "fence_tso", Ecall "ecall", Ebreak "ebreak",
    Mul "mul", Mulh "mulh", Mulhsu "mulhsu", Mulhu "mulhu",
    Div "div", Divu "divu", Rem "rem", Remu "remu",
    Csrrw "csrrw", Csrrs "csrrs", Csrrc "csrrc",
    Csrrwi "csrrwi", Csrrsi "csrrsi", Csrrci "csrrci", Mret "mret",
}

/// Which configuration selects a form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ext {
    I,
    M,
    /// Zicsr and MRET, defined only by a machine-mode core profile (see
    /// `core_profile.rs`).
    Zicsr,
}

/// One policy form: a specification instruction with its fixed bits.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    op: Op,
    name: String,
    mask: u32,
    bits: u32,
    /// Policy field names, space separated.
    fields: String,
    ext: Ext,
}

/// Policy fields and the specification fields each concatenates, most
/// significant value bit first, in the order forms list them. These names
/// are what policies and saved definitions use; the specification names the
/// immediate pieces after their value bits instead.
const VOCABULARY: &[(&str, &[&str])] = &[
    ("rd", &["rd"]),
    ("rs1", &["rs1"]),
    ("rs2", &["rs2"]),
    ("zimm", &["zimm"]),
    ("imm", &["imm"]),
    ("uimm", &["imm_31_12"]),
    ("shamt", &["shamt"]),
    ("simm", &["imm_11_5", "imm_4_0"]),
    ("bimm", &["imm_12", "imm_11", "imm_10_5", "imm_4_1"]),
    ("jimm", &["imm_20", "imm_19_12", "imm_11", "imm_10_1"]),
    ("pred", &["pred"]),
    ("succ", &["succ"]),
    ("csr", &["csr"]),
];

/// The pseudo-field for the whole encoding, which no form declares.
const WORD_FIELD: (&str, &str) = ("word", "31:0");

/// Specification instructions of `core` in policy-form order: RV32I, ECALL
/// and EBREAK (the core's, or effect-free encodings for the testbench), RV32M
/// if selected, then the remaining core instructions (Zicsr and MRET).
fn spec_instructions(core: &Core, has_m: bool) -> Vec<(Ext, Instruction)> {
    let mut out: Vec<_> = definitions::rv32i()
        .into_iter()
        .map(|i| (Ext::I, i))
        .collect();
    let (system, zicsr): (Vec<_>, Vec<_>) = definitions::core_definition(core)
        .instructions
        .into_iter()
        .partition(|i| definitions::UNSUPPORTED_BY_SPEC.contains(&i.name.as_str()));
    let system = if core.machine_mode() {
        system
    } else {
        definitions::encoding_only()
    };
    out.extend(system.into_iter().map(|i| (Ext::I, i)));
    if has_m {
        out.extend(definitions::rv32m().into_iter().map(|i| (Ext::M, i)));
    }
    out.extend(zicsr.into_iter().map(|i| (Ext::Zicsr, i)));
    out
}

/// Policy forms and field map generated from the specification of `core`.
fn spec_rows(core: &Core, has_m: bool) -> Result<(Vec<Row>, BTreeMap<String, String>)> {
    let (exts, instructions): (Vec<_>, Vec<_>) = spec_instructions(core, has_m).into_iter().unzip();
    let (forms, mut fields) = spec_forms(&instructions, VOCABULARY)?;
    fields.insert(WORD_FIELD.0.into(), WORD_FIELD.1.into());
    let rows = forms
        .into_iter()
        .zip(exts)
        .map(|(form, ext)| {
            let op = OPS
                .iter()
                .find(|(_, name)| *name == form.name)
                .with_context(|| format!("no Op for specification instruction {}", form.name))?
                .0;
            Ok(Row {
                op,
                fields: form.fields.join(" "),
                name: form.name,
                mask: form.mask.try_into()?,
                bits: form.bits.try_into()?,
                ext,
            })
        })
        .collect::<Result<_>>()?;
    Ok((rows, fields))
}

/// Every form, for decoding. Zicsr masks do not depend on the declared
/// CSRs (the CSR number is a policy field), so the default machine core
/// gives the forms of every configuration.
static TABLE: LazyLock<Vec<Row>> = LazyLock::new(|| {
    spec_rows(&Core::machine(), true)
        .expect("the RV32IM specification generates policy forms")
        .0
});

pub fn decode(word: u32) -> Option<Op> {
    TABLE.iter().find(|e| word & e.mask == e.bits).map(|e| e.op)
}

/// Every row of the original hand-written forms table as (operation,
/// mnemonic, mask, match bits). Tests use it as an oracle independent of
/// the generated table.
#[cfg(test)]
pub(crate) fn forms() -> impl Iterator<Item = (Op, &'static str, u32, u32)> {
    oracle::TABLE.iter().map(|e| (e.op, e.name, e.mask, e.bits))
}

pub fn m_op(op: Op) -> bool {
    TABLE.iter().any(|e| e.op == op && e.ext == Ext::M)
}

/// Zicsr and MRET: defined only by a machine-mode core profile.
pub fn zicsr_op(op: Op) -> bool {
    TABLE.iter().any(|e| e.op == op && e.ext == Ext::Zicsr)
}

/// These immediate operations have a register form with identical semantics.
pub fn register_form(op: Op) -> Option<(u32, u32)> {
    use Op::*;
    Some(match op {
        Slli => (1, 0),
        Slti => (2, 0),
        Sltiu => (3, 0),
        Xori => (4, 0),
        Srli => (5, 0),
        Srai => (5, 0x20),
        Ori => (6, 0),
        Andi => (7, 0),
        _ => return None,
    })
}

/// Preserve native memory access widths and indirect control. They are
/// part of the board contract. Keep the exact trap encodings emitted
/// by some C runtimes. Logic, arithmetic and direct predicates
/// can be reconstructed from the smaller set of word primitives.
fn basis_mask(op: Op) -> Option<(u32, u32)> {
    use Op::*;
    match op {
        Add | Addi | And | Srl | Beq | Jal | Jalr | Lb | Lbu | Lh | Lhu | Lw | Sb | Sh | Sw => {
            Some((0, 0))
        }
        Ecall | Ebreak => Some((0, 0)),
        Xori => Some((0xfff00000, 0xfff00000)),
        _ => None,
    }
}

/// Mask and match bits of one form.
pub(crate) fn encoding(op: Op) -> (u32, u32) {
    let e = TABLE
        .iter()
        .find(|e| e.op == op)
        .expect("every Op has a specification instruction");
    (e.mask, e.bits)
}

/// Stack pointer, the only base register that rewrite stubs load or store
/// through (`rewrite::FRAME` spill slots).
const SP: u32 = 2;

/// Capability rules for the lowering in `rewrite.rs`.
///
/// The stub emitter tries the native word first. Otherwise it uses the
/// cheapest recipe whose words are all legal, so a capability can have
/// several rules, one per recipe. Each rule lists exactly the words its
/// recipe can emit:
///
/// - `addi`: moves, increments, SP adjustment, 12-bit and 11-bit digit
///   constants, and immediate operands. Any registers and immediate.
/// - `add`, `and`, `srl`: the remaining word primitives. `sub`, `or`,
///   `xor`, `sll`, `sra`, `slt*` and the M loops are lowered to these.
/// - `xori-not`: complement as `xori rd, rs1, -1`. `sub-not`: complement as
///   `sub rd, x0, rs1; addi rd, rd, -1`.
/// - `beq`: conditional branches as BEQ, with BNE as BEQ over a JAL.
///   `bne-jump`: BEQ as BNE over a JAL when BEQ is illegal. Ordered
///   conditions use their inverse over a JAL when that is legal, else SLT or
///   SLTU (lowered as needed) and a branch on zero.
/// - `jal-x0`: local jumps and stub returns. Stubs never link.
/// - `lw-sp`, `sw-sp`: scratch spills, always based on x2.
/// - Constants: `addi-digits` (11-bit ADDI digits joined by additions),
///   `lui-constant` (LUI and ADDI), `slli-constant` (ADDI digits joined by
///   SLLI). The emitter takes the shortest candidate whose words are legal.
///
/// Recipes without a rule are used only where every word they emit is
/// legal, and never as the only path: MULH, MULHSU and MULHU from four MUL
/// partial products, the operand swap before the multiply loop (BGEU),
/// single-word identities, and renaming a live scratch register to a dead
/// one. The final legality check covers them like every other word.
///
/// The rules exclude encodings that only the guest program, never the
/// emitter, produces: JALR, JAL with a link register, byte and half loads
/// and stores, loads and stores not based on SP, ECALL and EBREAK. Those must
/// stay legal only where the program itself uses them, which the caller
/// enforces as required words. Register pressure is not modelled: a stub
/// spills each live scratch register it cannot rename to a dead one.
pub fn lowering_rules(b: &mut Bdd) -> RuleSet {
    use Capability as C;
    let mut cube = |op, mask: u32, bits: u32| {
        let (m, v) = encoding(op);
        b.cube(m | mask, v | bits)
    };
    let addi = C::Target("addi");
    let rules = vec![
        Rule::new("addi", addi, 1).emits("addi", cube(Op::Addi, 0, 0)),
        Rule::new("add", C::Add, 1).emits("add", cube(Op::Add, 0, 0)),
        Rule::new("and", C::And, 1).emits("and", cube(Op::And, 0, 0)),
        Rule::new("srl", C::ShiftRightLogical, 1).emits("srl", cube(Op::Srl, 0, 0)),
        Rule::new("xori-not", C::Not, 1)
            .emits("xori rd, rs1, -1", cube(Op::Xori, 0xfff0_0000, 0xfff0_0000)),
        Rule::new("beq", C::BranchIfZero, 1).emits("beq", cube(Op::Beq, 0, 0)),
        Rule::new("bne-jump", C::BranchIfZero, 1)
            .emits("bne", cube(Op::Bne, 0, 0))
            .needs([C::Jump]),
        Rule::new("sub-not", C::Not, 1)
            .emits("sub", cube(Op::Sub, 0, 0))
            .needs([addi]),
        Rule::new("jal-x0", C::Jump, 1).emits("jal x0", cube(Op::Jal, 0xf80, 0)),
        Rule::new("lw-sp", C::LoadComputed(Width::Word), 1)
            .emits("lw rd, imm(x2)", cube(Op::Lw, 0xf8000, SP << 15)),
        Rule::new("sw-sp", C::StoreComputed(Width::Word), 1)
            .emits("sw rs2, imm(x2)", cube(Op::Sw, 0xf8000, SP << 15)),
        Rule::new("addi-digits", C::Constant, 1).needs([addi, C::Add]),
        Rule::new("lui-constant", C::Constant, 1)
            .emits("lui", cube(Op::Lui, 0, 0))
            .needs([addi]),
        Rule::new("slli-constant", C::Constant, 1)
            .emits("slli", cube(Op::Slli, 0, 0))
            .needs([addi]),
    ];
    let required = [
        addi,
        C::Add,
        C::And,
        C::ShiftRightLogical,
        C::Not,
        C::BranchIfZero,
        C::Jump,
        C::LoadComputed(Width::Word),
        C::StoreComputed(Width::Word),
        C::Constant,
    ];
    RuleSet::new(required, rules).expect("RISC-V lowering rules are well formed")
}

#[cfg(test)]
pub fn in_basis(word: u32) -> bool {
    decode(word)
        .and_then(basis_mask)
        .is_some_and(|(m, v)| word & m == v)
}

pub fn build(config: &Config) -> Result<Isa> {
    let core = Core::new(config.core.as_ref())?;
    let (rows, fields) = spec_rows(&core, config.has_m())?;
    assemble(config, &rows, fields)
}

/// The definition of `config` from its policy forms and fields. Everything
/// here except `rows` and `fields` is search metadata the specification does
/// not carry: search genes, scoped rules, the anchor and the fixed basis.
fn assemble(config: &Config, rows: &[Row], fields: BTreeMap<String, String>) -> Result<Isa> {
    let arithmetic: Vec<String> = rows
        .iter()
        .filter(|e| e.ext == Ext::M)
        .map(|e| e.name.clone())
        .collect();
    let optional = ["fence", "fence_tso", "ecall", "ebreak"];
    let mut forms = arithmetic.clone();
    forms.extend(
        rows.iter()
            .filter(|e| e.ext != Ext::M)
            .filter(|e| !optional.contains(&e.name.as_str()) && basis_mask(e.op).is_none())
            .map(|e| e.name.clone()),
    );
    let mut scoped_forms = vec!["slli".into(), "srli".into(), "srai".into()];
    if config.has_m() {
        scoped_forms.push("mul*".into());
    }
    let anchor = Policy {
        exclude: arithmetic
            .into_iter()
            .map(|form| Expr::Form { form })
            .collect(),
        basis_only: false,
    };
    Isa::from_definition(
        Definition {
            backend: "riscv".into(),
            hardware: None,
            search: SearchSpace {
                forms,
                values: vec![],
                bits: vec![],
                scoped_forms,
                scoped_rules: vec![
                    Expr::Eq {
                        field: "shamt".into(),
                        mask: Some(2),
                        eq: 2,
                    },
                    Expr::Eq {
                        field: "rs2".into(),
                        mask: Some(1),
                        eq: 1,
                    },
                    Expr::Eq {
                        field: "rs1".into(),
                        mask: Some(16),
                        eq: 16,
                    },
                ],
                anchor,
            },
            fields,
            forms: rows
                .iter()
                .map(|e| {
                    (
                        e.name.clone(),
                        format!("{:08x}", e.mask),
                        format!("{:08x}", e.bits),
                        e.fields.clone(),
                    )
                })
                .collect(),
            exceptions: BTreeMap::new(),
            exclude: vec![],
            global_fields: vec![],
        },
        "riscv",
        |bdd: &mut Bdd| {
            rows.iter()
                .filter_map(|e| basis_mask(e.op).map(|(m, v)| (e.mask | m, e.bits | v)))
                .fold(0, |root, (mask, bits)| {
                    let id = bdd.cube(mask, bits);
                    bdd.or(root, id)
                })
        },
    )
}

pub fn rd(w: u32) -> usize {
    ((w >> 7) & 31) as usize
}
pub fn rs1(w: u32) -> usize {
    ((w >> 15) & 31) as usize
}
pub fn rs2(w: u32) -> usize {
    ((w >> 20) & 31) as usize
}
pub fn sign(v: u32, bits: u32) -> u32 {
    (((v << (32 - bits)) as i32) >> (32 - bits)) as u32
}
pub fn imm_i(w: u32) -> u32 {
    sign(w >> 20, 12)
}
pub fn imm_s(w: u32) -> u32 {
    sign(((w >> 25) << 5) | ((w >> 7) & 31), 12)
}
pub fn imm_b(w: u32) -> u32 {
    sign(
        ((w >> 31) << 12)
            | (((w >> 7) & 1) << 11)
            | (((w >> 25) & 63) << 5)
            | (((w >> 8) & 15) << 1),
        13,
    )
}
pub fn imm_j(w: u32) -> u32 {
    sign(
        ((w >> 31) << 20) | (w & 0xff000) | (((w >> 20) & 1) << 11) | (((w >> 21) & 0x3ff) << 1),
        21,
    )
}

/// The hand-written forms table and field map that the specification
/// replaced, kept verbatim as the oracle for the generated ones.
#[cfg(test)]
mod oracle {
    use super::{Config, Ext, Op, Row};
    use std::collections::BTreeMap;

    pub struct Encoding {
        pub op: Op,
        pub name: &'static str,
        pub mask: u32,
        pub bits: u32,
        pub fields: &'static str,
        pub ext: Ext,
    }

    macro_rules! forms {
        ($($op:ident $name:literal $mask:literal $bits:literal $layout:literal $ext:ident;)*) => {
            pub const TABLE: &[Encoding] = &[$(Encoding { op: Op::$op, name: $name,
                mask: $mask, bits: $bits, fields: $layout, ext: Ext::$ext }),*];
        }
    }

    forms! {
        Lui "lui" 0x7f 0x37 "rd uimm" I;
        Auipc "auipc" 0x7f 0x17 "rd uimm" I;
        Jal "jal" 0x7f 0x6f "rd jimm" I;
        Jalr "jalr" 0x707f 0x67 "rd rs1 imm" I;
        Beq "beq" 0x707f 0x63 "rs1 rs2 bimm" I;
        Bne "bne" 0x707f 0x1063 "rs1 rs2 bimm" I;
        Blt "blt" 0x707f 0x4063 "rs1 rs2 bimm" I;
        Bge "bge" 0x707f 0x5063 "rs1 rs2 bimm" I;
        Bltu "bltu" 0x707f 0x6063 "rs1 rs2 bimm" I;
        Bgeu "bgeu" 0x707f 0x7063 "rs1 rs2 bimm" I;
        Lb "lb" 0x707f 0x03 "rd rs1 imm" I;
        Lh "lh" 0x707f 0x1003 "rd rs1 imm" I;
        Lw "lw" 0x707f 0x2003 "rd rs1 imm" I;
        Lbu "lbu" 0x707f 0x4003 "rd rs1 imm" I;
        Lhu "lhu" 0x707f 0x5003 "rd rs1 imm" I;
        Sb "sb" 0x707f 0x23 "rs1 rs2 simm" I;
        Sh "sh" 0x707f 0x1023 "rs1 rs2 simm" I;
        Sw "sw" 0x707f 0x2023 "rs1 rs2 simm" I;
        Addi "addi" 0x707f 0x13 "rd rs1 imm" I;
        Slti "slti" 0x707f 0x2013 "rd rs1 imm" I;
        Sltiu "sltiu" 0x707f 0x3013 "rd rs1 imm" I;
        Xori "xori" 0x707f 0x4013 "rd rs1 imm" I;
        Ori "ori" 0x707f 0x6013 "rd rs1 imm" I;
        Andi "andi" 0x707f 0x7013 "rd rs1 imm" I;
        Slli "slli" 0xfe00707f 0x1013 "rd rs1 shamt" I;
        Srli "srli" 0xfe00707f 0x5013 "rd rs1 shamt" I;
        Srai "srai" 0xfe00707f 0x40005013 "rd rs1 shamt" I;
        Add "add" 0xfe00707f 0x33 "rd rs1 rs2" I;
        Sub "sub" 0xfe00707f 0x40000033 "rd rs1 rs2" I;
        Sll "sll" 0xfe00707f 0x1033 "rd rs1 rs2" I;
        Slt "slt" 0xfe00707f 0x2033 "rd rs1 rs2" I;
        Sltu "sltu" 0xfe00707f 0x3033 "rd rs1 rs2" I;
        Xor "xor" 0xfe00707f 0x4033 "rd rs1 rs2" I;
        Srl "srl" 0xfe00707f 0x5033 "rd rs1 rs2" I;
        Sra "sra" 0xfe00707f 0x40005033 "rd rs1 rs2" I;
        Or "or" 0xfe00707f 0x6033 "rd rs1 rs2" I;
        And "and" 0xfe00707f 0x7033 "rd rs1 rs2" I;
        Fence "fence" 0xf00fffff 0x0f "pred succ" I;
        FenceTso "fence_tso" 0xffffffff 0x8330000f "" I;
        Ecall "ecall" 0xffffffff 0x00000073 "" I;
        Ebreak "ebreak" 0xffffffff 0x00100073 "" I;
        Mul "mul" 0xfe00707f 0x02000033 "rd rs1 rs2" M;
        Mulh "mulh" 0xfe00707f 0x02001033 "rd rs1 rs2" M;
        Mulhsu "mulhsu" 0xfe00707f 0x02002033 "rd rs1 rs2" M;
        Mulhu "mulhu" 0xfe00707f 0x02003033 "rd rs1 rs2" M;
        Div "div" 0xfe00707f 0x02004033 "rd rs1 rs2" M;
        Divu "divu" 0xfe00707f 0x02005033 "rd rs1 rs2" M;
        Rem "rem" 0xfe00707f 0x02006033 "rd rs1 rs2" M;
        Remu "remu" 0xfe00707f 0x02007033 "rd rs1 rs2" M;
        Csrrw "csrrw" 0x707f 0x1073 "rd rs1 csr" Zicsr;
        Csrrs "csrrs" 0x707f 0x2073 "rd rs1 csr" Zicsr;
        Csrrc "csrrc" 0x707f 0x3073 "rd rs1 csr" Zicsr;
        Csrrwi "csrrwi" 0x707f 0x5073 "rd zimm csr" Zicsr;
        Csrrsi "csrrsi" 0x707f 0x6073 "rd zimm csr" Zicsr;
        Csrrci "csrrci" 0x707f 0x7073 "rd zimm csr" Zicsr;
        Mret "mret" 0xffffffff 0x30200073 "" Zicsr;
    }

    /// The rows of the old table that `config` selects.
    pub fn rows(config: &Config) -> Vec<Row> {
        TABLE
            .iter()
            .filter(|e| match e.ext {
                Ext::M => config.has_m(),
                Ext::Zicsr => config.machine_mode(),
                Ext::I => true,
            })
            .map(|e| Row {
                op: e.op,
                name: e.name.into(),
                mask: e.mask,
                bits: e.bits,
                fields: e.fields.into(),
                ext: e.ext,
            })
            .collect()
    }

    /// The old field map of `config`.
    pub fn fields(config: &Config) -> BTreeMap<String, String> {
        [
            ("rd", "11:7"),
            ("rs1", "19:15"),
            ("rs2", "24:20"),
            ("imm", "31:20"),
            ("uimm", "31:12"),
            ("shamt", "24:20"),
            ("simm", "31:25,11:7"),
            ("bimm", "31,7,30:25,11:8"),
            ("jimm", "31,19:12,20,30:21"),
            ("pred", "27:24"),
            ("succ", "23:20"),
            ("word", "31:0"),
        ]
        .into_iter()
        .chain(
            config
                .machine_mode()
                .then_some([("csr", "31:20"), ("zimm", "19:15")])
                .into_iter()
                .flatten(),
        )
        .map(|(a, b)| (a.into(), b.into()))
        .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `libm`/`libgcc` are optional: a config without them parses and
    /// serializes exactly as before (saved `target.json` files still match),
    /// and a config with them round-trips.
    #[test]
    fn optional_libraries_keep_old_configs_unchanged() -> Result<()> {
        let old = serde_json::json!({"extensions":["I","M"],"gcc":"gcc","libc":"/l/libc.a"});
        let config: Config = serde_json::from_value(old.clone())?;
        assert_eq!(serde_json::to_value(&config)?, old);
        let new = serde_json::json!({"extensions":["I","M"],"gcc":"gcc","libc":null,
            "libm":"/l/libm.a","libgcc":"/l/libgcc.a"});
        let config: Config = serde_json::from_value(new.clone())?;
        assert_eq!(
            config.libm.as_deref(),
            Some(std::path::Path::new("/l/libm.a"))
        );
        assert_eq!(serde_json::to_value(&config)?, new);
        assert!(serde_json::from_value::<Config>(serde_json::json!({"libs":[]})).is_err());
        Ok(())
    }

    fn machine(base: &Config) -> Config {
        Config {
            core: Some(crate::core_profile::CoreConfig {
                profile: crate::core_profile::Profile::Machine,
                csrs: vec![],
            }),
            ..base.clone()
        }
    }

    /// A configuration without a `core` section, or with the explicit
    /// testbench profile, builds the same definition as before Zicsr rows
    /// existed. The machine profile adds the Zicsr/MRET rows as search
    /// forms that a policy can select or drop by name or by `csr` field.

    /// Every configuration: I or I+M, testbench or machine (default CSRs and
    /// extra CSRs, one of them read-only).
    fn configs() -> Vec<Config> {
        let custom: crate::core_profile::CoreConfig = serde_json::from_value(serde_json::json!({
            "profile": "machine",
            "csrs": [
                {"name": "scratch2", "address": 0x7c0},
                {"name": "id", "address": 0xfc0, "reset": 7}
            ]
        }))
        .expect("CSR configuration parses");
        let mut out = vec![];
        for extensions in [vec!["I".into()], vec!["I".into(), "M".into()]] {
            let base = Config {
                extensions,
                ..Config::default()
            };
            out.push(machine(&base));
            out.push(Config {
                core: Some(custom.clone()),
                ..base.clone()
            });
            out.push(base);
        }
        out
    }

    /// Policies of the documented runs, the search anchor and policies
    /// over every field family.
    fn policies() -> Vec<Policy> {
        [
            serde_json::json!({"exclude": [{"form": "mul*"}, {"form": "div*"}, {"form": "rem*"}]}),
            serde_json::json!({"exclude": [{"form": "mul"}, {"form": "mulh"}, {"form": "mulhsu"},
                {"form": "mulhu"}, {"form": "div"}, {"form": "divu"}, {"form": "rem"}, {"form": "remu"}]}),
            serde_json::json!({"exclude": [{"field": "rd", "eq": 31}, {"field": "imm", "range": [100, 4095]}]}),
            serde_json::json!({"exclude": [{"field": "bimm", "mask": 1, "eq": 1},
                {"field": "jimm", "mask": 3, "eq": 2}, {"field": "simm", "eq": 5}]}),
            serde_json::json!({"exclude": [{"field": "rs1", "same": "rs2"}, {"field": "uimm", "eq": 0},
                {"field": "shamt", "mask": 16, "eq": 16}, {"field": "pred", "eq": 0}, {"field": "succ", "eq": 15}]}),
            serde_json::json!({"exclude": [{"form": "sub"}, {"not": {"form": "s*"}}], "basis_only": false}),
            serde_json::json!({"exclude": [{"form": "lui"}], "basis_only": true}),
        ]
        .into_iter()
        .map(|v| serde_json::from_value(v).expect("policy parses"))
        .collect()
    }

    /// The generated definition is exactly the old table's: same JSON (so
    /// saved `isa-definition.json` files still verify), same legal words for
    /// the base ISA, each form, the basis and every policy.
    #[test]
    fn generated_definition_matches_the_old_table() -> Result<()> {
        let machine_only = [
            serde_json::json!({"exclude": [{"form": "csr*"}, {"form": "mret"}]}),
            serde_json::json!({"exclude": [{"field": "csr", "eq": 0x340}, {"field": "zimm", "eq": 3}]}),
        ];
        for config in configs() {
            let mut new = build(&config)?;
            let mut old = assemble(&config, &oracle::rows(&config), oracle::fields(&config))?;
            assert_eq!(
                serde_json::to_value(&new.def)?,
                serde_json::to_value(&old.def)?,
                "{config:?}"
            );
            // Equal definitions build equal BDDs; check the sets anyway.
            assert_eq!(new.b.count(new.base), old.b.count(old.base));
            assert_eq!(new.b.count(new.basis), old.b.count(old.basis));
            for ((name, a), (_, b)) in new.forms.clone().iter().zip(old.forms.clone()) {
                assert_eq!(new.b.count(*a), old.b.count(b), "{name}");
            }
            let mut all = policies();
            if config.machine_mode() {
                all.extend(
                    machine_only
                        .iter()
                        .map(|v| serde_json::from_value(v.clone()).unwrap()),
                );
            }
            all.push(new.def.search.anchor.clone());
            for policy in all {
                // Policies round-trip through JSON unchanged.
                let text = serde_json::to_string(&policy)?;
                let again: Policy = serde_json::from_str(&text)?;
                assert_eq!(serde_json::to_string(&again)?, text);
                let (a, b) = match (new.restrict(&again), old.restrict(&policy)) {
                    (Ok(a), Ok(b)) => (a, b),
                    // Forms of an unselected extension are unknown to both.
                    (Err(a), Err(b)) => {
                        assert_eq!(a.to_string(), b.to_string());
                        continue;
                    }
                    (a, b) => panic!("{text}: {:?} vs {:?}", a.err(), b.err()),
                };
                assert_eq!(new.b.count(a), old.b.count(b), "{text} {config:?}");
                // The same words: neither set differs on any form's words.
                for (mask, bits) in old.def.forms.iter().map(|f| {
                    (
                        u32::from_str_radix(&f.1, 16).unwrap(),
                        u32::from_str_radix(&f.2, 16).unwrap(),
                    )
                }) {
                    let (ca, cb) = (new.b.cube(mask, bits), old.b.cube(mask, bits));
                    let (ia, ib) = (new.b.and(a, ca), old.b.and(b, cb));
                    assert_eq!(new.b.count(ia), old.b.count(ib), "{text}");
                }
            }
        }
        Ok(())
    }

    /// Decoding uses the generated table and agrees with the old one on
    /// every row, and every `Op` names a specification instruction.
    #[test]
    fn decode_table_matches_the_old_table() {
        let new: Vec<_> = TABLE
            .iter()
            .map(|e| {
                (
                    e.op,
                    e.name.as_str(),
                    e.mask,
                    e.bits,
                    e.fields.as_str(),
                    e.ext,
                )
            })
            .collect();
        let old: Vec<_> = oracle::TABLE
            .iter()
            .map(|e| (e.op, e.name, e.mask, e.bits, e.fields, e.ext))
            .collect();
        assert_eq!(new, old);
        assert_eq!(OPS.len(), TABLE.len());
    }

    #[test]
    fn zicsr_forms_only_with_the_machine_profile() -> Result<()> {
        let zicsr = [
            "csrrw", "csrrs", "csrrc", "csrrwi", "csrrsi", "csrrci", "mret",
        ];
        for base in [
            Config::default(),
            Config {
                extensions: vec!["I".into()],
                ..Config::default()
            },
        ] {
            let plain = build(&base)?;
            let explicit = build(&Config {
                core: Some(Default::default()),
                ..base.clone()
            })?;
            assert_eq!(
                serde_json::to_value(&plain.def)?,
                serde_json::to_value(&explicit.def)?
            );
            assert!(
                plain
                    .def
                    .forms
                    .iter()
                    .all(|f| !zicsr.contains(&f.0.as_str()))
            );
            assert!(!plain.def.fields.contains_key("csr"));
            // Saved runs compare the serialized configuration.
            assert!(serde_json::to_value(&base)?.get("core").is_none());

            let mut full = build(&machine(&base))?;
            for name in zicsr {
                assert!(full.def.forms.iter().any(|f| f.0 == name), "{name}");
                assert!(full.def.search.forms.iter().any(|f| f == name), "{name}");
            }
            // Dropping the Zicsr/MRET forms leaves as many legal words as
            // the testbench profile.
            let policy: Policy = serde_json::from_value(serde_json::json!({
                "exclude": [{"form": "csr*"}, {"form": "mret"}]
            }))?;
            let without = full.restrict(&policy)?;
            assert_eq!(full.b.count(without), plain.b.count(plain.base));
            let mscratch: Policy = serde_json::from_value(serde_json::json!({
                "exclude": [{"field": "csr", "eq": 0x340}]
            }))?;
            let narrowed = full.restrict(&mscratch)?;
            assert!(full.b.test(full.base, 0x3403_12f3));
            assert!(
                !full.b.test(narrowed, 0x3403_12f3),
                "csrrw x5, mscratch, x6"
            );
        }
        Ok(())
    }
}
