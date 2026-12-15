//! One encoding table drives decoding, field policy scope, and compiler profiles.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use tailor_core::bdd::Bdd;
use tailor_core::capability::{Capability, Rule, RuleSet, Width};
use tailor_core::isa::{Definition, Expr, Isa, Policy, SearchSpace};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Config {
    #[serde(default = "default_extensions")]
    pub extensions: Vec<String>,
    #[serde(default = "default_gcc")]
    pub gcc: String,
    #[serde(default)]
    pub libc: Option<std::path::PathBuf>,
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
        if let Some(path) = &self.libc {
            self.libc = Some(std::path::absolute(path)?);
        }
        // Reject malformed CSR declarations before any work starts.
        crate::core_profile::Core::new(self.core.as_ref())?;
        Ok(())
    }

    /// Whether the selected core defines Zicsr and MRET.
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

macro_rules! forms {
    ($($op:ident $name:literal $mask:literal $bits:literal $layout:literal $ext:literal;)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum Op { $($op),* }
        const TABLE: &[Encoding] = &[$(Encoding { op: Op::$op, name: $name,
            mask: $mask, bits: $bits, fields: $layout, ext: $ext }),*];
    }
}

struct Encoding {
    op: Op,
    name: &'static str,
    mask: u32,
    bits: u32,
    fields: &'static str,
    /// `I`, `M`, or `Zicsr` (Zicsr and MRET, defined only by a machine-mode
    /// core profile; see `core_profile.rs`).
    ext: &'static str,
}

forms! {
    Lui "lui" 0x7f 0x37 "rd uimm" "I";
    Auipc "auipc" 0x7f 0x17 "rd uimm" "I";
    Jal "jal" 0x7f 0x6f "rd jimm" "I";
    Jalr "jalr" 0x707f 0x67 "rd rs1 imm" "I";
    Beq "beq" 0x707f 0x63 "rs1 rs2 bimm" "I";
    Bne "bne" 0x707f 0x1063 "rs1 rs2 bimm" "I";
    Blt "blt" 0x707f 0x4063 "rs1 rs2 bimm" "I";
    Bge "bge" 0x707f 0x5063 "rs1 rs2 bimm" "I";
    Bltu "bltu" 0x707f 0x6063 "rs1 rs2 bimm" "I";
    Bgeu "bgeu" 0x707f 0x7063 "rs1 rs2 bimm" "I";
    Lb "lb" 0x707f 0x03 "rd rs1 imm" "I";
    Lh "lh" 0x707f 0x1003 "rd rs1 imm" "I";
    Lw "lw" 0x707f 0x2003 "rd rs1 imm" "I";
    Lbu "lbu" 0x707f 0x4003 "rd rs1 imm" "I";
    Lhu "lhu" 0x707f 0x5003 "rd rs1 imm" "I";
    Sb "sb" 0x707f 0x23 "rs1 rs2 simm" "I";
    Sh "sh" 0x707f 0x1023 "rs1 rs2 simm" "I";
    Sw "sw" 0x707f 0x2023 "rs1 rs2 simm" "I";
    Addi "addi" 0x707f 0x13 "rd rs1 imm" "I";
    Slti "slti" 0x707f 0x2013 "rd rs1 imm" "I";
    Sltiu "sltiu" 0x707f 0x3013 "rd rs1 imm" "I";
    Xori "xori" 0x707f 0x4013 "rd rs1 imm" "I";
    Ori "ori" 0x707f 0x6013 "rd rs1 imm" "I";
    Andi "andi" 0x707f 0x7013 "rd rs1 imm" "I";
    Slli "slli" 0xfe00707f 0x1013 "rd rs1 shamt" "I";
    Srli "srli" 0xfe00707f 0x5013 "rd rs1 shamt" "I";
    Srai "srai" 0xfe00707f 0x40005013 "rd rs1 shamt" "I";
    Add "add" 0xfe00707f 0x33 "rd rs1 rs2" "I";
    Sub "sub" 0xfe00707f 0x40000033 "rd rs1 rs2" "I";
    Sll "sll" 0xfe00707f 0x1033 "rd rs1 rs2" "I";
    Slt "slt" 0xfe00707f 0x2033 "rd rs1 rs2" "I";
    Sltu "sltu" 0xfe00707f 0x3033 "rd rs1 rs2" "I";
    Xor "xor" 0xfe00707f 0x4033 "rd rs1 rs2" "I";
    Srl "srl" 0xfe00707f 0x5033 "rd rs1 rs2" "I";
    Sra "sra" 0xfe00707f 0x40005033 "rd rs1 rs2" "I";
    Or "or" 0xfe00707f 0x6033 "rd rs1 rs2" "I";
    And "and" 0xfe00707f 0x7033 "rd rs1 rs2" "I";
    Fence "fence" 0xf00fffff 0x0f "pred succ" "I";
    FenceTso "fence_tso" 0xffffffff 0x8330000f "" "I";
    Ecall "ecall" 0xffffffff 0x00000073 "" "I";
    Ebreak "ebreak" 0xffffffff 0x00100073 "" "I";
    Mul "mul" 0xfe00707f 0x02000033 "rd rs1 rs2" "M";
    Mulh "mulh" 0xfe00707f 0x02001033 "rd rs1 rs2" "M";
    Mulhsu "mulhsu" 0xfe00707f 0x02002033 "rd rs1 rs2" "M";
    Mulhu "mulhu" 0xfe00707f 0x02003033 "rd rs1 rs2" "M";
    Div "div" 0xfe00707f 0x02004033 "rd rs1 rs2" "M";
    Divu "divu" 0xfe00707f 0x02005033 "rd rs1 rs2" "M";
    Rem "rem" 0xfe00707f 0x02006033 "rd rs1 rs2" "M";
    Remu "remu" 0xfe00707f 0x02007033 "rd rs1 rs2" "M";
    Csrrw "csrrw" 0x707f 0x1073 "rd rs1 csr" "Zicsr";
    Csrrs "csrrs" 0x707f 0x2073 "rd rs1 csr" "Zicsr";
    Csrrc "csrrc" 0x707f 0x3073 "rd rs1 csr" "Zicsr";
    Csrrwi "csrrwi" 0x707f 0x5073 "rd zimm csr" "Zicsr";
    Csrrsi "csrrsi" 0x707f 0x6073 "rd zimm csr" "Zicsr";
    Csrrci "csrrci" 0x707f 0x7073 "rd zimm csr" "Zicsr";
    Mret "mret" 0xffffffff 0x30200073 "" "Zicsr";
}

pub fn decode(word: u32) -> Option<Op> {
    TABLE.iter().find(|e| word & e.mask == e.bits).map(|e| e.op)
}

/// Every row of the forms table as (operation, mnemonic, mask, match bits).
#[cfg(test)]
pub(crate) fn forms() -> impl Iterator<Item = (Op, &'static str, u32, u32)> {
    TABLE.iter().map(|e| (e.op, e.name, e.mask, e.bits))
}

pub fn m_op(op: Op) -> bool {
    TABLE.iter().any(|e| e.op == op && e.ext == "M")
}

/// Zicsr and MRET: defined only by a machine-mode core profile.
pub fn zicsr_op(op: Op) -> bool {
    TABLE.iter().any(|e| e.op == op && e.ext == "Zicsr")
}

/// Whether the configuration includes the row of `e`.
fn selected(config: &Config, e: &Encoding) -> bool {
    match e.ext {
        "M" => config.has_m(),
        "Zicsr" => config.machine_mode(),
        _ => true,
    }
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
fn encoding(op: Op) -> (u32, u32) {
    let e = TABLE
        .iter()
        .find(|e| e.op == op)
        .expect("every Op has a table entry");
    (e.mask, e.bits)
}

/// Stack pointer, the only base register that rewrite stubs load or store
/// through (`rewrite::FRAME` spill slots).
const SP: u32 = 2;

/// Capability rules for the lowering in `rewrite.rs`.
///
/// The stub emitter has one path per capability. It tries the native word
/// first and otherwise falls back to one fixed set of primitives; it never
/// chooses between alternative primitive sets. Each rule therefore lists
/// exactly the words its path can emit:
///
/// - `addi`: moves, increments, SP adjustment, 12-bit and 11-bit digit
///   constants, and immediate operands. Any registers and immediate.
/// - `add`, `and`, `srl`: the remaining word primitives. `sub`, `or`,
///   `xor`, `sll`, `sra`, `slt*` and the M loops are lowered to these.
/// - `xori-not`: complement, `xori rd, rs, -1` only.
/// - `beq`: every conditional branch lowers to BEQ (and a JAL for BNE).
/// - `jal-x0`: local jumps and stub returns. Stubs never link.
/// - `lw-sp`, `sw-sp`: scratch spills, always based on x2.
/// - Constants need `addi` and `add` (for the 11-bit shifts) and take no
///   encodings of their own; LUI is used only when that exact word is legal.
///
/// Hence the rules describe the fixed basis of `basis_mask` minus the
/// encodings that only the guest program, never the emitter, produces: JALR,
/// JAL with a link register, byte and half loads and stores, loads and stores
/// not based on SP, ECALL and EBREAK. Those must stay legal only where the
/// program itself uses them, which the caller enforces as required words.
/// Register pressure is not modelled: stubs spill every scratch they use.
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
        Rule::new("jal-x0", C::Jump, 1).emits("jal x0", cube(Op::Jal, 0xf80, 0)),
        Rule::new("lw-sp", C::LoadComputed(Width::Word), 1)
            .emits("lw rd, imm(x2)", cube(Op::Lw, 0xf8000, SP << 15)),
        Rule::new("sw-sp", C::StoreComputed(Width::Word), 1)
            .emits("sw rs2, imm(x2)", cube(Op::Sw, 0xf8000, SP << 15)),
        Rule::new("addi-digits", C::Constant, 1).needs([addi, C::Add]),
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
    let arithmetic: Vec<String> = TABLE
        .iter()
        .filter(|e| e.ext == "M" && config.has_m())
        .map(|e| e.name.to_owned())
        .collect();
    let optional = ["fence", "fence_tso", "ecall", "ebreak"];
    let mut forms = arithmetic.clone();
    forms.extend(
        TABLE
            .iter()
            .filter(|e| e.ext != "M" && selected(config, e))
            .filter(|e| !optional.contains(&e.name) && basis_mask(e.op).is_none())
            .map(|e| e.name.to_owned()),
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
            fields: BTreeMap::from_iter(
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
                // CSR fields exist only with the machine-mode rows, so the
                // definition of a testbench configuration is unchanged.
                .chain(
                    config
                        .machine_mode()
                        .then_some([("csr", "31:20"), ("zimm", "19:15")])
                        .into_iter()
                        .flatten(),
                )
                .map(|(a, b)| (a.into(), b.into())),
            ),
            forms: TABLE
                .iter()
                .filter(|e| selected(config, e))
                .map(|e| {
                    (
                        e.name.into(),
                        format!("{:08x}", e.mask),
                        format!("{:08x}", e.bits),
                        e.fields.into(),
                    )
                })
                .collect(),
            exceptions: BTreeMap::new(),
            exclude: vec![],
            global_fields: vec![],
        },
        "riscv",
        |bdd: &mut Bdd| {
            TABLE
                .iter()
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

#[cfg(test)]
mod tests {
    use super::*;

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
