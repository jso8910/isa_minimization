# Porting TAILOR

TAILOR ships two fixed-width software targets in separate Cargo crates.
The ARM-state target retains the legacy single-cycle and seven-stage flows.
The RV32I/RV32IM target supplies a bare-metal environment and an Ibex
in-order bus adapter. See [the RISC-V guide](riscv-ibex.md).

## Crate boundary

| Location | Responsibilities |
|---|---|
| `crates/tailor-core` | Policy BDDs, NSGA-II, STOKE search, control flow and liveness, semantic expressions, Yosys graph, sequential proof, mapping and structural audit |
| `targets/arm7tdmi` | ARM execution and liveness effects, ELF/newlib runtime, fallback recipes and STOKE adapter, ARM boards and legacy cell-level flow |
| `targets/riscv` | Encodings and extension profile, RV32 execution, ELF/newlib runtime, STOKE adapter and M lowering, Ibex elaboration and replay board |
| `src/bin/tailor/main.rs` | Registration and default target selection |

An external target links `tailor-core` and implements
`target::TargetFactory`. It owns its argument parsing and configuration.
Register it with the launcher's default and any bundled targets.

```rust
fn main() -> anyhow::Result<()> {
    tailor_core::target::dispatch(
        std::env::args_os(),
        &[&my_target::Factory],
        "my-target",
    )
}
```

Use a stable ID and save `target.json` with the normalized configuration so
`verify DIR` can select the right target and reject a different profile.
Implement `ExecutionBackend` for static legality and reference execution.
Supply an `Isa::from_definition` encoding table and a constructive basis,
then implement `search::Feedback` for software costs and optional recipe
discovery. Return `(u64::MAX, usize::MAX)` when a policy leaves the program
with no translation, and drop such candidates before measuring finalists.
`search::explore` searches field patterns from the definition itself. It
needs a viability closure instead of a basis and, optionally, the register
fields to hold fixed. For STOKE, either supply a `stoke_isa::Binding` (live-out
registers, temporaries, `PcConvention`, cost per body length and a legality
test) and call `stoke_isa::solve`, which derives everything else from the
`ISA` (see [stoke-isa.md](stoke-isa.md)), or implement `stoke::Problem` for
target vocabulary, probes, and equivalence. To start `stoke::search_with` from existing code, also implement
`Problem::masks` for legal words that the vocabulary omits. Wrapping an architecture-specific toolchain or emulator belongs
in the target crate. The engine's current instruction width is 32 bits. Reuse
`tailor_core::lowering` for AND/NOT synthesis, additive identities and
predicate decision trees. The target still owns flag, register and memory
effects. See [fallback bases](fallback-basis.md).

`tailor_core::capability` can check for alternative lowering paths in place of
one fixed basis. RISC-V `optimize` uses it with `search::explore`
(`isa::lowering_rules`, required words for unreplaceable program words, fixed
register fields); its rules include alternative recipes (BEQ as BNE over a
JAL, complement through SUB, LUI or SLLI constants) that the emitter follows
when the basis word is illegal. A port with several recipes per operation
should let its emitter take the cheapest legal one and give each a rule
listing exactly its words. ARM `optimize` does the same with `lower::rules`, which
equal the fixed basis; its required words also include the pipeline board's
reset branch and filler. Both keep `--legacy-search` for `search::run`. Read its
[soundness conditions](fallback-basis.md#checking-for-alternatives) before
writing rules.

### Control flow and liveness

`tailor_core::liveness::Analysis` takes one lifted `Instruction` per address
and returns static blocks, graph edges, and live-in and live-out masks. A
target supplies 64-bit state masks and follows these conventions:

- Omit hardwired registers such as RISC-V x0 from all masks. Give flags their
  own bits.
- Put only complete, unconditional overwrites in `writes`. Put predicated
  writes and partial flag updates in `possible_writes`.
- List direct branches and calls with their targets. A call defines its link
  register and is expected to return to the next address. No calling
  convention is assumed.
- Mark returns and indirect jumps `Unknown`. These, unknown callees, and
  edges that leave the supplied code make all state live.
- Make a trap read every register its handler may observe. Use `Unknown` if
  the trap may not resume at the next instruction. Faults on ordinary
  instructions are outside the model.

Blocks reflect static edges only. Indirect jumps can still enter at any
address the program takes, so a rewrite that spans several instructions must
handle those entries. Test a new lifting with `cargo test -p tailor-core
liveness` as a template. Its RV32-like example covers JAL, JALR and ECALL.
The RISC-V port lifts its program this way in
`targets/riscv/src/liveness.rs`, taking register effects from its
definitions through `effect_analysis`; its fallback stubs skip spills of
scratch registers dead after the site.
The ARM port's block merge ([block-rewriting.md](block-rewriting.md)) is
an example: it windows only inside one static block, and keeps every later
site's own trampoline for entries the CFG cannot see. A port reusing it must
also keep the private spill-slot convention of `Emit::slot`, which lets the
merge drop a spill store right after the matching reload.

## New core, same ISA

1. Elaborate to word-level Yosys JSON. Keep named decode, architectural
   register, and control taps for verification.
2. Bind the ports in a JSON file. Start with
   [fixed-latency ARM](../isa/arm-pipeline.json) or
   [split-handshake Ibex](../targets/riscv/ibex/binding.json). The binding
   names the instruction/decode boundary, architectural state, protected
   controls and memory interface. Include forwarding, interlocks and
   redirects where they are distinct control signals.
3. Match the target's test board. For a compatible board, rename ports
   in a wrapper, or reuse the ARM configurable board. For a different
   boot address, MMIO map or memory protocol, adapt the target's board and
   runtime. Verify baseline execution, sequential equivalence, and mapped
   replay separately.

A compatible core needs **zero changes to either software backend**.
An ARM binding is 23 lines. Ibex has a 30-line adapter and a longer binding
that lists the 31 GPR storage aliases. An additional compatible core
typically needs 20–75 lines of binding, 5–25 lines of elaboration, and
0–40 lines of wrapper. Allow 50–200 lines of directed tests. These are
engineering estimates. A new protocol can require additional shared
formal and simulation support.

For a legacy single-cycle ARM core, change `hardware` in `isa/arm.json`.
Its scalar board expects 32-bit `pc` and `bulkAddrResult`. Use
`AWIDTH=32` during elaboration and generate flat non-ANSI Verilog with
named scalar connections. The legacy cell analysis uses Liberty functions
of up to six inputs.

## Deriving decode and accesses from a specification

A target that describes its instructions as an `isa_specification::ISA` gets a
decoder and register and memory access sets without writing them by hand.

```rust
let index = isa.decode_index();                // build once, borrows the ISA
let found = index.find(&bits)?;                // most significant bit first
let decoded = found.decode(&bits);
let accesses = analyze_effects(&isa, &found.instruction.effects, &decoded);
```

`DecodeIndex` returns the same result as `ISA::decode`: the first instruction
with exactly one matching form. An instruction with several matching forms is
ambiguous and is skipped. The index tests fixed pattern bits and bits required
by the form's predicate in a decision tree, then checks each remaining candidate
in full. Predicates must stay positive conjunctions.

`effect_analysis` folds the encoding's fields into each effect. Effects with a
false guard and unused select arms vanish. `Accesses::Known` separates
definite from possible writes and memory accesses. An effect with an unresolved
guard is a possible write, so the old value stays live. Compute liveness as
`read | (live_after - definitely_written)`. Operators such as `UnsignedDivide` and
`UnsignedRemainder` only read their operands. A zero divisor has a defined
result, so they add no trap or other side effect.

`Accesses::Unknown` means that everything may be read or written and nothing is
definitely overwritten. It results from a register number that depends on state,
an undefined register, variable bits in a field, or a missing definition. Use
the query methods, such as `may_read`, to get this behavior automatically.

| Specification rule | Reason |
|---|---|
| Guard hardwired zero writes with `rd != 0` and select zero for reads of register zero | The analysis has no built-in zero register |
| Declare every register with its identifier width and data width | An access with other widths is unknown, not partial |
| Give instructions with different effects different names | `analyze` finds effects by name |
| Write the PC in each control transfer | `may_write_pc` reports only PC writes stated as effects |

The sets describe the specification only. A load whose result is discarded, such
as a RISC-V load into `x0`, has no reported memory read. Keep it if the address
could be a device register. ARM loads that leave the PC state, CPSR restoration,
and other omissions in the definitions are omitted from the sets as well.

`cargo test -p tailor-arm7tdmi derived_effects` compares the index with the
linear scan and the derived sets with ARM's hand-written `flow.rs`. Each known
difference has a named cause in the test. `flow.rs` still supplies liveness to
the ARM optimizer.

| Difference in `flow.rs` | Consequence |
|---|---|
| Reads Rm of immediate LSR #32, and Rn of AND or TST with a constant zero | Conservative |
| Does not read C when a flag-setting logical form can copy it | Safe, because it does not kill the flags there |
| Has no kill for a write of some but not all flags | Conservative |
| Does not read or write the PC for B and BL | Control flow is tracked separately |
| Kills the flags for an arithmetic S form that writes the PC | The definitions do not model CPSR restoration, and keep the flags |

### Libraries for floating-point programs

The RISC-V target config has three optional archive fields, all linked in one
`--start-group`/`--end-group` so they may reference each other:

| Field | Default when absent | Use |
| --- | --- | --- |
| `libc` | `-lc` | RV32 newlib for the selected `-march`/ilp32 |
| `libm` | not linked | newlib `libm.a` for `<math.h>` users |
| `libgcc` | `-lgcc` | soft-float libgcc for rv32im/ilp32 when GCC's default multilib is hard-float |

A named file that does not exist is rejected before GCC runs, naming the
field. Absent `libm`/`libgcc` are not serialized, so existing configs and saved
`target.json` files are unchanged. A linker script with
`GROUP(libc.a libm.a libgcc.a)` given as `libc` still works.
[Ibex results](ibex-ga-embench.md#ai-rewrite-results) describes the wikisort
case; see [RISC-V on Ibex](riscv-ibex.md) for an example config.

## New ISA or extension

The RV32 port is a small example. `definitions.rs` specifies encodings and
effects, `isa.rs` adds the search metadata, `machine.rs` implements execution, `program.rs` controls the executable
and ABI, `rewrite.rs` provides the constructive lowering, and
`stoke_rv.rs` connects the shared search to RV semantics. The ARM port
has more lowering, flag tracking and recipe persistence.

| Work for another fixed-width target | Estimated lines |
|---|---:|
| Encodings, fields and basis | 150–300 |
| Interpreter and software/gate observations | 200–600 |
| ELF, bare-metal runtime and MMIO | 250–500 |
| Fallback lowering and target STOKE semantics | 450–1,200 |
| CLI, search feedback and board integration | 400–850 |
| Directed and benchmark checks | 150–400 |

Budget about **1,600–3,850 lines** for a comparable target with existing
toolchain support. Condition flags, unusual addressing modes and a new ABI
raise the effort. Mixed-width execution also needs a width-aware policy
and fetch model and an ELF scanner that can identify instruction
boundaries. Adding an extension of the same width usually changes the
target crate's profile, encodings, effects and lowerings.

To check an interpreter against semantics written as `isa_specification`
effects, run both on the same states with the
[strict evaluator](evaluator.md). Implement its `State` trait for the target's
registers and memory, and choose a `PcConvention`. Expressions include unsigned
division and helpers for the RISC-V signed forms.

### RV32IM specification

`targets/riscv/src/definitions.rs` describes every RV32I and M instruction as
an `ISA`. It is the single source of encodings: `isa.rs` generates its decode
table and the policy forms and fields of the search `Definition` from it
(below). Its conventions:

| Rule | Choice |
|---|---|
| Registers | `x0`..`x31` with 5-bit identifiers. `x0` reads select zero and writes are guarded by `rd != 0` |
| PC | Identifier 32 with a 6-bit identifier, outside the GPR space. Reads give the instruction's own address (`PcConvention::RV32`) |
| Control transfers | Taken branches, JAL and JALR write the PC. JALR clears bit 0 |
| Division | `UnsignedDivide`, `UnsignedRemainder` and the RISC-V signed helpers |
| FENCE, FENCE.TSO | No effects, since one hart has no ordering to observe |
| ECALL, EBREAK, Zicsr, MRET, traps | Defined by the core profile (below). In the testbench profile ECALL and EBREAK are `UNSUPPORTED_BY_SPEC` and do not decode; `definitions::encoding_only` gives their encodings, without effects, for policy forms only |
| Alignment | Not modelled for data or jump targets |

`cargo test -p tailor-riscv definitions` checks that the specification decodes
each word to the same row of the original hand-written forms table (kept as a
test oracle in `isa.rs`) on random words, random words of each form and
one-bit near misses. It runs the evaluator and `machine::step` on edge and
random operands for every supported form, including `x0` operands, PCs near
wrapping, and loads and stores in a shared memory window. It also checks a few
`effect_analysis` access sets.

#### Policy forms from the specification

`tailor_core::isa::spec_forms` turns specification instructions into the rows
of a search `Definition` and its field map. It is target-neutral; ARM still
loads `isa/arm.json`.

- Each instruction becomes one policy form named after it. Unnamed constant
  fields give the mask and match bits.
- Named fields, including named constants such as the per-CSR `csr` field
  or a read-only CSR's fixed `rs1`, are policy fields and stay free. All
  forms of one instruction must agree on fixed bits and field positions, so
  the policy form is the union of its forms.
- A vocabulary lists each policy field and the specification fields it
  concatenates, value MSB first. For example `bimm` is
  `imm_12 imm_11 imm_10_5 imm_4_1`, which gives `31,7,30:25,11:8`. A policy field
  applies to a form only when the form has all of its parts. Each specification
  field must fall in exactly one policy field. Forms list their fields in
  vocabulary order, and bit ranges come from the encoding.
- Conditional forms (`when` predicates) are rejected.

RISC-V keeps only search metadata in `isa.rs`: the operation enum, the
vocabulary, the `word` pseudo-field, search genes, scoped rules, the anchor
and the fixed basis. The form order is RV32I, ECALL and EBREAK, RV32M, then the
core profile's Zicsr and MRET. ECALL and EBREAK come from the core
(`core_definition`) in the machine profile and from
`definitions::encoding_only` in the testbench profile.

The generated `Definition` serializes exactly like the hand-written table
it replaced, so earlier policies and saved `isa-definition.json` files
still verify with no compatibility path. `cargo test -p tailor-riscv
generated_definition_matches_the_old_table` compares the JSON, the legal
word counts of the base ISA, basis and each form, and the words that
several policies leave legal. Policies also round-trip through JSON. The
check covers RV32I and RV32IM in the testbench profile, the default
machine profile and a machine profile with extra CSRs (one of them
read-only). `decode_table_matches_the_old_table` checks the decode rows.

| Known difference from `machine.rs` | Cause |
|---|---|
| A jump or taken branch to a target that is not 4-byte aligned is an interpreter error | The board allows no compressed code. The specification has no alignment rule |
| Testbench profile: ECALL and EBREAK go to `TEXT` in the interpreter | Board trap convention, not specified |
| A load or store outside RAM goes to `TEXT` (testbench) or takes an access-fault trap (machine profile) in the interpreter, and a store to read-only memory, `UART` or `EXIT` is special | Board memory map. The evaluator leaves this to the `State` adapter |
| A load into `x0` reads memory in the interpreter | The specification disables the effect, so no read is made or reported |

### Core-defined behavior

An ISA manual leaves CSRs, trap entry, return from trap and which words trap
to the implementation. These are defined per core, layered on the base
specification, rather than dropped. `tailor_core::core_definition` is the
target-neutral mechanism:

- `ControlRegister`: name, architectural address, register identifier
  outside the base register space, reset value, `read_mask` (other bits
  read as zero), `write_mask` (other bits keep their value, which models
  read-only and WARL fields with one legal value) and `read_only`.
  `read`, `write` (masked software write) and `write_raw` (hardware update)
  build effects; `read_value` and `written_value` are the concrete forms
  for interpreters.
- `CoreDefinition::apply(base)` adds the registers and appends instructions,
  replacing a base instruction of the same name. Identifier, address or name
  collisions are errors.
- `Trap`: an instruction whose single form matches any word, kept out of
  the ISA so it never decodes. Evaluate a fault by decoding the word with
  `Trap::decode` and preparing it against `Trap::evaluation_isa`.

RISC-V reads an optional `core` section of the target configuration
(`targets/riscv/src/core_profile.rs`):

```json
{"extensions": ["I", "M"],
 "core": {"profile": "machine",
          "csrs": [{"name": "acc", "address": 1984, "reset": 0,
                    "read_mask": 4294967295, "write_mask": 65535}]}}
```

| Profile | Behavior |
|---|---|
| `testbench` (default; also when `core` is absent) | Existing board convention: ECALL, EBREAK and loads or stores outside RAM go to `TEXT`; Zicsr and MRET are rejected. Saved configurations, definitions and results are unchanged |
| `machine` | M-mode only. Zicsr (CSRRW/S/C, CSRRWI/SI/CI), MRET, ECALL (cause 11), EBREAK (3), illegal instruction (2, `mtval` = word), and in the interpreter only, load/store access faults (5/7, `mtval` = address) |

Default machine CSRs: `mstatus` (only MIE and MPIE writable, MPP reads as M),
`mtvec` (direct mode, bits 1:0 read 0), `mscratch`, `mepc` (bits 1:0 read 0),
`mcause`, `mtval` and the read-only `mhartid`. `csrs` adds custom CSRs or
overrides a default with the same name and address. Masks default to all
ones, except that CSRs in the read-only address range (bits 11:10 = 11)
have no writable bits. Trap entry sets `mepc`, `mcause`, `mtval`, moves
MIE to MPIE, clears MIE and jumps to `mtvec`; `mtval` is 0 for ECALL and
EBREAK. MRET jumps to `mepc`, sets MIE to MPIE and MPIE to 1. Interrupts,
lower privilege modes, vectored `mtvec` and counters are not modelled.

In the specification (`definitions::core_isa`), CSRs are fixed registers
with identifiers from 64 (8-bit identifiers). Each Zicsr instruction has
one form per CSR, so an undeclared CSR or a write to a read-only CSR does
not decode and takes the `illegal_instruction` trap. In the policy forms
(`isa.rs`), CSRRW/S/C, the immediate forms and MRET are rows with a `csr`
field (31:20) and `zimm` (19:15): the per-CSR forms collapse into one form
because the CSR number is a named field. They exist only in the machine profile,
where they are search forms: a policy may drop them by name
(`{"form": "csr*"}`) or by CSR number (`{"field": "csr", "eq": 832}`). A
program that uses one keeps it legal as a required word. Without the
machine profile the definition, search space and results are identical
(`cargo test -p tailor-riscv zicsr_forms_only_with_the_machine_profile`).

Liveness (`liveness.rs`) treats ECALL, EBREAK, MRET and every Zicsr word as
reading every register with unknown successors in all profiles; no core
profile narrows this yet.

`cargo test -p tailor-riscv definitions` compares the specification and
`machine::step_hart` on every Zicsr row, ECALL, EBREAK and MRET with random
GPR and CSR states (including a custom CSR with partial read and write
masks and a custom read-only CSR) and on random illegal words, and runs a
directed sequence: masked CSR writes, ECALL to `mtvec` with `mepc`/`mcause`,
MRET, EBREAK, and illegal-instruction traps. `testbench_profile_is_unchanged`
checks the board conventions.

ARM uses the same mechanism (`targets/arm7tdmi/src/arm32/core_profile.rs`).
The profile is chosen in code (`core_profile::Profile`); no CLI option or
configuration selects it yet, so every ARM run uses `testbench`.

| ARM profile | Behavior |
|---|---|
| `testbench` (default) | Every existing result. No modes or SPSR. SWI, undefined and coprocessor words do not decode and stop the interpreter. An S-form data-processing write to the PC changes only the PC |
| `supervisor` | User, System, Supervisor and Undefined modes; banked R13/R14. SWI enters Supervisor at 0x08 and an undefined word (architecturally undefined space or any coprocessor word) enters Undefined at 0x04: SPSR_mode = CPSR, R14 = address + 4, I = 1, T = 0, F kept. An S-form data-processing write to the PC in Supervisor or Undefined mode moves SPSR_mode to CPSR and switches banks |

Control registers have 5-bit identifiers from 20: `cpsr_control` (CPSR
7:0, reset 0xd3), `spsr_svc`, `spsr_und` (NZCV and bits 7:0), and the
inactive-bank copies `r13_usr`, `r14_usr`, `r13_svc`, `r14_svc`, `r13_und`,
`r14_und`. SWI is a core instruction, the S-form PC write replaces
`branch_ops_dproc`, and `undefined` is a `Trap`. Not modelled in either
profile: MRS/MSR, LDM/STM with the S bit, FIQ/IRQ/Abort modes, interrupts,
aborts and Thumb; these words stay unsupported. Liveness (`flow.rs`) and
the search space ignore the profile.

### ARM7TDMI specification

`cargo test -p tailor-arm7tdmi spec_tests` cross-checks
`arm32/definitions.rs` (run by the strict evaluator, `PcConvention::ARM`)
with the interpreter (`arm.rs`) and the `isa/arm.json` policy BDD:

- every form from random states with all condition codes and flag values,
  edge operands (shift amounts 0, 1, 31, 32, 33, 255, 256) and memory
  operands placed in a shared window;
- directed cases: all 16 conditions against all 16 NZCV values; register
  and immediate shifts by 0/32/>32 with carry-out; PC+8 and PC+12 operands;
  base write-back conflicts; S-form PC writes;
- decode agreement of the three decoders on random words, words of every
  form and one-bit neighbours;
- the supervisor profile: SWI, undefined words and SPSR restore from random
  modes and banks, and a hand-checked SWI/MOVS round trip.

Fixed in this check (both now follow the ARM7TDMI data sheet):

| Case | Before |
|---|---|
| Rn = PC with a register-specified shift reads PC+12 (4.5.5) | Interpreter read PC+8 |
| LDM with write-back and the base in the list keeps the loaded value (4.11.6) | Interpreter kept the written-back base; the specification wrote the base twice (evaluator error) |
| STM with write-back stores the written-back base when the base is not the lowest listed register (4.11.6) | Both stored the original base |
| LDR/LDRB/LDRH/LDRSB/LDRSH with write-back and Rd = Rn keep the loaded value (10.7) | The specification wrote Rd twice (evaluator error) |
| MRS/MSR, the undefined space, LDM/STM with the S bit, signed halfword stores and malformed multiply/swap-space words are unsupported | The interpreter executed them as TST..CMN, LDR/STR, plain LDM/STM or halfword transfers |
| S-form data processing with Rd = PC leaves NZCV unchanged (testbench profile) | The interpreter set NZCV from the result; the specification did not |
| PC arithmetic wraps | The interpreter panicked on overflow in debug builds |

Remaining differences, asserted by name:

| Difference | Cause |
|---|---|
| A PC write with bits 1:0 set: the interpreter clears them, the specification keeps them | ARM state ignores the bits; the specification has no alignment rule |
| BX to an odd address stops the interpreter; the specification writes the odd PC | Thumb is not supported |
| MUL/MULL with Rd = PC: the specification writes the PC, the interpreter loses the write | Forbidden by the manual (4.7.1, 4.8.1) |
| MULL with RdHi = RdLo: evaluator error (register written twice) | Forbidden by the manual (4.8.1) |
| Words only the interpreter executes: condition NV (never), SBZ violations (TST..CMN with Rd != 0, MOV/MVN with Rn != 0, LDRH/STRH register offset with bits 11:8 != 0), transfers with Rn = PC and write-back, register-offset transfers with Rm = PC, LDM/STM with Rn = PC or an empty list, SWP with R15 | Forbidden, reserved or "should be zero" in the manual |
| Words only the policy allows: transfers with Rn = PC and write-back, register-offset transfers with Rm = PC, LDM/STM with Rn = PC, SWP with R15 | `isa/arm.json` has no such PC restrictions |
| Words only the specification allows: MUL with nonzero SBZ Rn | `isa/arm.json` enforces it |
| Unaligned word and halfword accesses read and write little-endian bytes in both | The ARM7TDMI rotates unaligned LDR data; neither models it |

Hardware binding of CSRs is not implemented: the Ibex binding, proofs and
specialization cover only the testbench profile, so a machine-profile
run is software-only evidence.

A target that emits several policies should call `Model::emit_certified` and
`Model::register` between trials, which lets a stricter policy start from
proved edits. `pipeline-proof.json` then carries any larger policy that replay
needs. Pass the parsed `ProofMethod` to `certify` unchanged. See
[certificate reuse](pipeline-support.md#certificate-reuse).

See [ARM ISA coverage](isa.md),
[pipeline specialization](pipeline-support.md) and
[the RISC-V guide](riscv-ibex.md) for each runtime contract.
