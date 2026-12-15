# Smaller software fallback bases

The fallback basis is the set of encodings TAILOR requires for general
lowering under each target's runtime contract. Application-specific policies
can retain additional encodings to avoid expansions on hot paths.
`isa/basis.json` forces the basis by itself for testing.

## How the lowering works

- The shared `lowering.rs` searches four-bit truth-table states for the
  shortest AND/NOT program with two scratch registers. Both targets use the
  generated logic. Both also reuse modular subtraction and repeated doubling.
- ARM keeps one positive branch test per NZCV flag and unconditional B.
  A decision tree derived from the instruction's predicate supplies compound
  conditions. A guard runs before the emulated instruction and leaves flags
  intact. ARM keeps native flag-setting subtraction and the shift encodings
  needed for carry and overflow handling.
- RV32 keeps ADD, ADDI, AND, SRL, BEQ, JAL, JALR, XORI with immediate −1,
  the native load/store widths, and the exact ECALL and EBREAK words.
  The adapter lifts other ALU instructions and branch predicates into these
  operations. It builds LUI and AUIPC constants at the original PC without
  spilling, which also works before SP is initialized. Other snippets infer
  which registers need saving from their emitted words.
- RV32 chooses between recipes per site. It takes the first legal
  single-word identity, else the shortest legal recipe: inverse branch over
  a JAL, then SLT/SLTU and a branch on zero; LUI+ADDI, ADDI+SLLI digits
  (each SLLI by the trailing zero count of the rest, at most three digits)
  or 11-bit ADDI digits joined by additions; `sub x0`-based complement when
  `xori -1` is illegal. MULH, MULHSU and MULHU use four MUL partial products
  when the MUL words are legal (Hacker's Delight 8-2: with a = a1·2¹⁶ + a0,
  t = a1·b0 + (a0·b0 ≫ 16) and w1 = (t & 0xffff) + a0·b1 cannot overflow,
  and the high word is a1·b1 + (t ≫ 16) + (w1 ≫ 16), with arithmetic
  shifts for signed halves). Otherwise the shift-and-add loop runs over the
  unsigned smaller operand when BGEU is legal (all but MULHSU are symmetric).
  After emission, each live scratch register is renamed to a dead register
  the stub does not name, if every renamed word stays legal, and only the
  remaining live scratch registers are spilled. A taken branch exit without
  a frame jumps straight to the guest target.
- Tests (`cargo test -p tailor-riscv rewrite`): `every_recipe_agrees_with_the_interpreter`
  runs each stub under legal sets that select each recipe, with and
  without dead registers, on edge and random operands against the
  interpreter, and checks every emitted word is legal;
  `identities_agree_with_the_interpreter` does the same for each
  single-word identity; `cheaper_recipes_are_chosen_when_legal` checks the
  selection. `alternative_rules_replace_their_basis_rule` and
  `estimated_words_equal_the_emitted_stubs` in `lib.rs` check the rules and
  the estimate.
- Both targets keep their existing proved STOKE replacement path and prefer
  legal native encodings. Memory widths stay native because wider emulation
  can change MMIO traffic. The RV32 fallback still relies on a native logical
  right shift and does not lower fence instructions.

For a new ISA, supply encodings for the primitives and define its flags,
control-flow relocation, and memory effects in the target adapter. The shared
logic search, arithmetic identities and decision tree require no new
per-instruction rewrite recipes. See [porting](porting.md).

## Checking for alternatives

`specialize`, `rewrite`, `verify` and the legacy searches still require the
fixed sets above. `crates/tailor-core/src/capability.rs` contains a more
flexible check, used by `optimize` on both targets with `search::explore`.
It asks whether the legal encodings provide at least one way to do each
thing the lowering needs.

A target supplies required capabilities and rules. A rule describes one
emitter path. It yields one capability, lists the other capabilities it
uses, and lists every encoding it may emit itself. The solver enables a rule
when all of those encodings are legal and its prerequisites are already
derived. It settles capabilities in increasing total cost and uses
declaration order for ties. This gives three properties:

- Two rules that need each other cannot justify each other.
- A larger legal set never loses a capability.
- The same inputs always give the same derivation, ordered so that each
  step depends only on earlier steps.

A rejected policy gets the missing capabilities, the rules that were tried,
and the lowest forbidden word for each blocked encoding set. The check only
reads the BDD, so candidates can share one BDD across threads.

**The solver does not know what instructions do.** A result is sound only if
each rule matches a real emitter path, its encoding sets cover every register
and immediate that path can emit, and the emitter follows the chosen rule.
Rules must also leave enough scratch registers for their callers. When adding
real rules, test that every word the emitter produces for a chosen rule is in
the sets declared by that rule or its prerequisites. Keep the static legality
check on the final program.

Memory access needs care. `StoreComputed` means a store to an address held in
a register. A PC-relative store such as `STR rd,[pc,#imm]` provides only
`StoreFixed`, because it cannot follow a pointer. Loads and stores have
separate capabilities for each width.

Run `cargo test -p tailor-core capability` for the solver tests. They use
small ARM-like and RISC-V-like rule sets and compare random rule sets with an
independent fixpoint. They do not test either target's emitter.

ARM's rules (`lower::rules`) describe whole-image virtualization, the
fallback that always applies. Its emitter tries a native word at each step
and otherwise uses one fixed sequence of basis words; it never picks between
alternative primitive sets. The rules therefore partition the basis, one
rule per family (B EQ/CS/MI/VS/AL, unshifted AND/ADD/ADC/SBC/SUBS/MOV/MVN,
the five one-bit shifts, LDR/STR/LDRB/STRB `[rn,#0]`, the r12 register bank
and `MOV pc,rN`), plus derived constant, subtract, OR and XOR rules. ARM
viability is thus the same as the fixed basis check; the rules add named
diagnostics. `cargo test -p tailor-arm7tdmi lowering_rules` checks that the
rule encodings equal the basis and that a policy whose only store is
`STR rd,[pc,#imm]` lacks `StoreComputed(Word)`.
`every_fallback_lowers_within_the_rule_encodings` virtualizes over a
thousand data, memory, multiply, block, swap and branch words with only the
rule encodings legal.

## Measured results

| Target | Previous basis encodings | Smaller basis encodings | Reduction |
|---|---:|---:|---:|
| ARM state | 251,688,052 | 83,909,132 | 66.66% |
| RV32IM | 168,099,840 | 79,791,106 | 52.53% |

Forcing the entire smaller basis on the supplied single-cycle ARM netlist
reduced mapped area from **1,525.244 to 1,477.364** Nangate units compared
with the previous basis, a further **3.14%** reduction. The unrestricted
mapped core was **9,188.704**. The constrained hardware proof and remapping
passed.

The Ibex basis-only specialization mapped to **31,715.712** from
**31,779.286** Nangate units. This equals the prior fixed-width result.
The resource and field proofs timed out, so the hardware retains the
multiplier and the other unproved logic. The basis-only C/newlib smoke
program ran at **4,540 → 26,998 mapped cycles** with matching UART, exit
status and data memory. A separate `md5sum` search evaluated 2,133
policies in 30 generations under a 1.15× instruction cap and selected
the same fixed-width baseline.

### Embench

All eight target/workload combinations passed static ELF legality and
reference execution with matching exit status, output and final data
memory. Counts below are executed instructions, including startup and
library code.

| Workload | ARM previous basis | ARM smaller basis | RV32 previous basis | RV32 smaller basis |
|---|---:|---:|---:|---:|
| md5sum | 84,078,321 | 87,113,634 | 7,397,704 | 21,727,357 |
| matmult-int | 104,670,260 | 116,189,777 | 43,598,849 | 43,845,940 |
| picojpeg | 128,690,050 | 135,932,989 | 24,512,918 | 26,113,555 |
| statemate | 163,953,074 | 180,512,924 | 3,380,557 | 16,894,436 |

The basis-only ARM runs used the private register bank. Selective
policies can avoid that expense. For example, ARM `matmult-int` with ORR
and compound conditional B forbidden took **2,409,565 → 2,413,164
instructions** without virtualization. That policy alone mapped to
**9,210.782** against **9,188.704**. RV32 `picojpeg` with AUIPC and BGEU
forbidden took **2,895,355 → 4,186,560 instructions** in software replay.

Holding the RV32 policy fixed at no-M isolates the change in lowering.
Inferred spills reduced `matmult-int` from **32,274,137 to 28,517,337**
executed instructions and from **467 to 423 words**. For `picojpeg`,
the figures went from **9,190,395 to 8,153,905** instructions and
**5,632 to 5,111 words**.

Three ARM `matmult-int` searches per version used seeds 42, 97 and 2026
with a 1.15× executed-instruction cap and the same netlist and library.
The smallest design found with the previous basis had **5,290.208**
area units, **2,606,485** instructions, and **1,867** words. The
smallest with the new basis had **5,297.656** area units, **2,580,254**
instructions, and **967** words. This search traded a **0.14%** increase
in area for a **1.01%** drop in executed instructions and **48.21%**
fewer words. Both constrained hardware proofs and the new design's
mapped gate replay passed.

## Reproduce

Run `tailor inspect isa/basis.json` for ARM and
`tailor --target riscv inspect --policy isa/basis.json` for RV32.
Use the basis-only policy in each target's `rewrite` and `specialize`
commands. See [ARM policy coverage](isa.md) and the
[Ibex guide](riscv-ibex.md) for toolchain and netlist setup. The previous
basis measurements used `423fb81`.
