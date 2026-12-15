# RV32IM on æSIP's Ibex Small

The RISC-V target links at build time. ARM remains the default. RISC-V
accepts fixed-width RV32I or RV32IM with the ILP32 ABI, one hart, and
bare-metal C/newlib. Extension selection belongs to
`targets/riscv/src/isa.rs`, which builds the policy forms from the
specification in `targets/riscv/src/definitions.rs`. Compressed instructions, CSRs, atomics, float
hardware, interrupts, and self-modifying code are outside this profile.

## Reproduce

Use the [æSIP artifact at 30120e35](https://github.com/CrucibleComputingGroup/aesip/tree/30120e35f965ce328eb84833422a2426eca06ca3)
and the [Ibex revision 8d171a16 used by its simulation harness](https://github.com/lowRISC/ibex/tree/8d171a16d013fd31f5486b5af0a83c935687d9cc).
The artifact wrapper selects the fast multiplier, 32 GPRs, and no
writeback stage, branch predictor, or instruction cache. The elaborator
creates a build-local compatibility wrapper for two unavailable,
disabled register-file parameters and an unused output.

The measured toolchain used GCC 16.1.0, Slang-enabled Yosys 0.71+211,
Yosys 0.66 for mapping, ABC 1.01, and Verilator 5.054.

Install RISC-V GCC with a compatible newlib, Yosys with the Slang
frontend for elaboration, Yosys/ABC for proof and mapping, and Verilator
for gate simulation. An RV32GC/ILP32D libc cannot be used. If the
toolchain has the wrong default multilib, provide the archive explicitly.

```sh
mkdir -p target/ibex
YOSYS_SLANG=/opt/oss-cad-suite/bin/yosys \
  bash targets/riscv/ibex/elaborate.sh /path/to/ibex /path/to/aesip target/ibex/core.json
cargo build --release --locked
```

Put the compiler and extension choices in `target/ibex/target.json`.
Omit `libc` when GCC already selects the correct newlib archive. An
optional `core` section selects implementation-defined behavior: the default
`testbench` profile (used for every result here) or a `machine` profile with
Zicsr, MRET, M-mode traps and custom CSRs. See
[core-defined behavior](porting.md#core-defined-behavior). The Ibex binding
and hardware proofs do not cover CSRs yet.

```json
{"extensions":["I","M"],"gcc":"riscv32-unknown-elf-gcc","libc":"/path/to/libc.a"}
```

Programs that use floating point or `<math.h>` (wikisort) also need newlib's
`libm.a` and a soft-float libgcc for rv32im/ilp32. Name them with the optional
`libm` and `libgcc` fields; `libgcc` replaces `-lgcc`. See
[libraries for floating-point programs](porting.md#libraries-for-floating-point-programs).

```json
{"extensions":["I","M"],"libc":"/path/to/libc.a","libm":"/path/to/libm.a",
 "libgcc":"/path/to/gcc/riscv64-unknown-elf/16.1.0/rv32im/ilp32/libgcc.a"}
```

The evaluated archive was built from newlib revision
`9e09d6ed83cce4777a5950412647ccc603040409`. Configure it out of tree
with `--target=riscv32-unknown-elf --disable-multilib --disable-libgloss
--disable-newlib-supplied-syscalls --enable-newlib-nano-malloc` and
`CFLAGS_FOR_TARGET="-march=rv32im -mabi=ilp32 -Os -mno-relax"`.
With GCC 16 and this newlib snapshot, build `libc.a` in the configured
target's `newlib/` directory using the same flags plus
`-std=gnu17 -Wno-error=implicit-function-declaration`.
Use a compatible libgcc if an application pulls in compiler helpers.

```sh
tailor=target/release/tailor
core=target/ibex/core.json
lib=examples/NangateOpenCellLibrary_typical.lib
cfg=target/ibex/target.json

"$tailor" --target riscv --target-config "$cfg" optimize /path/to/embench-iot/src/md5sum \
  --core "$core" --lib "$lib" --budget 600 --max-slowdown 1.15 -o target/ibex/md5
"$tailor" verify target/ibex/md5 --core "$core" --lib "$lib"
```

For a stand-alone rewrite, use `rewrite path/to/app.c --policy policy.json
-o target/ibex/rewrite`. For a manually selected hardware policy, use
`specialize --policy policy.json --core "$core" --lib "$lib" -o target/ibex/variant`
and optionally `--application path/to/app.c`. A policy can use any defined
field and combine predicates. For example, this policy excludes odd
`rs2` numbers in the low-product multiply form.

```json
{"exclude":[{"all":[{"form":"mul"},{"field":"rs2","mask":1,"eq":1}]}]}
```

For a longer proof run, use `--budget 1200 --resource-proof-seconds 1000`.
The override gives the resource-removal proposals a shared allowance.
Each attempt gets a share of the remaining allowance. TAILOR reserves
at least 120 seconds of the hardware budget for later stages. The
default still uses one third of the remaining hardware budget, capped
at 100 seconds. Taint proofs for handshake bindings use ABC's
abstraction-refinement mode on the same sequential witness. Without `--no-rtl`, a single application specialization
also reserves time for gate simulation.

## Software

GCC links an RV32 ELF with separate code, data and snippet regions. The
rewriter preserves original PCs. It keeps legal words, applies trivial
arithmetic identities, then tries a bounded one-word STOKE search with
a Z3 register-result proof. Remaining M and optional immediate arithmetic sites branch to RV32I
software sequences that preserve the live register file and use a private ABI
stack frame. The integer division sequence handles signed overflow and
division by zero. `rewrite-witnesses.json` records the STOKE replacements
so verification can check the exact output independent of search timing.

`rewrite-provenance.json` records the rewriter version
(`rewrite::REWRITER_VERSION`, bumped whenever the emitted ELF can change for
the same input and witnesses), the package version and the STOKE adapter.
`verify` replays with the recorded adapter. If the replayed ELF differs from
the saved one, verification fails. It reports `stale` when the saved version
is different or missing (runs saved before provenance existed), and
`mismatch`, a determinism bug, when the versions agree. In both cases it also
runs the saved rewritten ELF and records in `verification.json` whether it is
legal and matches the original's stdout, exit status and final data memory.
That check is labelled separately and never makes the run count as verified.

The loader accepts load segments only in board RAM (`0x10000..0x200000`), data
only in `0x50000..0x7f000`, and code only at `0x10000` and `0x80000`; an error
names the segment and its range. GNU ld emits a zero-size data `PT_LOAD` at
address 0 when a program has no globals (primecount); it occupies no memory and
is skipped.

`optimize` searches with `search::explore` over per-field patterns, form
toggles and presets (see [design](design.md)). The program's words seed the
program minimum. Required words stay legal in every candidate: the NOP and
every program word the rewriter has no stub for (loads, stores, JAL, JALR,
ADDI, system and fence words, and any word placed in the snippet region).
In-place and STOKE replacements are not relied on. Register fields `rd`,
`rs1` and `rs2` get no pattern genes, because stubs use guest registers
natively; presets may still restrict them.

A candidate is viable when `isa::lowering_rules` (solved by
`capability.rs`) derives every capability the stubs use. The basis rules
are ADDI, ADD, AND, SRL with any operands, `xori rd, rs1, -1`, BEQ, JAL
with `rd = x0`, and LW/SW based on x2 (spill slots). This is the old fixed
basis minus encodings only the guest program uses (JALR, linking JAL,
byte/half and non-SP memory access, ECALL, EBREAK), which remain legal only
where the program contains them. Alternative rules let a policy drop a
basis word when another recipe covers it: `bne-jump` (BEQ as BNE over a
JAL), `sub-not` (complement as `sub rd, x0, rs; addi rd, rd, -1`), and
`lui-constant` / `slli-constant` for constants. A policy without `sw rs2,
imm(x2)` is rejected. `cargo test -p tailor-riscv lowering_rules` checks
that, `every_fallback` checks that every stub lowers using only the basis
rule encodings, and `alternative_rules` that each alternative replaces its
basis rule in the solver and in the emitter.

The emitter picks, per site, the cheapest recipe whose words are all legal
(`rewrite.rs`; details in [fallback bases](fallback-basis.md)): in-place
single-word identities (operand swaps, x0 and equal-operand cases, `slli
rd, a, 1` as ADD, BNE/BEQ against x0 as BLTU/BGEU with x0 and back);
MULH/MULHSU/MULHU from four MUL partial products when MUL is legal; an
operand swap that runs the multiply loop over the unsigned smaller operand
when BGEU is legal; inverse branches over a JAL; the shortest of the
constant recipes; and a taken branch exit that jumps straight to the guest
target when the stub has no frame. The rules do not model register
pressure: a stub renames each live scratch register it writes to a dead
register it does not name (keeping every word legal) and spills only the
rest.

Spill elision uses `tailor_core::liveness` over the original image
(`targets/riscv/src/liveness.rs`). Register reads and writes come from the
RV32IM definitions via `effect_analysis`; control comes from the encoding.
x0 is untracked. JAL with a link is a call analyzed through its callee,
JALR with a link is an indirect call, and other JALRs (returns), ECALL,
EBREAK, MRET, Zicsr words, undecodable words and edges leaving the text
make every register live. No ABI is assumed. A scratch register dead on every successor of the
site is neither saved nor restored. An operand reloaded from its slot is
still stored. This is sound because each stub only clobbers registers that
the original program overwrites before reading, so other stubs see the same
liveness. Renaming is sound for the same reason: the replacement register
is dead after the site and unused by the stub, and guest operands, the
destination, x0 and SP are never renamed. With no dead register the stub is
unchanged. The search estimate prices each (word, dead set) pair with the
same emitter, so static stub sizes in the estimate match the rewrite
(`estimated_words_equal_the_emitted_stubs`). Executed instructions are the
stub size for straight-line and branch stubs (both exits charged) and
per-family loop estimates for the shift, multiply and divide loops; those
are estimates, not measurements. Tests: `cargo test -p
tailor-riscv liveness` (lifting against hand-written effects) and
`dead_scratch` (shorter stub, live scratch kept, interpreter equivalence).
Unsupported sites fail with the operation, word and address.
`--legacy-search` restores the old fixed-preset `search::run`, which keeps
the whole `basis_mask` basis legal, for comparison. `search.json` names
the search used and lists rejected and infeasible counts.

Measured on Embench `statemate` (RV32IM, `--budget 1200
--resource-proof-seconds 310 --pipeline-mapping fast --max-slowdown 1.2`):
the search evaluated 2,015 genomes (1,221 nonviable) and converged. All
three finalists were proved by taint and passed software and gate checks.
The selected design maps to 25,343.15 (legal baseline 31,715.712), with
11,657,038 gate cycles before and after. `verify` replayed the proof and
gate simulation. Before this search the same run fell back to the legal
baseline.

The search uses profiled visit counts and approximate expansion costs. The
slowdown cap bounds the estimated instruction count during search.
Infeasible designs are dropped.
Measured trials start with the smallest whole-form policy under the cap,
then follow estimated area, with estimates over the cap last. Up to three
designs reach proof and mapping. Finalists are rewritten before
mapping. Each proved finalist is registered with the pipeline model
(`Model::register`), so a later, stricter finalist starts from its
certificate and only rechecks what the subset relation strengthens. If a
stricter policy's final mapping comes out larger than the reused
certificate, the measured area is reported, `area-above-floor.json`
records the difference, and the smaller earlier result stays selected. A rewrite is rejected early if it executes more instructions than
the cap allows in original gate cycles. This is sound because the board
grants at most one 32-bit instruction fetch per cycle. With `--no-rtl`, the
cap applies to instruction counts. Each rejected design keeps its reason in
`candidate-N/rejected.txt`. `cargo test -p tailor-riscv trial` checks the
ordering. The selected image and the original must agree on output, exit
status and data/heap memory. Wider application-specific policies can pass
hardware specialization even when the software translator cannot lower a
site. The smaller fallback covers M, arithmetic and logic, direct predicates,
and PC-relative constants. Removing an encoding outside these fallbacks
that the program uses can make rewriting fail, which the required words
prevent during search. See [fallback bases and measurements](fallback-basis.md).

## Hardware

The binding declares request/grant/response queues and their depth.
The sequential proofs allow arbitrary bus stalls, check original
live-decode legality as an environment contract, and compare bus requests,
architectural register effects, redirects and protected controls. The
environment must supply legal words at aligned live decode addresses
and drive a legal word on the instruction bus in idle and error cycles.
The board supplies NOP padding and monitors bus legality. Ibex still
implements its hardware compressed decoder. The fixed-width contract
applies to the executable and the instruction stream.

For a raw instruction bit fixed by every word in the policy, a BDD checks
each pin substitution directly. Equal inputs imply equal combinational
outputs and next state at each edge. The same pipeline engine tries
additional field/resource edits with sequential proofs. An inconclusive
proof leaves the associated logic in place. The protected control
partition remains identical after mapping. The structural audit checks
for unreferenced mapped cells outside that partition. Finding a global
minimum requires stronger optimization than these checks supply.

The mapped board uses deterministic back-pressure on both buses and
compares UART, exit status, and the final data/heap region. Reported
cycles include startup and C-library code. The output directory contains
the legal-encoding monitor, specialized source and mapped Verilog,
policy, ELFs, proofs, and failed candidate logs.

See [long-proof results](ibex-long-proofs.md), [initial measurements](riscv-ibex-results.md),
[porting](porting.md) and [attribution](attribution.md).
