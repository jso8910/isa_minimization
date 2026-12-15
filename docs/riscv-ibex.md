# RV32IM on æSIP's Ibex Small

The RISC-V target links at build time. ARM remains the default. RISC-V
accepts fixed-width RV32I or RV32IM with the ILP32 ABI, one hart, and
bare-metal C/newlib. Extension selection belongs to
`targets/riscv/src/isa.rs`. Compressed instructions, CSRs, atomics, float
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
Omit `libc` when GCC already selects the correct newlib archive.

```json
{"extensions":["I","M"],"gcc":"riscv32-unknown-elf-gcc","libc":"/path/to/libc.a"}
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

The GA preserves the base integer lowering basis and uses profiled visit
counts and approximate expansion costs. The slowdown cap bounds the
estimated instruction count during search. Infeasible designs are dropped.
Measured trials start with the smallest whole-form policy under the cap,
then follow estimated area, with estimates over the cap last. Up to three
designs reach proof and mapping. Finalists are rewritten before
mapping. A rewrite is rejected early if it executes more instructions than
the cap allows in original gate cycles. This is sound because the board
grants at most one 32-bit instruction fetch per cycle. With `--no-rtl`, the
cap applies to instruction counts. Each rejected design keeps its reason in
`candidate-N/rejected.txt`. `cargo test -p tailor-riscv trial` checks the
ordering. The selected image and the original must agree on output, exit
status and data/heap memory. Wider application-specific policies can pass
hardware specialization even when the software translator cannot lower a
site. The smaller fallback covers M, arithmetic and logic, direct predicates,
and PC-relative constants. It preserves native memory widths and trap
encodings. Removing an encoding outside these fallbacks can make
rewriting fail. See [fallback bases and measurements](fallback-basis.md).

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
