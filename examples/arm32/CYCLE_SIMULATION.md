# ARM32 cycle measurement

Add `--measure-cycles` to `arm32_rewrite` to run the original and rewritten linked ELFs on the same single-cycle Verilog RTL core. The command prints both cycle counts, their difference, and the final ELF path. It saves the original ELF as `WORKDIR/out/main.baseline.elf` and the simulator inputs under `WORKDIR/cycle-sim/`.
Progress messages indicate when Verilator compiles the harness and when each ELF runs and finishes.

```sh
CPATH=/home/jason/Research/cores/riscv/third_party/embench-iot/support \
  cargo run --example arm32_rewrite -- \
  /tmp/embench-matmult.c \
  --candidate /tmp/embench-matmult-candidate.json \
  --workdir /tmp/embench-matmult-work \
  --rewrite-instructions 4 \
  --measure-cycles
```

Initialize the pinned Verilog core with `git submodule update --init examples/arm32/arm32_single_cycle`. The host also needs `verilator`, `arm-none-eabi-readelf`, `arm-none-eabi-nm`, and `arm-none-eabi-objcopy`.

Path and limit options:

- `--cycle-core-dir DIR`: core RTL directory; defaults to `examples/arm32/arm32_single_cycle`.
- `--cycle-harness FILE`: testbench; defaults to `examples/arm32/cycle_tb.v`.
- `--cycle-netlist FILE`: use a supplied full-address `arm32_core` netlist in place of the core RTL.
- `--cycle-stdcell FILE`: standard-cell Verilog for `--cycle-netlist`; defaults to `DIR/NangateOpenCellLibrary.v`.
- `--cycle-limit N`: maximum executed program cycles; defaults to 10,000,000.
- `--cycle-halt-symbol NAME`: symbol marking completion; defaults to `_exit`.

A path option enables cycle measurement, so `--measure-cycles` can be omitted when passing one of those options. The provided harness counts one cycle per executed instruction from the linked ELF entry to the first arrival at `_exit`. It excludes a reset trampoline instruction. It initializes a 1 MiB byte memory from each ELF, checks that both runs return the same `r0`, and fails on timeout, an out-of-range PC, or an out-of-range data access.

The optimizer's current commented-out netlist has 8-bit `pc` and `bulkAddrResult` ports. It cannot run the linked ELF's full-address stack operations. `--cycle-netlist` checks for 32-bit ports and rejects this netlist before rewriting. Cycle counts reported without that flag use the original RTL core for both ELFs. A full-address synthesized netlist is needed to measure execution on the optimized core itself.
