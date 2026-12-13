# Porting TAILOR

Only 32-bit ARM state on the supplied ARM7TDMI-style core has an end-to-end backend. [ISA coverage](isa.md) describes its supported forms. A different JSON file alone cannot provide executable semantics.

| Files | What a port must supply |
|---|---|
| `isa/arm.json`, `src/bin/tailor/isa.rs` | Form masks, shared slices, reserved encodings, backend ID, search rules and synthesis anchor. |
| `src/arm32/definitions.rs`, `src/arm32/stoke_arm.rs` | TAILOR's register identifiers, decoder, symbolic effects, concrete probes, vocabulary, legal operands and live outputs. |
| `src/arm32/{arm,flow,lower}.rs` | Execution, PC and flag behavior, control flow, liveness, ABI, scratch convention and constructive fallback. |
| `src/arm32/program.rs`, `runtime/{start.S,link.ld,board.c}` | Compiler, ABI, ELF mapping symbols, relocation strategy, memory map, syscalls and I/O. |
| `src/bin/tailor/{rewrite,superopt,database}.rs` | Single-word identities, pair proofs, branch layout, costs and ARM-specific legality probes. Use a new database for each port. |
| `src/arm32/{assembly,scratch_replacements}.rs`, `examples/arm32/` | Optional assembly frontend, register templates, toolchain, source mapping, spill and scratch support. |
| `src/bin/tailor/{hardware,probe,proof,rtl}.rs`, `runtime/{model.sh,cycle_tb.v}` | Hardware bindings, state pins, ports, external register file and memory interface, timing, top module and mapping calibration. |
| `src/{parser,stdcell_library}.rs` | Shared Verilog connectivity, source spans and Liberty cell models. |
| `src/bin/tailor/{main,search}.rs`, tests and policies | Bind the new backend, define measured objectives and change the application and hardware fixtures. |

The stochastic walk in `src/stoke.rs` is independent of ARM effects. The BDD, field compiler and policy interface currently assume 32-bit words. A new word width requires changing those too. No second ISA has been validated.

## A different ARM core

Pass matching `--isa`, `--core` and `--lib` options to optimization and verification. Check PC offsets, conditional writes, rotations and shifts against the new hardware. The Embench board requires 32-bit `pc` and `bulkAddrResult` ports. Set `AWIDTH` to 32 before elaborating `arm32_core` in Genus. Use `scripts/check-flags.sh path/to/core.v` to test the netlist’s NZCV gating with Icarus Verilog. The parser expects one flat non-ANSI top with named scalar pin connections and truth tables of up to six inputs. Review the full-adder calibration and state boundaries. Adapt the Verilator harness for any changes to the external interface.

Use deterministic, aligned, single-threaded bare-metal C. The entry point is 0x10000. The heap ends below 0xe00000. The initial stack descends from 0x1000000 and needs 192 bytes below live SP for spills. Translated snippets start at 0x1000000. Input returns EOF. UART and exit registers are at 0xffff0000 and 0xffff0004. Self-modifying code, asynchronous interrupts, externally observed intermediate stores and a full OS are outside this model. Gate tests check the supplied execution and can expose deviations from architectural shifter or flag behavior.
