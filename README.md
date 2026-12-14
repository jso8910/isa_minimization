# TAILOR

TAILOR restricts a CPU’s ARM instruction set for a representative C program, rewrites the compiled ELF to use that subset, and verifies the specialized hardware. The quick start uses the supplied single-cycle core. For the seven-stage core, use the [pipeline workflow](docs/pipeline-support.md).

Run from this checkout. You need Rust 1.95, system Z3 with development files, ARM bare-metal GCC/binutils and newlib, Yosys with ABC, Verilator, a C++ toolchain, Bash and GNU timeout.

```sh
git submodule update --init examples/arm32/arm32_single_cycle
cargo build --release --locked --bin tailor
target/release/tailor optimize program.c --max-slowdown 1.2 -o results
target/release/tailor verify results
target/release/tailor rewrite results/restricted-isa.json other.c -o translated
target/release/tailor verify translated --software-only
```

Omit the cap to minimize mapped area times fetches. The cap selects the smallest verified area within the requested execution ratio. Search is heuristic and includes the original design as a fallback. Use a fresh output directory per program. Check `verification.json` before using artifacts.

- `restricted-isa.json`, `restricted-isa.md` and `instruction_legal.v` describe the allowed words.
- `core_specialized.v` is the edited design checked by the hardware proof. The single-cycle flow comments out removed gate instances. `core_resynthesized.v` is the ABC remap.
- `application_original.elf` and `application_rewritten.elf` include runtime and library code. `report.md` and `metrics.json` summarize the winner.
- `inspect POLICY` checks coverage. `specialize POLICY` emits and proves hardware only. Both accept existing TAILOR candidate JSON or Boolean restrictions. Use `tailor export-candidate candidate.json` to create a maximal field candidate for editing.

## Documentation

| Question | Read |
|---|---|
| How do I define a restriction? | [ISA fields, policies, and coverage](docs/isa.md) |
| How does TAILOR rewrite and select a program? | [Design and verification](docs/design.md) |
| Which gates get removed, what is proved, and how long does it take? | [Logic optimization](docs/logic-optimization.md) |
| How do I run or port a pipelined core? | [Pipeline specialization](docs/pipeline-support.md), [bindings and sequential proof](docs/pipeline-binding.md) |
| Which parts are specific to ARM? | [Porting](docs/porting.md) |
| What was measured and which work is cited? | [Results](docs/results.md), [attribution](docs/attribution.md) |

The earlier assembly tools and gate-count optimizer are available at `a685009`. Use the results associated with the checkout and core revision you are running.
