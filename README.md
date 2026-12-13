# TAILOR

The Rust tool specializes the supplied single-cycle ARM core for a representative C program. Run from this checkout. You need Rust 1.95, system Z3 with development files, ARM bare-metal GCC/binutils and newlib, Yosys with ABC, Verilator, a C++ toolchain, Bash and GNU timeout.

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
- `core_specialized.v` comments out gates. `core_resynthesized.v` is the ABC remap.
- `application_original.elf` and `application_rewritten.elf` include runtime and library code. `report.md` and `metrics.json` summarize the winner.
- `inspect POLICY` checks coverage. `specialize POLICY` emits and proves hardware only. Both accept existing TAILOR candidate JSON or Boolean restrictions. Use `tailor export-candidate candidate.json` to create a maximal field candidate for editing.

See [changes and verification](docs/design.md), [policies](docs/isa.md), [porting](docs/porting.md), [results](docs/results.md) and [credits](docs/attribution.md). The earlier assembly tools and gate-count optimizer are available at `a685009`. This branch uses one production pipeline.
