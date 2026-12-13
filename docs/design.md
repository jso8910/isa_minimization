# Changes from TAILOR snapshot 218760d

The new default command combines the Rust ISA and Z3 machinery with isaopt's linked-image translator, genetic search and netlist analysis. The modified GreenThumb dependency, subprocesses, generator and fork-specific tests were retired. No external optimizer or imported recipe database is required.

The ARM declarations in `src/arm32/definitions.rs` supply one decoder and effect model to both frontends and STOKE. The assembly frontend lives in `src/arm32/assembly.rs`. The executables and examples build the shared library. The verifier consumes the shared decoded program type through `src/decoded_program.rs`. The original experimental optimizer re-exports the shared program type for existing callers.

## Two rewriting paths

**Default workflow.** Compile with ARM GCC and installed newlib. Scan ELF mapping symbols, including library and cold code. The default flow uses the December 2026 Genus netlist with predicated NZCV writes fixed in hardware. The original ELF keeps the compiler's predicated flag writes.

The interpreter records fetches, predicate passes and loop costs. The ELF emitter, estimator and search scheduler use the same replacement selector. Backward liveness conservatively requires all state at unknown successors. Group sites by word and live mask. Keep legal instructions, try equivalent single words, proved cached bodies, bounded immediate pairs, then deterministic lowering. Redirect longer replacements out of line, preserving code addresses. Charge a fetch for the entry and charge the body and return on predicate passes. A failed native lowering triggers whole-image register virtualization. Estimates include a heuristic penalty for this case.

**Assembly example.** The original Clang/newlib source editing, assembly labels, spill retries, splitting and relinking remain available through `cargo run --example arm32_rewrite -- program.c --candidate candidate.json --workdir /tmp/arm-work`. Initialize the newlib submodule for this path. It uses TAILOR's candidate format, register templates and scratch rules. STOKE tries short windows and rechecks assembled text with Z3. Unsupported windows can still fail. This example bypasses GA admission and has its own template cache. The default workflow uses a separate exact-word cache and the general fallback.

## Search and reuse

The [STOKE implementation](../src/stoke.rs) changes an opcode, changes an operand, swaps slots or replaces a slot. Two slots can be inactive. Legal mutation buckets give symmetric proposals. The walk accepts improvements and probabilistically accepts regressions. First minimize live-output bit errors over edge cases and seeded probes, with credit for a value in the wrong register. Validate exact test matches symbolically, add counterexamples, then optimize fetch cost while keeping the best proved body. Unknown is a miss.

The ARM vocabulary covers unconditional flag-independent register arithmetic, logic, selected shifts, constants and multiplies. Memory, control flow, PC, SP, carry-dependent operations and flag writes stay outside stochastic search. These limits apply to search, not to the deterministic translator. The default workflow searches one original instruction at a time.

`.tailor/rewrites.json` keeps several bodies per concrete word and search observations. Reuse requires a subset of the proved live outputs and legal replacement words. Replay reconstructs the plan from `selected-rewrites.json`, checks ELF bytes and re-proves selected STOKE bodies in context. The persistent store is unnecessary for replay.

Every fourth generation, consider product and area leaders and designs near the cap. Estimate savings from up to six recent neighbors with the same step budget and opcode group. Compare word bits, liveness and a 64-probe legality signature. Rank by executed count times expected savings divided by search time, boosted by the square root of sharing count. Include misses, a prior and one exploratory attempt in ten. Similarity only orders searches. Every improvement reprices the archive, including discarded candidates. NSGA-II ranks estimated area, fetches and static words. Measure up to five finalists plus the reference. The default limits are 32 walks, 4096 proposals each, 500 ms per scheduled job and a one-hour overall budget. Time limits are cooperative.

## Hardware and checks

TAILOR fields compile as OR over forms, AND over fields and OR over allowed patterns. Both formats intersect the ARM base and must contain the complete fallback basis. One BDD governs translation, monitoring and hardware.

The original simulator, symbolic optimizer and SAT miter use the same Verilog parser. Source spans keep edits in source order. Both optimizers use the same Liberty cell and truth-table reader. The original optimizer and BDD optimizer still use different pruning algorithms.

Forward symbolic simulation bounds where each net may be zero or one. Backward sensitivity tracks observable values. Unknowns retain logic. Truth-table partitioning and shared OR trees detect implications such as B implying A in NAND(A, B). Only tie A high if every unmatched term is impossible. One group of compatible guards is precomputed for speed. Backward reachability counts shared cells once. Two matched ABC maps calibrate the estimate using retained full adders.

The paired-value proof checks every output and state input under legal words, with Yosys SAT fallback. Force SAT with `--sat`. This covers the commented netlist. Remapping trusts Yosys/ABC and replay checks reproducibility. The instruction monitor is separate. The environment must enforce legal fetches.

Default optimization and verification run both gate models with the external register file. The board compares fetch count after launch, exit status, UART output and globals/heap with the interpreter. `--no-rtl` skips gate simulation. Standalone rewrite runs the interpreter and selected proofs. Its software-only verification can also execute both images on the original gates. These tests cover the supplied workload. Deterministic lowering as a whole has no universal equivalence proof.
