# Changes from TAILOR snapshot 218760d

The new default command combines the Rust ISA and Z3 machinery with isaopt's linked-image translator, genetic search and netlist analysis. The modified GreenThumb dependency, subprocesses, generator and fork-specific tests were retired. No external optimizer or imported recipe database is required.

## C to ELF

Compile the program with ARM GCC and installed newlib. Scan ELF mapping symbols for instructions, including library and cold code. The December 2026 Genus netlist handles predicated NZCV writes in hardware. The original ELF keeps the compiler's predicated flag writes.

The interpreter records fetches, predicate passes and loop costs. One control-flow analysis per linked image supplies liveness for profiling, scheduling and translation. Unknown successors conservatively require all state. `tailor_core::liveness` builds the instruction graph and solves the fixed point for any target. `arm32/flow.rs` supplies ARM reads, writes and control flow. A differential test compares it with a frozen copy of the earlier ARM-only analysis (`cargo test -p tailor-arm7tdmi flow`). ARM operand effects used by STOKE share this decoder for register reads and writes. STOKE applies additional eligibility checks for its straight-line instruction subset.

The emitter, estimator and scheduler use one replacement selector. Keep legal instructions, then try single-word equivalents, proved cached bodies, bounded immediate pairs and deterministic lowering in that order. Longer bodies use out-of-line snippets with an entry and return branch. Nearby snippets in one basic block can share one merged body with a single entry and return; see [block-rewriting.md](block-rewriting.md). `--no-merge` disables it. Native lowering can save scratch registers and flags. The multiply loop saves incoming NZCV if live. Plain multiplies restore all four flags. Flag-setting forms restore C/V and compute N/Z from the final result under this backend's semantics. A native lowering failure retries the entire ELF with a private register bank. The cost estimate includes a heuristic penalty for that case.

The ARM effect definitions, candidate import, and sequential Z3 verifier come from the original TAILOR. `tailor export-candidate FILE` writes its maximal field format. The separate source-assembly rewriter, gate-count optimizer and experimental search are archived at `a685009`.

## Search and reuse

The [STOKE implementation](../crates/tailor-core/src/stoke.rs) changes an opcode, changes an operand, swaps slots or replaces a slot. Two slots can be inactive. Legal mutation buckets give symmetric proposals. The walk accepts improvements and probabilistically accepts regressions. First minimize live-output bit errors over edge cases and seeded probes, with credit for a value in the wrong register. Validate exact test matches symbolically, add counterexamples, then optimize fetch cost while keeping the best proved body. Unknown is a miss.

[`stoke_isa`](stoke-isa.md) derives a `Problem` from the shared ISA spec: the vocabulary comes from the forms and the policy, the tests run on the strict evaluator, the access sets come from effect analysis, and the proofs use the Z3 check. Use it with `--stoke-adapter generic`. Each target keeps its native adapter as the default, because the measured comparison shows regressions on some problems.

`stoke::search_with` also accepts a starting body, as STOKE's optimization phase does. The default workflow does not use it yet.

- The starting body is proved before anything else. If that succeeds, the walk minimizes cost at once. If it is refuted or unknown, the walk still starts there but never returns it. `Outcome::initial` records the verdict.
- A starting word outside the vocabulary needs mutation masks from `Problem::masks`, which also asserts that the word is legal. Otherwise the call returns `SeedError::Unsupported`. Added words join the pool before the mutation buckets are built, so proposals stay symmetric.
- A starting body longer than `slots` raises the slot count to its own length. It is never truncated.
- `cost_bound` returns only strictly cheaper bodies. Costs of one or less count as minimal, and empty bodies are never proposed.
- `restart` returns to the cheapest proved body, else the starting body, else a random body, after that many proposals without a new proof.
- `proof_limit` caps each proof. The engine checks the deadline before every proposal and proof but cannot interrupt an adapter, so `validate` must honor the `until` it receives.

The unit tests use a 9-bit machine state that is checked exhaustively. They pin the results and evaluation order of the original `search`.

Measured with the ignored test `measure_seeded_against_unseeded`, 200 seeds each, slots equal to the source length. For a 6-word source with a 3-word optimum, 20,000 steps with restart every 4,000 found the optimum in 94 of 200 seeded runs and 12 of 200 unseeded runs. At 100,000 steps the counts were 96 and 45. For a 5-word source with a 2-word optimum, 5,000 steps with restart 1,000 found it in 136 and 100 runs. At 100,000 steps both found it in all 200. Without restarts the seeded walk drifts from its start: 41 against 37 for the 6-word source at 100,000 steps.

The ARM vocabulary covers unconditional flag-independent register arithmetic, logic, selected shifts, constants and multiplies. Memory, control flow, PC, SP, carry-dependent operations and flag writes stay outside stochastic search. These limits apply to search, not to the deterministic translator. The default workflow searches one original instruction at a time.

`.tailor/rewrites.json` keeps several bodies per concrete word and search observations. Reuse requires a subset of the proved live outputs and legal replacement words. Replay reconstructs the plan from `selected-rewrites.json`, checks ELF bytes and re-proves selected STOKE bodies in context. The persistent store is unnecessary for replay.

Every fourth generation, consider product and area leaders and designs near the cap. Estimate savings from up to six recent neighbors with the same step budget and opcode group. Compare word bits, liveness and a 64-probe legality signature. Rank by executed count times expected savings divided by search time, boosted by the square root of sharing count. Include misses, a prior and one exploratory attempt in ten. Similarity only orders searches. Attempt records carry a cost-model version (`COST_MODEL`, 2 since block merging). Older records no longer inform scheduling; cached recipes stay usable because every reuse is rechecked. Every improvement reprices the archive, including discarded candidates. NSGA-II ranks estimated area, fetches and static words. Measure up to five finalists plus the reference. A policy that cannot express the program natively or through whole-image virtualization gets the maximal (infeasible) cost and never becomes a finalist. A finalist that fails the completeness check, translation, hardware or proof is skipped, and `rejected.json` records its policy, stage and reason. Failed final gate simulations stay in `gate-failure.json` in the trial directory. Setup failures (I/O errors, a missing or timed-out tool, an exhausted budget) abort the run instead, so a broken environment cannot pass as a run that kept the original design. When the original is selected after rejections, `report.md` says so, and says when every finalist was rejected. The fetch estimate charges an enumerated instruction pair only when the predicated entry branch is legal. Otherwise translation uses the guarded lowering, and the estimate charges that lowering instead. The default limits are 32 walks, 4096 proposals each, 500 ms per scheduled job and a one-hour overall budget. Time limits are cooperative.

### Open-ended genome

`search::run` searches subsets of the definition's preset rules and keeps a fixed basis. `search::explore` searches a larger genome built from any `isa::Definition` in [`genome.rs`](../crates/tailor-core/src/genome.rs):

- one toggle per form;
- one shared pattern per field: a value bitmap for fields of at most five bits, otherwise fixed and free bits;
- optional (form, field) overrides that replace the shared pattern inside one form;
- every preset rule as an on/off gene, so every preset policy is reachable.

The legal set is the OR over active forms of the form AND its field patterns, minus enabled presets. Field genes include register operands by default. `Options::fixed_fields` takes fields out of the search, for example registers. Global and implicit fields such as ARM `cond` belong to every form.

Seeds are the full ISA, the program minimum (observed forms and values, shared and per form), the anchor, each preset alone, greedily stacked presets, optional form-preset combinations and random genomes. If a program-minimum seed is not viable, the search tightens the full ISA toward it one gene at a time, using at most a quarter of the remaining time and nodes.

A caller-supplied viability closure replaces the fixed basis. Verdicts are cached per legal set. Repair widens patterns and reactivates forms so that every required word stays legal. Presets that would remove a required word are dropped. A nonviable child is blended toward its viable parent up to eight times, then discarded.

Candidates use only ordered containers and seeded xorshift, so equal seeds give equal results unless the deadline stops the search or truncates seeding. The node limit and deadline are checked before each candidate. Infeasible estimates (`u64::MAX` cycles) never enter the front. Policies are exported only for the front and the form probe, because on random ARM genomes export built about twice as many nodes as lowering. Export rebuilds the set from the emitted exclusions and fails unless `isa.restrict(policy)` equals the legal set.

ARM `optimize` uses `search::explore` by default, seeded with the program words. Viability is `lower::rules`: the capability rules of whole-image virtualization, which only ever emits the fixed basis, so a candidate is viable exactly when the basis stays legal and `admit` still holds for every finalist. Required words are the program words that virtualization under the basis cannot lower and, on the pipeline board, the reset branch `ea003ffe` and filler `e1a00000`. Register fields (`rn`, `rd`, `rm`, `rs`, `hi`, `lo`, `mul_rd`, `addend`) are held fixed. `search.json` records which search ran and why it stopped. Each proved pipeline trial is registered with `Model::register`, so a later stricter trial can reuse its certificate. `--legacy-search` runs the old `search::run`.

Test with `cargo test -p tailor-core genome`. The tests cover the preset superset, exact JSON round trips, repair, program-minimum coverage, a restriction presets cannot express, determinism, viability and infeasibility filtering, and the node limit. `cargo test -p tailor-core --release -- --ignored --nocapture measure_` prints throughput on `isa/arm.json`.

## Hardware and checks

TAILOR fields compile as OR over forms, AND over fields and OR over allowed patterns. Both formats intersect the ARM base and must contain the complete fallback basis. One function performs that check, and `verification.json` and `restricted-isa.md` report its result for the published policy. One BDD governs translation, monitoring and hardware.

The symbolic optimizer and SAT miter use the same Verilog parser. Source spans keep edits in source order. The hardware analysis uses Liberty cell areas and truth tables.

Forward symbolic simulation bounds where each net may be zero or one. Backward sensitivity tracks observable values. Unknowns retain logic. Truth-table partitioning and shared OR trees detect implications such as B implying A in NAND(A, B). Only tie A high if every unmatched term is impossible. One group of compatible guards is precomputed for speed. Backward reachability counts shared cells once. Two matched ABC maps calibrate the estimate using retained full adders.

The paired-value proof checks every output and state input under legal words, with Yosys SAT fallback. Force SAT with `--sat`. This covers the commented netlist. Remapping trusts Yosys/ABC and replay checks reproducibility. The instruction monitor is separate. The environment must enforce legal fetches.

[Logic optimization](logic-optimization.md) walks through the gate-removal decisions, the independent proof, and area measurement. [Pipeline binding](pipeline-binding.md) describes the sequential noninterference check and its binding.

Default optimization and verification run both gate models with the external register file. The board compares fetch count after launch, exit status, UART output and globals/heap with the interpreter. `--no-rtl` skips gate simulation. Standalone rewrite runs the interpreter and selected proofs. Its software-only verification can also execute both images on the original gates. These tests cover the supplied workload. Deterministic lowering as a whole has no universal equivalence proof.
