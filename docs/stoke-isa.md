# Spec-driven STOKE adapter

`crates/tailor-core/src/stoke_isa.rs` implements `stoke::Problem` from the
shared `ISA` specification instead of hand-written target code. Both targets
can use it with `--stoke-adapter generic`. The default stays `native` on both
targets, because the measured comparison below shows regressions on some
problems.

## What the target supplies

`stoke_isa::Binding` holds the parts that the spec cannot provide:

- `live_out`: registers whose final values must match. Other registers may be
  overwritten.
- `scratch`: how many dead registers may be used as temporaries.
- `pc`: the `evaluator::PcConvention` used to step the body.
- `cost`: the cost of a body with a given number of words.
- `legal`: the words the target can place, normally a test against the policy
  BDD.

Both bindings are short. ARM uses all general registers named by `live`, plus
the PC and flags, which are always live. It allows one temporary, uses fetch
cost and allows two slots. Its `legal` also requires `stoke_arm::eligible`,
because database recipes are rechecked with that predicate. RISC-V treats
every register as live, allows no temporaries and uses one slot. This
matches its in-place replacement. Both bindings use the native step budgets
and proof limits: 4096 steps and 250 ms for ARM, and 640 steps, 75 ms and 50 ms
for RISC-V.

## How it works

1. **Source.** Each source word is decoded and passed through
   `effect_analysis`, and its effects are prepared for the strict evaluator.
   A word with unknown accesses, any memory access, a PC read or write, or
   effects that the evaluator rejects is out of scope. In that case the
   function returns `Unsupported` with the reason, and no search runs.
2. **Pool.** Every 32-bit form is enumerated over small per-field domains:
   - Register fields come from the source's reads and writes, the
     temporaries and register 0. Write fields use only the source's writes
     and the temporaries.
   - Immediate fields use 0, 1, all ones and each source immediate of that
     field name, with ±1, its complement and its negation.
   - Fields fixed by a form's top-level `when` conjunction use those values.
     Other selectors of at most 2 bits use every value. Wider selectors use
     the source's value, or 0 if the source has no such field.
   - Forms with more than 65,536 combinations are skipped and counted in
     `PoolStats::skipped_forms`.
   - A word stays in the pool only if it passes `legal`, decodes, has known
     accesses and is in scope. It may write only the source's outputs and the
     temporaries, and read only their registers. As a result, register 0
     stays only where the spec does not count it as a read, as with
     RISC-V `x0`.
3. **Mutation masks.** The first mask holds every bit outside the operand
   fields: opcode, condition, S bit and shift type. Each register or
   immediate field then gets its own mask. Words with the same form share
   buckets, so the engine's proposals stay symmetric.
4. **Error.** The engine starts with 12 test states: four corner-value
   states and eight seeded random ones. Each test runs the source and body on
   the strict evaluator with the target's PC convention. The error is the
   Hamming distance over live registers that either side may write, with the
   PC excluded. A correct value in the wrong register earns STOKE's
   wrong-register credit (Eq. 15). A body that the evaluator rejects gets a
   large error, never zero. Errors are memoized per body until a test is
   added.
5. **Proof.** A body with zero error goes to `Z3EquivalenceManager` with the
   binding's live-out registers. A counterexample becomes a new test. A
   timeout counts as `Unknown`, which means a miss. `stoke::search_with`
   returns only proved bodies.

`Context` keeps the ISA and a cache of admitted words across searches.
Effect analysis takes about 100 µs per ARM word, measured once with
`PreparedInstruction` and decoding taking 27 µs and 8 µs. Uncached words are
admitted in parallel with rayon. The cache does not change any result.

## Measured comparison

Measurements were taken on 15 December 2026 on the development machine, in
release mode, with one test thread. Run:

```
cargo test --release -p tailor-arm7tdmi compare_adapters -- --ignored --nocapture --test-threads 1
cargo test --release -p tailor-riscv compare_adapters -- --ignored --nocapture --test-threads 1
```

**ARM.** 14 problems at the database budget (4096 steps, 500 ms each), with
seeds 0 to 4. Each problem excludes the source's opcode or, for `mul`, the
multiply family. The table shows proved runs out of 5 and the best cost
in fetches.

| Source | Native | Generic | Generic pool |
|---|---|---|---:|
| `e0070093` mul, r14 dead | 5/5, 1 | 5/5, 1 | 3212 |
| `e0410002` sub r0,r1,r2 | 5/5, 1 | 3/5, 1 | 864 |
| `e2410001` sub r0,r1,#1 | 0/5 | 4/5, 4 | 450 |
| `e0813002` add r3,r1,r2 | 0/5 | 0/5 | 891 |
| `e0013002` and | 4/5, 4 | 2/5, 4 | 884 |
| `e1813002` orr | 1/5, 4 | **0/5** | 891 |
| `e0213002` eor | 0/5 | 0/5 | 891 |
| `e1c13002` bic | 5/5, 4 | 2/5, 4 | 891 |
| `e1e03002` mvn | 0/5 | 5/5, 4 | 492 |
| `e1a03202` mov lsl #4 | 0/5 | 5/5, 4 | 1092 |
| `e2833008` add #8 | 0/5 | 0/5 | 293 |
| `e3a03000` mov #0 | 3/5, 1 | 5/5, 1 | 173 |
| `e2633000` rsb #0 | 0/5 | 5/5, 1 | 173 |
| `e0813001` add r3,r1,r1, r14 dead | 5/5, 1 | 5/5, 1 | 1788 |

- Proved runs: native 28 of 70, generic 41 of 70.
- Problems with at least one proof: native 7, generic 10.
- When both adapters proved a problem, the best costs were equal.
- Time per proposal, measured as total wall time over all proposals with
  setup included: native 0.96 µs, generic 1.87 µs (1.95×).
- Generic loses `orr` entirely and has fewer proved runs on `sub`, `and` and
  `bic`.

**RISC-V.** 20 single-word problems with the source's operation excluded,
at the native budget. The seed is the source word.

- Proved problems: native 5 of 20, generic 5 of 20.
- Generic proves `slli x10,x5,1` as `add x10,x5,x5`, which native misses.
- Generic misses `slti x10,x5,0`, which native proves as `srli x10,x5,31`.
  That word is in the generic pool, but the 640-step walk did not reach it.
- Time per proposal: native 1.56 µs, generic 3.32 µs (2.1×). This includes
  building the pool on a cold cache.

**Decision.** Generic does not become the default on either target. ARM
loses proof success on some problems even though its total is higher, and
its time ratio is close to the 2× limit. RISC-V loses one problem and is
above 2×. Both remain available with `--stoke-adapter generic`. Since the
adapter was not adopted, no Embench end-to-end comparison was run with it.

## Tests

- `stoke_arm::tests::generic_finds_reverse_subtract`: `sub` becomes `rsb`.
- `stoke_arm::tests::generic_finds_add_of_complement`: `sub r0,r1,#1`
  becomes `mvn` plus `add` when both `sub` and `rsb` are excluded.
- `stoke_arm::tests::generic_never_returns_unproved_and_is_deterministic`:
  returns no body when no legal body exists. Two runs with the same seed
  give equal `Outcome`s, and any result is proved again by the native
  checker.
- `stoke_rv::tests::generic_finds_not_via_xori`: `sub` then `addi -1`
  becomes `xori x10,x5,-1`.
- `stoke_rv::tests::generic_finds_operand_swap_and_never_returns_unproved`.
- `stoke_rv::tests::generic_is_deterministic_per_seed`.

## Limits

- Register-to-register code only. Memory windows and PC-relative code are
  not supported. Such sources return `Unsupported`.
- Register identifiers must be below 128.
- Only 32-bit forms are enumerated.
- Domains are heuristic. A constant outside them is never offered, such as
  an ARM `imm8` other than 0, 1, 255 or a neighbour of the source's own
  value.
- The first search on a cold cache pays for effect analysis of every
  admitted word.
