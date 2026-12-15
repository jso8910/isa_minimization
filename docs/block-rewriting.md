# Block rewriting (trampoline merging)

Code: `targets/arm7tdmi/src/window.rs`, used by `translate` and `estimate` in
`targets/arm7tdmi/src/rewrite.rs`. Enabled by default. `--no-merge` turns it off.

## Problem

Without merging, each illegal instruction that needs more than one word gets
its own trampoline: an entry branch in the text, the out-of-line body (spill,
lowering, reload) and a return branch. Two such sites a few words apart in
one basic block pay for two entries, two returns and often a reload that the
next site immediately spills again.

## Algorithm

1. **Candidate runs** (`window::runs`, policy independent). Use the core CFG
   (`tailor_core::liveness` through `arm32/flow.rs`). A run is a maximal
   sequence of at least two instructions in one static basic block. Each one
   has `Control::Next` and neither reads nor writes PC. Only the first may be a
   leader or branch target. The startup word at `TEXT` is excluded.
2. **Parts.** Each site keeps its standalone choice (`choose`): in-place words
   (legal, single-word substitute, one-word recipe) are *copies*. Pairs,
   multi-word recipes and lowerings are *slots*.
3. **Greedy window** (`window::build`), deterministic, from the first slot at
   or after the end of the previous window. Later slots join while at most
   `MAX_GAP = 2` copies separate them. A slot cannot join if it uses condition
   NV, its replacement contains a non-relocatable word, its lowering fails
   unguarded, or a skip branch it needs is illegal. Windows need two slots.
4. **Body.** The first slot's replacement is generated exactly as its
   standalone trampoline (same predicated or guarded entry). The return
   branch of every snippet is dropped, copies are placed between them, and
   one return branch to the word after the last slot ends the body. A
   conditional later slot is preceded by `B<inverse cond>` over its body,
   because it has no predicated entry inside the body.
5. **Shared spill.** If an unconditional lowering immediately follows another
   one with no copies between, the leading spill stores `STR rk,[sp,#-(128+4k)]`
   of registers that the previous snippet has just reloaded from the same slot
   are removed: register and slot already agree. This is skipped when any branch
   in the body targets the reload run (for example the skip around a
   conditional slot) or the leading store run. The snippet is regenerated at
   the shifted address so every encoded displacement stays correct.
6. **Entries.** Only the first slot's text word branches to the merged body.
   Every later slot keeps its own standalone trampoline. An entry into the
   middle of a window still runs correct code. That includes an indirect jump
   the CFG cannot see, and the fallthrough after a conditional first slot whose
   predicate fails.

The audit binds the ELF to the plan as before. Pairs copied into a merged body
are added to the set proved by Z3. Replay reads `rewrite-options.json`
(`merge_windows`), which `optimize` copies with the selected trial, to rebuild the identical plan. Output directories without
that file predate merging and replay unmerged.

## Cost estimate

`estimate` replays the same greedy choice on each candidate run, at the probe
address the standalone estimate uses. Static words: the body replaces the
first slot's trampoline exactly. Fetches: per run of the body the saving is
counted only for unconditional later slots: entry branch, previous return and
the dropped spill stores (`2 + dropped`). Conditional later slots count zero.
Their skip replaces the entry, and the saved return depends on the predicate.
The body runs `taken` times for a predicated or guarded first slot and
`fetched` times for an unconditionally entered recipe. The estimated saving is
therefore a lower bound on the measured one. The GA sees the saving. Static
words usually grow, because later slots keep their trampolines.

The rewrite database versions attempt records (`COST_MODEL = 2`). Records
written before merging deserialize as version 0 and no longer inform search
scheduling. Recipes are context-free (word, live set, body) and every reuse is
rechecked, so they stay valid.

## Tests

`cargo test -p tailor-arm7tdmi merged_windows` compiles a C program with
adjacent `MUL`s, a copied word, a conditional `MULGT` and an indirect `BX` into
the second slot. With `MUL` illegal it checks that:

- merged and unmerged images give the original interpreter result;
- the estimate's static words equal the emitted image in both modes;
- the same sites are patched in both modes;
- the estimated fetch saving is positive and at most the measured one.

The `--no-merge` output was compared with the pre-merge binary on five Embench
programs (below). The rewritten ELFs are byte-identical except for GCC's random
temporary object name (`ccXXXXXX.o`) in the symbol table. The two compiles
differ there as well.

## Measurements (2026-12-15)

`tailor rewrite isa/no-multiply.json <embench>/<bench> --no-cache --searches 0`,
with and without `--no-merge`. STOKE searches were disabled so only merging
differs. Fetches are interpreter-measured instructions. Words are text plus
snippets. Every run passed differential interpreter execution and the plan
audit. Gate-level simulation was not run.

| Benchmark | Fetches, unmerged | Fetches, merged | Change | Words, unmerged | Words, merged | Windows (slots) |
|---|---:|---:|---:|---:|---:|---:|
| crc32 | 31,370,359 | 31,370,359 | 0 | 233 | 233 | 0 |
| md5sum | 2,491,272 | 2,491,272 | 0 | 543 | 543 | 0 |
| matmult-int | 23,746,677 | 23,746,677 | 0 | 463 | 463 | 0 |
| edn | 56,105,268 | 55,272,912 | -1.48% | 1,447 | 1,730 | 8 (19) |
| sglib-combined | 4,128,824 | 4,128,824 | 0 | 1,360 | 1,360 | 0 |

Under this policy, four of the five programs have no two trampoline sites
close enough in one block, so the result is unchanged. edn's multiply-heavy
loops gain 1.48% fewer fetches at a cost of 19.6% more static words. Averaged
over the five programs this is a 0.30% fetch reduction. The gain is small and
specific to dense illegal code.

End-to-end optimization of crc32 (`--budget 600 --no-cache --max-slowdown 1.2`):

| Mode | Mapped area | Gate-measured fetches | Words | Windows (slots) | `tailor verify` |
|---|---:|---:|---:|---:|---|
| merged (default) | 5,162.262 | 3,484,166 | 357 | 1 (3) | passed |
| `--no-merge` | 4,953.186 | 3,484,210 | 359 | 0 | passed |

`--no-merge` reproduces the previously measured 4,953.186 exactly. With
merging, the window-aware fetch estimate changed the search trajectory and the
selected policy has 4.2% more mapped area for 44 fewer fetches. The objective
is minimum area under the 1.2x cap, so this run is a regression. It is one
seed on one program, so it does not show whether merging helps or hurts the
search in general. Compare both modes before relying on merging for area.

## Limitations

- Windows stop at block leaders, calls, PC reads and writes, and at NV.
- Learned recipes and pairs in a window are copied unchanged. Only
  lowering-to-lowering spills are shared. Flag save and restore is not shared.
- Static words grow because later slots keep their trampolines.
- The fetch estimate is a lower bound per window. Its base (per-instruction)
  model is unchanged.
