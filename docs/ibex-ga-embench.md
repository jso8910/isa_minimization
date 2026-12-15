# Ibex Embench GA comparison

Each workload used the normal `tailor --target riscv optimize` flow with
the pinned Ibex Small core and GCC/newlib. The only application input was
the Embench source directory. No hand-selected ISA policy was passed.
The optimization minimized Nangate mapped area under a 1.20× measured
cycle cap. TAILOR used the default seed, fast mapping, a 1,150-second
overall budget and a 310-second initial resource-proof budget.

For the area comparison, the same selected edits were remapped with
Yosys/ABC using the SKY130 Liberty bundled in the æSIP artifact. The
unrestricted baselines are 31,779.286 in Nangate and 156,672.762 µm²
of standard-cell area in SKY130. The cycle measurements use the original
Nangate flow.

æSIP reports 25 MHz iso-frequency Innovus place-and-route results under
a 1.2× latency cap. Its area improvements use a different, per-application
PDAG baseline. The approximate absolute æSIP areas below are the rounded
PDAG area multiplied by the reported remaining area fraction. TAILOR's
remaps share the cell library, but use a different physical flow,
compiler build and memory timing model. The absolute gap is informative
with those conditions. [æSIP evaluation and Table III](https://jerrygao.me/assets/papers/aesip.pdf#page=10)

## Results

| Workload | Selected area, Nangate | Reduction | Mapped cycles, original → selected | Selected area, SKY130 µm² | æSIP at 1.2×, approx. SKY130 µm² |
|---|---:|---:|---:|---:|---:|
| md5sum | 25,367.356 | 20.18% | 11,176,189 → 11,274,667 | 122,441.181 | 93,000 |
| statemate | 31,715.712 | 0.20% | fell back to the legal baseline | 156,418.768 | 90,700 |
| matmult-int | 31,715.712 | 0.20% | fell back to the legal baseline | 156,418.768 | 111,600 |
| picojpeg | 31,715.712 | 0.20% | fell back to the legal baseline | 156,418.768 | 114,400 |
| aha-mont64 | 31,715.712 | 0.20% | fell back to the legal baseline | 156,418.768 | 112,000 |
| nettle-aes | 31,715.712 | 0.20% | fell back to the legal baseline | 156,418.768 | not reported |

The `md5sum` policy excludes all M instructions, LUI and AUIPC. Its hardware
proof and mapped gate replay passed. The separate `verify` command was not
run on that directory.

The other five first runs ended with a gate-simulation timeout on the legal
baseline. They were repeated with a 620-second budget and `--no-rtl`, so
their candidate selection used interpreter instruction counts. The emitted
baselines then passed `verify`, including hardware proof and gate replay.

Finalist selection limited `statemate`. The search sorted finalists by
estimated area without applying the slowdown cap, and spent its budget on
a policy estimated at 4.2 times the original instructions. Its no-M policy,
estimated at no slowdown, was third and was never measured. An earlier
[no-M map](ibex-long-proofs.md) ran `statemate` with unchanged cycles at
25,369.218. For the other four workloads, every estimated low-area policy
exceeded 1.6 times the original instructions.

## ai-rewrite results

These runs use the `ai-rewrite` branch: the open genome, the
capability check, proof reuse and the corrected finalist order. Each
program ran `optimize` with `--budget 1200 --resource-proof-seconds 310
--pipeline-mapping fast --max-slowdown 1.2`, then a separate `verify`.
Four programs ran concurrently, each with `RAYON_NUM_THREADS=4`.

An earlier pass that ran eight programs at once is not reported here.
ABC proof jobs hit their wall-clock timeout 7 to 15 times per program,
so several programs fell back to the legal baseline. Concurrency affects
results through proof timeouts.

Every row passed `verify`: software, hardware equivalence and mapped gate
replay. Areas are mapped areas. Cycles come from simulating the mapped
Nangate netlist. SKY130 areas remap the selected edits with the æSIP
artifact's SKY130 Liberty. The unrestricted SKY130 baseline is
156,672.76 µm². The Nangate baseline is 31,779.286.

| Workload | Nangate area | SKY130 µm² | Cycles ratio | æSIP 1.2×, SKY130 µm² (Δ vs PDAG) |
|---|---:|---:|---:|---:|
| nsichneu | 25,161 (−20.8%) | 121,308 (−22.6%) | 1.000 | 89,834 (−3.3%) |
| huffbench | 25,277 (−20.5%) | 122,061 (−22.1%) | 1.009 | 90,410 (−0.1%) |
| slre | 25,277 (−20.5%) | 122,061 (−22.1%) | 1.000 | 90,772 (−2.5%) |
| md5sum | 25,300 (−20.4%) | 121,986 (−22.1%) | 1.009 | 93,032 (−0.5%) |
| statemate | 25,343 (−20.3%) | 122,454 (−21.8%) | 1.000 | 90,695 (−3.0%) |
| matmult-int | 28,999 (−8.8%) | 142,492 (−9.1%) | 1.117 | 111,630 (−8.5%) |
| aha-mont64 | 29,156 (−8.3%) | 142,362 (−9.1%) | 1.004 | 112,000 (0.0%) |
| tarfind | 30,466 (−4.1%) | 149,732 (−4.4%) | 1.000 | 112,520 (−3.0%) |
| edn | 31,716 (−0.2%) | 156,419 (−0.2%) | 1.000 | 112,632 (−1.2%) |
| picojpeg | 31,716 (−0.2%) | 156,419 (−0.2%) | 1.000 | 114,425 (−0.5%) |
| ud | 31,716 (−0.2%) | 156,419 (−0.2%) | 1.000 | 126,873 (−0.1%) |
| wikisort | 31,716 (−0.2%) | 156,419 (−0.2%) | 1.000 | 111,800 (−14.0%) |
| primecount | failed | | | 111,940 (−3.5%) |
| geomean, 12 | −10.8% | −11.7% | | (−3.1%) |

The æSIP column is computed from its Table III as PDAG area × (1 + Δ).
Its reductions are relative to PDAG, which is already ISA-pruned. Ours
are relative to the full RV32IM Ibex. The æSIP latency is a table latency
times block counts, not a gate simulation. The two SKY130 flows also
differ. Our absolute SKY130 areas average 1.33 times the æSIP areas. Most
of that gap is in the baselines: our full Ibex maps to 156,673 µm², and
their PDAG baselines range from 90,500 to 130,000 µm². This comparison
cannot attribute the gap without synthesizing their netlists with our
flow.

Limitations seen in these runs:

- edn, picojpeg, ud and wikisort keep multiply at the 1.2× cap. Each had
  15 ABC timeouts on field and precision proofs, so no edit beyond the
  legal baseline was certified. The reduction below fixes this for edn,
  ud and wikisort; picojpeg has not been rerun.
- primecount is missing from the Embench copy used here. The æSIP copy
  includes its own board support through a placeholder path and uses
  `CPU_MHZ`. After removing those includes and renaming the scale factor,
  TAILOR rejected the image with `invalid RV load range`.
- wikisort needs libm and a soft-float libgcc. The stock target config
  links neither. It ran with a local linker script that groups newlib
  `libc.a`, newlib `libm.a`, and the rv32im/ilp32 `libgcc.a` from a GCC
  16.1.0 riscv-tools install. The script is not committed because it
  names local paths.

## Sequential reduction before PDR

Diagnosis on the saved `edn` witnesses: the field-proof AIG had 1,378
flops and 1,418 logic levels, about the same as the `md5sum` witness.
The size of the cone was not the cause. On the same file, `fold; pdr -t`
ran past 200 s (the in-run timeout) and past 15 minutes offline, while
`fold; scorr; dc2; dretime -f; scorr; pdr -t` proved it in 18 s
(1,001 flops, 128 levels). The saved `ud` field proof took 47 s, and two
`md5sum` field proofs that had timed out took 18 and 20 s. These offline
times come from six concurrent ABC jobs. TAILOR now applies this
reduction to every taint and miter proof
([pipeline support](pipeline-support.md)). After that, precision attempts
still timed out because a 42 s phase cap left PDR about 15 s after the
witness build. The caps are now 120 s per attempt and 180 s per phase,
still limited to a quarter of the remaining time.

Same command, budget, concurrency and thread count as above, rerun with
the reduction and the larger caps. All four runs passed `verify`
(software, hardware equivalence, gate replay). Cycles come from
simulating the mapped netlist.

| Workload | Before, Nangate | After, Nangate | After, SKY130 µm² | Cycles ratio | Optimize s |
|---|---:|---:|---:|---:|---:|
| edn | 31,716 (−0.2%) | 29,087 (−8.5%) | 143,012 (−8.7%) | 1.012 | 956 |
| ud | 31,716 (−0.2%) | 31,628 (−0.5%) | 155,880 (−0.5%) | 1.031 | 966 |
| wikisort | 31,716 (−0.2%) | 28,999 (−8.8%) | 142,492 (−9.1%) | 1.023 | 828 |
| md5sum (control) | 25,300 (−20.4%) | 25,300 (−20.4%) | 121,986 (−22.1%) | 1.009 | 496 |

Every field proof in these runs proved. Nine precision attempts were
rejected and stay visible in the run logs. In 7, ABC found a violation of
the conservative taint model and the two-copy miter fallback did not prove
the edit. Two hit their timeout (edn finalist 2, attempt 2; ud finalist 2,
attempt 0). A first rerun with the reduction but the old 42 s caps had
every precision attempt time out for edn, ud and wikisort (3 each). It
gave the same edn, wikisort and md5sum areas, and 31,638.306 for ud. ud
keeps `mul`, `div` and `rem`, so the multiplier and divider stay. Its
three proved precision edits give the small gain. picojpeg was not rerun.


### Final suite

This pass reran all 13 programs on `ai-rewrite`, including the
sequential proof reduction ([pipeline support](pipeline-support.md)) and
the RISC-V loader and library fixes. It used the same command, 4
concurrent programs and `RAYON_NUM_THREADS=4`. wikisort links newlib libm
and a soft-float rv32im/ilp32 libgcc through the `libm` and `libgcc`
config fields. primecount comes from the æSIP artifact's Embench copy.
Its board-support includes were removed and `CPU_MHZ` was renamed to
`GLOBAL_SCALE_FACTOR`. All 13 runs passed `optimize` and `verify`:
software, hardware equivalence and gate replay. Some ABC proof jobs
still timed out, 0 to 2 per program. These failures are recorded in each
run's log and were not used. The table above is superseded.

| Workload | Nangate area | SKY130 µm² | Cycles ratio | æSIP 1.2×, SKY130 µm² (Δ vs PDAG) |
|---|---:|---:|---:|---:|
| nsichneu | 25,161 (−20.8%) | 121,308 (−22.6%) | 1.000 | 89,834 (−3.3%) |
| huffbench | 25,277 (−20.5%) | 122,061 (−22.1%) | 1.009 | 90,410 (−0.1%) |
| slre | 25,277 (−20.5%) | 122,061 (−22.1%) | 1.000 | 90,772 (−2.5%) |
| md5sum | 25,300 (−20.4%) | 121,986 (−22.1%) | 1.009 | 93,032 (−0.5%) |
| statemate | 25,343 (−20.3%) | 122,454 (−21.8%) | 1.000 | 90,695 (−3.0%) |
| primecount | 28,889 (−9.1%) | 141,847 (−9.5%) | 1.000 | 111,940 (−3.5%) |
| matmult-int | 28,999 (−8.8%) | 142,492 (−9.1%) | 1.117 | 111,630 (−8.5%) |
| wikisort | 28,999 (−8.8%) | 142,492 (−9.1%) | 1.023 | 111,800 (−14.0%) |
| picojpeg | 29,064 (−8.5%) | 143,062 (−8.7%) | 1.000 | 114,425 (−0.5%) |
| edn | 29,087 (−8.5%) | 143,012 (−8.7%) | 1.012 | 112,632 (−1.2%) |
| aha-mont64 | 29,156 (−8.3%) | 142,362 (−9.1%) | 1.004 | 112,000 (0.0%) |
| tarfind | 30,356 (−4.5%) | 149,301 (−4.7%) | 1.000 | 112,520 (−3.0%) |
| ud | 31,628 (−0.5%) | 155,880 (−0.5%) | 1.031 | 126,873 (−0.1%) |
| geomean, 13 | −12.5% | −13.4% | | (−3.2%) |

The caveats above still apply. Our absolute SKY130 areas average 1.30
times æSIP's, which reflects the different baselines and flows. ud keeps
`mul`, `div` and `rem` under the 1.2× cap. tarfind keeps most of the ISA.

### Alternative RISC-V lowerings

This pass reran five programs after the per-site recipe choice in
`targets/riscv/src/rewrite.rs` (see [fallback bases](fallback-basis.md)):
same command, budget 1200, 4 concurrent, `RAYON_NUM_THREADS=4`. All five
passed `optimize` and `verify` (software, hardware equivalence, gate
replay). Rejected proof batches, recorded in each log and not used: ud 1,
matmult-int 3, tarfind 5, aha-mont64 4, md5sum 0.

First, `tailor rewrite` measured the interpreter instruction ratio of
excluding one form at a time, before and after the change. Selected
ratios: aha-mont64 MULHU 2.18 → 1.12 (MUL partial products), slli 1.42 →
1.07, bltu 1.34 → 1.13; tarfind BNE 3.04 → 1.08, LUI 1.68 → 1.15, MULH
5.87 → 1.48; ud MUL 2.97 → 2.16, BNE 1.99 → 1.56; BEQ became excludable
(ud 1.19, others ≤ 1.01). MUL in matmult-int (10.2), tarfind (4.0) and ud
(2.2) and DIV in ud (6.0) stay far above the 1.2× cap, so these programs
keep the multiplier.

| Workload | Nangate area (Final suite) | SKY130 µm² (Final suite) | Cycles ratio (Final suite) | M kept |
|---|---:|---:|---:|---|
| aha-mont64 | 28,889 (29,156) | 141,847 (142,362) | 1.110 (1.004) | mul (was mul, mulhu) |
| ud | 31,605 (31,628) | 155,930 (155,880) | 1.000 (1.031) | mul, div, divu |
| matmult-int | 29,021 (28,999) | 142,442 (142,492) | 1.010 (1.117) | mul |
| tarfind | 30,356 (30,356) | 149,301 (149,301) | 1.000 (1.000) | mul, mulh |
| md5sum | 25,300 (25,300) | 121,986 (121,986) | 1.003 (1.009) | none |

aha-mont64 now drops MULHU (−0.9% Nangate, −0.4% SKY130). The other
changes are within ±0.1% and in both directions (matmult-int Nangate
+0.08%, ud SKY130 +0.03%); the md5sum control is unchanged. tarfind would
need MULH under about 1.2×, but the partial-product recipe still costs
1.48× there.
