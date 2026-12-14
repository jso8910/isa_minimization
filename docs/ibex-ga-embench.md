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
