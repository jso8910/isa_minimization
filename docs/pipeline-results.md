# Pipeline results and comparison

## What was compared

TAILOR uses the seven-stage scalar ARM core at `3ca38de`, the existing ARM
compiler and Embench harness, and Yosys/ABC with the Nangate typical
library. The area figures exclude instruction and data memories and
include the pipeline's internal register file. The single-cycle figures
from the corrected-core sweep exclude its separate register file. Compare
each specialized area to its own matched baseline.

The pre-extension control used the scalar re-export of the mapped pipeline.
With fetch legality at the combinational cut, the no-multiply attempt kept
all 34,742 cells and retained matched area of 40,398.218. The pipeline flow
uses word-level Yosys JSON and a protected hierarchy, so its matched
baseline has a different mapping. Compare reduction ratios within each flow.

## Fixed no-multiply specialization

The final matched map shrank from **37,550.954 to 26,300.484** Nangate
area units, a **29.96%** reduction. The independent PDR certificate
proved all four partial products, both row sums, and the final accumulation
adder could be removed. The seven cells were discovered from coarse
operator and connectivity information without hand-written payload groups.
Hardware-only replay reproduced the mapped netlist and the area.

The mapped audit counted 22,730 cells outside the protected partition
before specialization and 13,685 afterward. Every cell in the
6,138-cell protected partition is byte-identical in the mapped JSON
before and after specialization. The audit found zero unreferenced
cells outside that partition in either map. It follows structural paths
across flops. Reachable gates can still be semantically redundant for
some legal traces.

The `no-rotate-bit6` policy retains multiply. The solver found a
counterexample to the attempted multiplier removal, and the successful
specialization kept the datapath at the baseline area. This is a
field-level legality and proof regression. The pipeline search does
not yet split a shared operator into narrower field-dependent logic.

## Software and hardware methods

| | TAILOR single-cycle | TAILOR pipeline | æSIP |
|---|---|---|---|
| Software | C/newlib ELF, deterministic lowering and local proved rewrite search | Same ELF rewriting and search, with measured cycles for mapped finalists | Synthesized rewrite rules, equality saturation within basic blocks and program-level ILP extraction |
| Hardware | BDD forward and backward propagation, followed by a matched state-cut equivalence check | Resource proposals on elaborated RTL, sequential noninterference and a preserved hazard-control partition | ISA, data and timing assumptions, ABC sequential resubstitution and stuck-at redundancy checks |
| Restricted inputs | Boolean predicates on ARM encoding fields and a required constructive fallback basis | Same ARM policy and legal speculative fetch contract | Restrictions derived from the selected program variants and memory configuration |
| Evaluation | Corrected ARM core in Nangate, one cycle per instruction | Seven-stage ARM core in Nangate, fixed-latency mapped gate cycles | RV32IM Ibex and Rocket, different workloads and constraints, with iso-frequency physical measurements for reported implementations |

æSIP's Table III reports geometric-mean minimum-area improvements over
the already specialized PDAG baseline of 5.9% at 1.2× latency and 17.0%
without a latency cap in SKY130. Table III's matched `matmult-int`
entries are 8.5% and 24.0%, and `md5sum` has a 0.5% reduction in both
cases. Figure 13 reports 13.0% at the 1.2× cap and 24.6% uncapped on
the five-stage Rocket core, relative to its Rocket baseline. The paper
reports 1.07× latency for the capped Rocket result. The Ibex and Rocket
numbers use different denominators. None of these represent a direct
head-to-head area comparison with the ARM design. [æSIP, §IV-C, Table III, and Fig. 13](https://jerrygao.me/assets/papers/aesip.pdf#page=8)

The strongest experimental distinction here is the proof boundary. TAILOR
proves that a concrete group of arithmetic outputs can vary arbitrarily
without changing any protected controls, architectural state, or enabled
memory event under the allowed fetch sequence. This proves the whole
resource group dead without manually listing its pipeline payload flops.
æSIP's node-level pass and global rewrite selection cover a broader set
of optimizations. TAILOR's mapped cell sweep reports dangling logic and
preserves the hazard partition. It does not certify that every surviving
cell is policy-essential. [æSIP, §IV-B–C](https://jerrygao.me/assets/papers/aesip.pdf#page=6)

The designer's Genus arraysum figure of 1,658 area units uses a different
policy, baseline and tool. It is recorded in [the single-cycle
results](results.md), alongside the comparable local Yosys measurements.

## Single-cycle reference numbers

| Policy or workload | Matched area before → after | Reduction |
|---|---:|---:|
| No multiply | 9,188.704 → 2,760.548 | 70.0% |
| `matmult-int`, 1.2× cap | 9,188.704 → 5,290.208 | 42.4% |
| `md5sum`, 1.2× cap | 9,188.704 → 2,562.378 | 72.1% |
| `qrduino`, 1.2× cap | 9,188.704 → 5,990.852 | 34.8% |

The fixed no-multiply design is a hardware experiment. Application
selection only adopts that policy when its rewritten program meets the
cap. See [corrected single-cycle measurements](embench-corrected.csv).
