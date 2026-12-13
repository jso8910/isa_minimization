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

## Embench with a 1.2× clock cap

| Workload | Selected area | Area reduction | Original → selected pipeline clocks | Candidates |
|---|---:|---:|---:|---:|
| `matmult-int` | 37,550.954 | 0.00% | 3,727,270 → 3,727,270 | 1,472 |
| `md5sum` | 26,300.484 | 29.96% | 2,856,707 → 2,862,581 | 1,476 |
| `qrduino` | 37,550.954 | 0.00% | 4,307,184 → 4,307,184 | 1,486 |

The `md5sum` rewrite took **0.206% more clocks** and used 543 ARM words
instead of 516. For the other two programs, the shortlisted restricted
ELFs already exceeded the cap at one issued instruction per clock. TAILOR
therefore selected the unrestricted reference. The cap constrains cycles.
These runs do not establish a frequency, energy or elapsed-time gain.
The search used cold caches with STOKE walks disabled to isolate the
pipeline hardware comparison. Optimization wall time, including mapping
and selected gate runs and excluding replay, was 183–272 seconds per
workload with the programs running concurrently. All three designs passed
full proof, remapping and mapped gate replay. See
[raw measurements](embench-pipeline.csv).

The [control fixture](../tests/fixtures/pipeline-control.c) exercised
volatile loads, multiply, conditional arithmetic and stores. It selected the same reduced map at a loose cap,
with 155 → 308 clocks. The field-only policy rewrote the same program to
187 ARM words from 133 and ran in 214 clocks while keeping its multiply.
These cases exercise the proof and gate paths separately from the Embench
search.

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


## Verification scope

- The fixed no-multiply proof is unbounded. It checks the bound control
  decisions, fetch address, architectural state transitions, and enabled
  data transactions under every legal fetch sequence and shared data
  response. The program needs no artificial scheduling to avoid a
  load-use stall, flush or wrong-path operation. The verified ARM core
  uses sequential fetch prediction and in-order redirects.
- A separate core-side differential suite passed a directed program,
  three generated programs, the five repository workloads, and the
  three Embench images. It compares retirement against the single-cycle
  reference. Directed cases cover consecutive issue, stalls, forwarded
  operands and flags, wrong-path stores, and a 16-word block transfer.
  The baseline control assertions passed induction, and its retirement
  miter passed 58 formal steps.
- The TAILOR regression rejects removal of a multiply that can become
  live after a stall and rejects a non-register decode-valid binding.
  A real saved specialization with an AND gate changed to an OR gate
  inside its protected control module was rejected on replay.
- Rust formatting and all 171 tests passed. The single-cycle matmult
  design passed full gate replay, and all 19 saved corrected-core
  designs passed replay with gate simulation disabled.

The PDR proof covers the elaborated edit. Reproducible remapping,
protected-partition identity, and mapped execution checks are separate.
An exploratory whole-design Yosys equivalence run between the
elaborated and technology-mapped no-multiply implementations did not
close within its 100-second limit. Baseline ARM architectural conformance
and global minimality of the mapped design remain separate questions.

## Field-sensitive follow-up

The pipeline consumes the complete Boolean policy during area estimation and
proof. These fixed policies were tested independently of the no-multiply
anchor. The baseline for every row is 37,550.954 Nangate units.

| Policy | Mapped area | Accepted pin ties | Arithmetic resources removed |
|---|---:|---:|---:|
| Clear the second immediate shift bit | 37,537.388 | 19 | 0 |
| Exclude immediate data-processing forms | 37,511.054 | 112 | 0 |
| Restrict immediate rotates and immediate bit 6 | 37,550.954 | 0 | 0 |
| Combine a register-field equality with a scoped immediate mask/range | 37,550.954 | 0 | 0 |
| No multiply, with field analysis also enabled | 25,988.998 | 198 | 7 |

The rotate/bit-6 ties passed the proof but mapped larger, so the mapper
kept the original baseline. The compound policy combines excluding
register-offset loads with `rd == rn` and excluding data-processing
immediates with rotate 2–9 and bit 7 set. It passed the hardware checks
without a reduction. A valid policy can leave the same logic necessary
for other encodings. Unsupported or unprofitable proposals are discarded
while the requested encoding predicate stays in effect.

The shift-bit policy also passed full mapped gate replay on the control
fixture. Its rewritten ELF retained the conditional multiply-accumulate,
and ran in 201 clocks against 155 for the original. The hardware lab
test isolates policy support. At a strict slowdown cap, the search may
select a different policy.

On the same fixture, the GA shortlisted a policy combining 22 form and
field restrictions. It accepted 1,150 pin ties and kept the arithmetic
resources, including the short multiply-accumulate used by the fixture.
Matched mapped area was 35,139.930, a 6.42% reduction. Full mapped replay
measured 155 → 156 clocks with the same dynamic instruction count.

## Whole-pipeline discovery and fixed policies

The matched baseline is 37,550.954 Nangate units. These policies were
supplied directly to `specialize`.

| Policy | Mapped area | Area reduction | Verification |
|---|---:|---:|---|
| Exclude block transfers and `half_*` forms | 35,569.786 | 5.28% | Unbounded hardware proof and Embench `md5sum` mapped execution |
| Admit only `0xe1a00001` (MOV r0, r1) | 12,965.638 | 65.47% | Hardware-only unbounded proof, protected-partition check, and independent remapping |

The `md5sum` ELF passed its self-check. The mapped runs agreed on
output, status, and globals/heap. Baseline and specialized runs took
2,856,707 and 2,857,770 clocks. The policy leaves multiplication available.
No arithmetic resource cell was explicitly removed. The extra trace batches
failed proof or timed out, so the independently replayed map retained the
1,467 proved field ties. The test uses the Embench-IoT checkout at `09c2ed8c3b7008c95d08b038de4a3f6dc103ed70`.

To reproduce the policies, save these two expressions in separate files.

```json
{"exclude":[{"form":"block"},{"form":"half*"}]}
```

```json
{"exclude":[{"not":{"field":"word","eq":3785359361}}]}
```

Use `specialize block-half.json --application "$EMBENCH/src/md5sum"`
for the first and `specialize one-word.json --hardware-only` for the
second. Both require the usual core and pipeline binding options.
The one-word policy excludes the simulator's launch and filler and
cannot target general C programs.

The late-selector regression in `tests/fixtures/pipeline-late-selector.v`
exercises a selector two registers beyond decode with data-dependent stalls.
It checks that trace discovery removes mapped logic beyond what the decode
pass removes and that the same edit fails under the broader policy.
With odd instruction words excluded, the fixture mapped from 437.304 to
395.010 Nangate units. Eight of the nine accepted pin ties came from
the trace pass. The regression also checks a reconvergent edit using the exact miter and a rejected
edit to architectural state that is written during reset.
