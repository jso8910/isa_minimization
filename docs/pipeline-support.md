# Pipeline specialization

TAILOR supports single-clock, in-order ARM cores with fixed-latency,
separate instruction and scalar data ports. Pass `--pipeline-binding` and an
elaborated word-level Yosys JSON design as `--core`. The existing single-cycle
flow continues to accept the original mapped Verilog format.

## Bind and elaborate the core

[isa/arm-pipeline.json](../isa/arm-pipeline.json) binds the seven-stage ARM
core from `arm32_single_cycle` at `3ca38de`. It names the ports, decode word
and valid bit, architectural registers, and protected control signals.
`regs[0..14]` expands to the individually named register aliases. Preserve
these aliases during elaboration. Run `tailor --core core.json
--pipeline-binding binding.json probe` to check the binding and list
the detected resource candidates before mapping. The binding requires one rising-edge
clock and an active-low reset. It uses the existing ARM ISA, ABI, board
memory sizes, instruction width, and newlib startup.

The data port carries a byte address, read data, write data, mode, and
read/write enables. The mode selects the same byte, halfword, and word
formats as the reference core. The data read is combinational and writes
commit on the rising edge. Read and write can both be active for SWP.
Clock, reset, instruction, data, and control bindings are checked against
the input graph. Unsupported sequential cells, missing state aliases, and
unbound ports are rejected.

Build `target/release/tailor` with `cargo build --release --locked --bin tailor`.
Elaborate from the TAILOR checkout with the ARM core in the sibling
`arm32_pipeline` worktree. Use word-level JSON before techmapping so TAILOR
can identify resource cells and mux arms.

```sh
mkdir -p target/pipeline
yosys -p 'read_verilog -sv -I../arm32_pipeline ../arm32_pipeline/pipeline.v ../arm32_pipeline/pipeline_execute.v ../arm32_pipeline/alu.v ../arm32_pipeline/condition.v ../arm32_pipeline/decode.v ../arm32_pipeline/rotate_and_shift.v; hierarchy -check -top arm32_pipeline_core; proc; flatten; opt_expr; opt_clean; check -assert; write_json target/pipeline/core.json'

target/release/tailor --core target/pipeline/core.json --pipeline-binding isa/arm-pipeline.json \
  -o target/pipeline/no-multiply specialize isa/no-multiply.json

target/release/tailor --core target/pipeline/core.json --pipeline-binding isa/arm-pipeline.json \
  -o target/pipeline/matmult --max-slowdown 1.2 optimize "$EMBENCH/src/matmult-int"

target/release/tailor --core target/pipeline/core.json --pipeline-binding isa/arm-pipeline.json \
  verify target/pipeline/matmult

tailor --core target/pipeline/core.json --pipeline-binding isa/arm-pipeline.json \
  verify target/pipeline/no-multiply
```

Verify a specialization directory without ELFs to replay its hardware
proof and mapping. For application designs, verification also replays
the ELF rewrite and reruns the gate check unless `--no-rtl` is supplied.

For the three-program benchmark run, use the shared runner with the
pipeline binding and a budget that includes mapped gate simulation.

```sh
TAILOR_CORE=target/pipeline/core.json TAILOR_PIPELINE_BINDING=isa/arm-pipeline.json \
  OUT=target/pipeline/embench CAP=1.2 COLD=1 SEARCHES=0 JOBS=3 \
  BUDGET=1800 VERIFY_BUDGET=1600 scripts/embench.sh matmult-int md5sum qrduino
```

For a quick end-to-end test, optimize
`tests/fixtures/pipeline-control.c` with `--max-slowdown 100 --searches 0`,
then verify the resulting directory. The loose cap lets the run select
the smaller multiplier-free map for this deliberately short program.

See [pipeline results](pipeline-results.md) for the measurements and
[porting](porting.md) for the files and estimated implementation effort.

## How the proof infers whether a payload matters

[Pipeline binding](pipeline-binding.md) defines the observations and the exact
taint propagation rules. [Logic optimization](logic-optimization.md) explains
how resource selection differs from single-cycle pruning and records measured
proof and mapping times.

The first implementation proposes zero substitution for a group of
elaborated arithmetic resources. Candidate resources include multiplication, division, remainder and
power cells outside the protected control partition. A structural walk
also proposes downstream adds and subtracts. It follows register feedback
and terminates at protected control logic. A failed expanded proposal
can retry with just the original resource cells.
The search proves an anchor policy once and reuses that certificate only
for subsets of its legal instruction words. A finalist is checked under
its own policy. The tool can still accept arbitrary restriction predicates.
Resource discovery is conservative at the current operator granularity.

The certificate models the original resource results as arbitrary bits
that can change every cycle. A structural forward walk identifies state
that could receive a difference. In the formal model, per-bit taint tracks
where a difference could propagate. A mux with an untainted selector only
propagates taint from its selected arm. An ordinary operator conservatively
propagates any input taint. A flop carries its taint across clocks, including
holds. Architectural registers end the propagation and introduce a check on
each tainted next-state input. The proof also checks protected controls,
fetch addresses, and enabled memory transactions. For example, inactive
partial products can differ over multiple cycles without affecting any
of these effects. There are no designer-supplied payload groups.

The original design with arbitrary resource results is a conservative
model of the edit. The proof assumes legal fetch inputs and a common
initial state with the initial reset asserted. Later resets, legal fetched
words, and data-memory response values are unconstrained. It independently checks
that each valid decode word is legal. ABC PDR (property-directed reachability)
proves that no observable taint state is reachable. The proof is unbounded.
A counterexample, timeout, or unresolved bind does not approve an edit.
The solver transcript, model, and actual edits are saved with the run.

The combinational fan-in of bound hazard, forwarding, hold, and redirect
signals is excluded from edits. Mapping places it in a separate module.
TAILOR checks that the mapped protected partition has the same structure
under both mappings. The saved logic audit also checks that every mapped
cell outside that partition has a route to a chip output or protected
control, following state edges. This detects dangling logic. Reachable
logic can still be redundant under a particular policy, and no global
minimum-area claim follows from this audit. The proof covers the elaborated specialization.
Gate simulation checks the mapped result on the supplied ELF. Remapping
trusts the synthesis tool and replay compares the mapped output.

## Running and interpreting results

The gate board loads ARM words from ELF instruction mapping symbols and
the generated snippet section. It supplies a policy-legal NOP for
out-of-range or non-instruction fetches. A reset branch launches the ELF.
The deployed fetch environment has to enforce the same legality contract.
The unbounded proof covers every sequence allowed by that contract,
including arbitrary hazard and redirect histories reached by those
sequences. This places no instruction-scheduling requirements on the
program. It proves equivalence to the baseline core. Architectural
conformance of that baseline is a separate obligation.
Data memory still sees literal bytes from the ELF. Gate checks compare
status, UART and the globals/heap image with the interpreter, and record
actual clock cycles, including fill and the launch branch.

The GA uses instruction counts as its cheap software proxy. Pipeline
shortlist selection uses mapped area and actual gate cycles when
simulation is enabled. A pipeline cycle cap requires gate simulation.
With `--no-rtl`, the report labels executed instructions as a proxy.
`--sat` selects the legacy single-cycle SAT checker. Pipeline proofs
use PDR. No frequency or elapsed-time speedup is inferred from cycles.

This port covers one clock domain, in-order execution and the stated
fixed-latency memory contract. Variable-latency memory, automatic
discovery of architectural observables, and complete gate-by-gate
sequential optimization are outside this implementation.
