# How TAILOR removes hardware and proves the edits

The designer supplies an ISA policy. The policy defines which 32-bit instruction words the environment may feed the core. For each policy, the single-cycle optimizer asks **which cell outputs still matter to the core’s outputs or state updates**, and which of those outputs can be replaced with a constant. It traces backward from the required signals and keeps the cells needed to drive them. A separate equivalence check verifies the combined edits.

The [pipeline path](#pipelined-cores) handles effects across clock cycles with a different proof. The main walkthrough below applies to the standard-cell single-cycle flow.

## 1. Build the circuit model and define what must match

[The hardware loader](../targets/arm7tdmi/src/hardware.rs) reads the flattened Verilog netlist and the Liberty cell library. The hardware binding names the top module, the instruction input, and the state-cell output pins. Each combinational cell output gets a Boolean truth table in the order of its connected input pins. The loader orders the combinational cells so their inputs are available before their outputs are analyzed.

The **roots** of the analysis are the core’s output pins and the input pins of every bound state cell. This includes data, clock, reset, and enable pins where present. Each register output is a source of arbitrary data, as are the core’s other primary inputs. State cells themselves are kept in the edited netlist. Preserving their inputs allows TAILOR to preserve future state without having to enumerate the register contents or simulate every application.

The [ISA policy compiler](isa.md) supplies a binary decision diagram (BDD) for the allowed instruction words. A BDD represents a Boolean set. In this analysis, every element of a set is one possible value of the instruction input. TAILOR can ask whether two sets overlap without listing their instruction words individually. The rule applies to all allowed words, even if a word never appears in the representative program.

The BDD representation and Boolean operations follow the framework described by Bryant. Treating excluded input combinations as **external don’t cares** is a standard logic-synthesis technique. In TAILOR, those combinations are the words excluded by the ISA policy. [Bryant, *Graph-Based Algorithms for Boolean Function Manipulation* (1986)](https://www.cs.cmu.edu/~bryant/pubdir/ieeetc86.pdf) · [Savoj and Brayton, *The Use of Observability and External Don't Cares for the Simplification of Multi-Level Networks* (DAC 1990)](https://doi.org/10.1145/123186.123280)

## 2. Propagate possible values forward

For each wire, compute two sets:

- `may0(w)` contains the instruction words for which wire `w` may be 0.
- `may1(w)` contains the instruction words for which `w` may be 1.

For bit 6 of the instruction input, the sets come directly from bit 6 of the word. For a register output, both sets begin as all words, since the register value is arbitrary at the cut.

At a cell, intersect the input sets that match each truth-table row. For an AND gate with inputs `a` and `b`, the row that produces 1 contributes `may1(a) ∩ may1(b)` to the output’s 1-set. The other three rows contribute to its 0-set. The result is conservative. For example, if two signals are correlated through a common data source, treating their possibilities separately may admit extra rows. Those extra rows can make the analysis keep cells. If the BDD analysis exceeds its size limits, it also widens unresolved facts to unknown.

Symbolic simulation over weakened state information is the precedent for propagating conservative values. The two instruction-indexed sets per wire and their size limits are TAILOR’s implementation choices. [Bryant and Seger, *Digital Circuit Verification using Partially-Ordered State Models* (ISMVL 1994)](https://www.cs.cmu.edu/~bryant/pubdir/ismvl94.pdf)

## 3. Propagate observability backward

A wire is **observable** in a situation if changing its value can change a root. A wire can switch on every instruction and still be irrelevant to the processor’s effects when a downstream gate blocks it.

The backward pass starts with every root observable. For a cell input, it compares truth-table rows that differ only on that pin. If flipping the pin can change an output, the pin matters when that row is possible and the output is observable. This is **Boolean sensitivity**, calculated with a Boolean difference. Observability from multiple consumers is combined with OR. A wire that feeds two consumers can be masked at one and still be needed at the other. [Akers, *On a Theory of Boolean Functions* (1959)](https://doi.org/10.1137/0107041)

The analysis uses a stable order for pins whose values may change. When considering a pin, it leaves earlier pins in that order free to take either value. This avoids relying on an original controlling value that another edit may replace. The underlying problem is computing **compatible observability don’t cares**, which stay safe when several parts of a circuit change. TAILOR’s pin ordering is local to its implementation. The final proof checks all edits together. [Brayton, *Compatible Observability Don't Cares Revisited* (ICCAD 2001)](https://doi.org/10.1109/ICCAD.2001.968725)

Here is a small example. Suppose the policy permits two instructions, A and B, and a mux has these values:

| Instruction | Selects wire `w`? | Value of `w` |
|---|---:|---:|
| A | No | 1 |
| B | Yes | 0 |

Across legal words, `w` can be either 0 or 1. Its observable value is always 0. If this is its only use, replacing its driver with a constant 0 preserves the mux output. A second unmasked use of `w` could change that decision.

The forward value sets and backward observability sets are computed once. The optimizer reuses them across ISA candidates, applying each candidate’s legal-word set when deciding which values can be replaced.

### A separate pin rewrite for shared OR terms

The optimizer also detects a specific form of redundancy. Let `a = shared | c` and `b = shared | d` feed an AND or NAND. If the ISA policy guarantees `d = 0`, then whenever `b = 1` we already have `a = 1`. Tying the `a` side of this AND or NAND to 1 preserves its result. The implementation finds such cases using the cell truth table and shared terms in OR trees. It records an unsafe set of words for each rewrite and applies its selected group only if none of those sets intersects the candidate policy. Other consumers can still require `a`.

## 4. Decide cell by cell

The optimizer walks backward through the ordered circuit. A signal is **needed** if it is a root or a retained cell still consumes it. For each cell output, it combines the tests from the previous sections:

| Output status | Decision |
|---|---|
| The output is unneeded. | It adds no reason to keep the cell. |
| The output is needed, and no legal word allows it to be observable at 1. | It can be supplied by a constant 0. |
| The output is needed, and no legal word allows it to be observable at 0. | It can be supplied by a constant 1. |
| The output is needed, and both observable values are possible. | Keep the cell. Mark its connected input drivers as needed, except for pins replaced by the proved OR rewrite. |

A cell is removed only if **every** output is either unneeded or replaceable by a constant. If one output of a multi-output cell needs the cell, TAILOR retains the instance. No other output of that instance is independently replaced by the removal pass. State instances are always retained.

For example, if no legal instruction can enable the multiplier, the output of a gate that masks the multiplier result can be tied low. The reverse traversal then has no reason to follow that input back into the multiplier. Upstream cells drop out unless some other retained consumer still needs them. That is how a restriction on an instruction field can remove a much larger datapath. The rule is about connectivity and observable values, so it also preserves any hardware shared with surviving instructions.

TAILOR writes the decision to `core_specialized.v`. A removed instance appears as a comment with `isaopt removed`. A needed output of a removed instance gets an explicit constant assignment. An OR pin rewrite retains the instance with the updated pin connection and an `absorbed` comment.

## 5. Prove the combined edits

**The pruning decision is a proposal.** The equivalence check uses the original design and the edited design, supplies both with the same legal instruction, the same other inputs, and the same arbitrary current state, then checks that their roots agree.

- **Paired BDD check.** At each wire, propagate four possible value pairs `00`, `01`, `10`, and `11`, with the original value first. At an ordinary input, only equal pairs are possible. At a removed cell, the edited side uses the replacement value. Evaluate the two sides through each cell’s truth table. If neither `01` nor `10` remains possible at any root under the legal-word BDD, the edit set is certified. Losing correlations can produce a possible mismatch that the concrete circuit cannot produce. Tracking two versions of a signal has a historical precedent in Roth’s fault-testing calculus. TAILOR’s instruction-indexed BDD propagation is its own implementation. [Roth, *Diagnosis of Automata Failures: A Calculus and a Method* (1966)](https://doi.org/10.1147/rd.104.0278)
- **Independent SAT miter.** If the paired check is inconclusive, or the run uses `--sat`, Yosys reads both files and cuts their identical state cells. The **miter** is a circuit whose output is 1 if any compared root differs. The SAT query asks whether a legal instruction, shared state, and shared data inputs can make that output 1. An unsatisfiable result certifies the edit. A satisfying example or a timeout supplies no certificate. Optimization can then try another candidate or use the reference design. [Goldberg, Prasad, and Brayton, *Using SAT for Combinational Equivalence Checking* (DATE 2001)](https://doi.org/10.1109/DATE.2001.915010)

The proof covers `core_specialized.v`. Because the state cells and their inputs agree under the assumptions, corresponding state remains equal on subsequent legal cycles. The proof assumes that the environment enforces the fetch policy. `instruction_legal.v` is a separate monitor. The proof does not require an excluded instruction to fail on the specialized hardware.

The [paired check](../targets/arm7tdmi/src/hardware.rs) and [SAT miter builder](../targets/arm7tdmi/src/proof.rs) are separate from the estimator. The interpreter and gate workload tests are also separate. They check application execution, while the hardware proof quantifies over legal inputs to the modeled core.

## 6. Measure area after remapping

The search uses a cheap estimate from the retained cells’ Liberty areas. In the single-cycle GA, two matched maps calibrate that estimate using the count of retained full adders. For shortlisted hardware, Yosys and ABC map the edited design again with the same Liberty library used for the baseline. The resulting `core_resynthesized.v` may contain further simplifications.

The two-map area calibration was written for TAILOR. The mapping itself uses the external synthesis tools documented by Wolf and Glaser and by Brayton and Mishchenko. [*Yosys – A Free Verilog Synthesis Suite* (Austrochip 2013)](https://research.jku.at/de/publications/yosys-a-free-verilog-synthesis-suite/) · [*ABC: An Academic Industrial-Strength Verification Tool* (CAV 2010)](https://doi.org/10.1007/978-3-642-14295-6_5)

`estimated_area` in the hardware metrics is the retained-cell area before remapping. `mapped_area` and `baseline_mapped_area` come from synthesis. Compare the latter two to measure the area change. The flow trusts Yosys/ABC’s remapping and checks that it reproduces on replay. Area values are library units and do not give clock frequency or physical area after layout.

## Pipelined cores

With a register boundary at decode, today’s fetch word and the word currently in decode are distinct. Treating decode state as arbitrary admits a multiply in decode even if the word at fetch is legal under a no-multiply policy. The single-cycle proof also preserves every state input, so a changed bit captured into an unused payload can block an edit.

The pipeline implementation in development starts from **word-level Yosys cells**. It proposes a batch of expensive arithmetic resources identified by cell type, excluding the combinational fan-in of bound hazard and forwarding controls. The proof replaces the proposed resource outputs with arbitrary values and propagates a **may-differ bit** through muxes and flip-flops. The sequential checker asks whether any such difference can reach an architectural effect or protected control under legal fetches. This covers a value held through stalled cycles as well as one captured immediately. If the check succeeds, the concrete replacement ties the resource outputs to zero, and synthesis can remove unused downstream logic.

Gate-level information-flow tracking provides a precedent for propagating tags according to circuit behavior. TAILOR’s word-level tag rules, resource abstraction, and observations were written for this project. The sequential checker directly invokes ABC’s property-directed reachability (PDR) engine. [Tiwari et al., *Complete Information Flow Tracking from the Gates Up* (ASPLOS 2009)](https://doi.org/10.1145/1508284.1508258) · [Bradley, *SAT-Based Model Checking without Unrolling* (VMCAI 2011)](https://doi.org/10.1007/978-3-642-18275-4_7) · [Eén, Mishchenko, and Brayton, *Efficient Implementation of Property Directed Reachability* (FMCAD 2011)](https://people.eecs.berkeley.edu/~alanmi/publications/2011/fmcad11_pdr.pdf)

The [pipeline binding guide](pipeline-binding.md#sequential-noninterference-in-the-pipeline-draft) documents the propagation equations, protected observations, and the decode legality assertion. That proof checks the resource batch jointly. General gate-by-gate sequential pruning is outside that implementation’s scope.

## Runtime and scaling

| Step | What determines the cost |
|---|---|
| Single-cycle preprocessing | Topological ordering and propagation run once per loaded core. A cell with *k* input pins has up to `2^k` truth-table rows, with *k* capped at six. Each row can require BDD operations. The topological order uses repeated scans, and the shared-OR analysis also traverses fan-in sets. |
| Single-cycle area estimate | Each policy triggers a reverse sweep over the combinational netlist and BDD intersection tests for needed outputs. Equal pairs of value sets reuse decisions within the sweep. Synthesis and proof are reserved for selected designs. |
| Single-cycle proof | The paired checker can consider up to `4^k` input-pair combinations per cell. BDD size and reconvergence can dominate the runtime. A SAT miter scales with the compared logic and how hard it is to establish that no mismatch exists. |
| Pipeline proof | A structural fan-out traversal bounds the scope of the taint model. PDR then explores the sequential proof obligations. The time depends on reachable behavior and the inductive proof the solver can find. There is no fixed cycle bound or per-netlist runtime guarantee. Search can reuse a successful anchor certificate for stricter policies. |

The 32 instruction bits bound the BDD variables. BDD size still depends on the functions and the variable order. Cell count alone is a poor predictor of proof runtime. Size limits can make the BDD analysis inconclusive. A timeout leaves the affected edit unproved.

### Measured examples

These are tool-reported times from individual runs on the development host. Yosys reports its script time. ABC reports the PDR check time, excluding model preparation and mapping. Neither column is the total wall time of the TAILOR command.

| Policy and core | Baseline map | Edited map | Proof |
|---|---:|---:|---:|
| No multiply, corrected single-cycle ARM | 4.59 s | 2.18 s | 29.01 s, forced SAT miter |
| No multiply, seven-stage ARM | 7.47 s | 3.58 s | 23.63 s for discovery, 21.66 s for final PDR check |
| Field restriction retaining multiply, seven-stage ARM | 7.32 s | 5.41 s | 19.59 s to reject resource removal, 0.39 s for PDR with the resources retained |

In a separate corrected single-cycle run, `specialize` with the default paired BDD proof took **4.53 s wall time** for the whole command, including both maps. The CLI did not time the forward analysis, backward sweep, and paired proof individually. The table’s proof times cover different obligations and do not establish which solver is generally faster. For end-to-end optimization time including application work and gate checks, see [Validation on ARM](results.md#corrected-core).

## Reproduce a single-cycle hardware proof

From the TAILOR checkout, build the CLI and force the independent SAT check on the no-multiply policy:

```sh
cargo build --release --locked --bin tailor
target/release/tailor specialize isa/no-multiply.json --sat -o target/logic-proof
```

Inspect `core_specialized.v` for the removal comments and constant assignments, `proof.log` for the solver result, and `metrics.json` for the matched areas. See [Validation results](results.md#corrected-core) for the measured example on the corrected core and [Attribution](attribution.md#technical-references) for the full method and tool credits.
