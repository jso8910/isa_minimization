# Pipeline binding and hardware observability

The ISA policy is an input to specialization. Hardware analysis estimates which edits are safe under that policy and how much area they save. The remaining hardware can still happen to execute excluded words.

TAILOR's [single-cycle flow](design.md#hardware-and-checks) uses combinational observability between register boundaries. The pipeline implementation in development tests a different technique. It proposes edits to word-level cells and checks **sequential noninterference** using an explicit taint model. The sections below distinguish the two.

[Logic optimization](logic-optimization.md) covers the single-cycle gate-removal algorithm, proof, and remapping. A register cut treats the current fetch word and the stored decode word as independent. The sequential technique below follows the effects of a proposed edit across that boundary.

## Sequential noninterference in the pipeline draft

The pipeline draft starts from **word-level Yosys JSON**. [Candidate selection](../crates/tailor-core/src/pipeline/netlist.rs) uses cell types such as `$mul`, `$div`, `$mod`, and `$pow`. A backward traversal from the explicitly protected controls marks their combinational fan-in up to state and primary input boundaries. Protected cells are excluded from candidates, including cells shared by the datapath and hazard logic. The current proposal groups the eligible resources for a joint proof. Arbitrary gate-by-gate sequential pruning is outside this draft.

[The proof generator](../crates/tailor-core/src/pipeline/taint.rs) models the outputs of the candidate cells as arbitrary values each cycle. It adds a one-bit **may-differ tag** to each affected net. A tag of 1 means that two choices for the candidate-cell outputs could lead to a difference. Candidate outputs start tagged. Structural fan-out traversal, including flip-flop D-to-Q edges, bounds where tags need to be generated. Then the model propagates them as follows:

| Logic | Tag propagation |
|---|---|
| Mux | If the select is untagged, only the selected data input's tag can reach the output. If the select is tagged, the output is conservatively tagged too. |
| Other combinational cells | OR the tags on the inputs. This conservative rule covers interactions such as carry propagation and reconvergence. |
| Flip-flop | Store the tag from D at the clock edge. A supported reset forces the tag to 0 when it sets both values equal. A hold mux selecting Q feeds the old tag back to D, so the tag survives a stall of any length. |

For a two-input mux `y = sel ? b : a`, the equation is `tag(y) = tag(sel) OR (!sel AND tag(a)) OR (sel AND tag(b))`. The Boolean value of `sel` comes from the circuit model. The tag tracks whether the edit could change that value. If the selector itself can change, neither data branch can be safely ignored.

The model asks whether a tag can reach an observation under the selected policy. Protected controls, fetch addresses, and memory enables are checked every active cycle. Data addresses and modes are checked on enabled transactions. Store data is checked on writes. Architectural registers form comparison boundaries. Their inputs must be untagged, which justifies treating their outputs as shared on the next cycle. The draft builds a sequential model and invokes ABC's property-directed reachability (`pdr`) to check the assertions from reset. Its reset model starts asserted and then stays deasserted. A proof failure or timeout does not authorize the edit.

For a multiply example, the inputs to the multiplier-result selection can be tagged for several stages. Those tags can cross registers even on cycles where an ADD occupies a slot. The relevant proof obligation is that no allowed execution transfers such a tag through to an observation. The proof uses the mux connectivity and the legal-fetch transition model. It does not require a designer to name the multiply selector or declare the partial products dead. After proof, replacing the candidate outputs with zero is one of the arbitrary choices already covered. The mapping pass can remove the unused hardware. Mapping and gate execution are separate checks.

For fast area estimates, the draft can reuse the area of a mapped edit set when a candidate policy allows only words admitted by the policy that proved those edits safe. The subset check is a BDD intersection with the complement of the certified policy. The selected design records either a proof under its own policy or the larger policy's proof with a checked subset relation. See [certificate reuse](pipeline-support.md#certificate-reuse).

## What the binding contributes

For the seven-stage ARM core at `3ca38de`, the RTL is `arm32_pipeline/pipeline.v` in the sibling worktree. The [ARM example binding](../isa/arm-pipeline.json) names the top, clock, active-low reset, fetch word, decode word and valid bit, architectural registers, protected controls, and the split memory interface. Preserve aliases for the bound names in Yosys. Check bit order, width, polarity, and that the architectural and decode taps resolve to register outputs.

| Boundary | Binding on this core | Purpose |
|---|---|---|
| Fetch | `inst` | Apply the policy at the instruction input. The board supplies legal words, including a legal filler on speculative fetches outside the ELF instruction ranges. |
| ID and X1 | `id_inst`, `id_valid` | Check `id_valid → legal(id_inst)`. X1 is combinational. `issue_ready` says whether ID can advance this cycle, so it can be low while ID still holds a real instruction. |
| X2 and X3 | No extra binding in the current draft | Propagate the effect of each proposed edit through the existing register transitions. `x2_valid` and `x3_valid` are potential hints for a future inference pass if the direct proof is too costly. |
| MEM and WB | Memory ports and architectural state | Anchor the proof at enabled bus transactions and register updates. `mem_valid` and `wb_valid` already participate in the netlist's controls. |

The decode assertion is an **inductive invariant** to check, derived from the fetch contract and next-state logic. On capture, the value comes from legal fetch. On hold, the previously established fact persists. On reset or invalidation, the implication holds regardless of the stored word. For example, `id_inst` can reset to zero even under a policy that excludes that word. In the draft, decode legality is a property checked by the proof, not an extra assumption on the cut state.

A validity annotation identifies an occupied slot. It does not by itself establish which bits are observable. A flush can make stale payload irrelevant only if the transition logic prevents its later reuse. A stall leaves the payload potentially live even when no downstream register captures it on that cycle. A sequential analysis can prove these facts from the transition relation without a named valid bit. Binding decode makes its legality invariant easy to express and check. Bounded symbolic simulation supplies evidence for the cycles explored, while an inductive proof also covers arbitrarily long holds.

When validating the port, check legal capture, reset, a multi-cycle hold, both redirect paths, and the memory enables. Include a stalled multiply and a flushed store. Try an incorrect valid annotation or an edit that affects a protected or architectural result, and verify that it cannot authorize an unsafe transformation.
