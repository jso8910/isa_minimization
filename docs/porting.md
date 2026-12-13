# Porting TAILOR

TAILOR has one software backend for 32-bit ARM state. The pipeline
specializer accepts compatible single-clock, in-order designs. Estimates
below count lines a port author would write or change. They are engineering
estimates based on the present files. They exclude the CPU RTL itself and
the time needed to validate a new architecture.

## New core, same ARM ISA

| Change | Files | Estimated effort |
|---|---|---|
| Bind an existing fixed-latency scalar board | Copy `isa/arm-pipeline.json`. Change top, clock/reset, fetch and data port names, decode word/valid, architectural register aliases, and protected control taps. | 20–40 lines of JSON. The seven-stage binding is 23 lines. |
| Produce a word-level Yosys JSON design | Use the [elaboration command](pipeline-support.md#bind-and-elaborate-the-core). Preserve aliases for forwarding, interlocks, and redirects. | 5–20 lines of elaboration script. Allow 0–30 RTL lines if named taps are missing. |
| Exercise the new timing and control paths | Add a core-side testbench or adapt the existing test suite. Confirm equivalent ISA behavior and run supported Embench inputs. | Roughly 50–200 lines for targeted cases. Debugging flag, alignment and PC-read behavior is the main risk. |
| Adapt a different memory protocol | `runtime/pipeline_tb.v`, `src/bin/tailor/pipeline/board.rs`, and the port/effect checks in `pipeline/netlist.rs` and `pipeline/taint.rs`. | Roughly 150–400 lines for a simple handshake. Multiple outstanding or reordered requests additionally need a proved response and commit model. |

A core matching the scalar contract needs **zero edits to the Rust ISA
backend or search**. The certificate and structural audit are shared. The
binding limits where analysis looks for instruction legality and which
control logic it must preserve. A new core can still expose unsupported
Yosys state or a protocol the adapter cannot run.

For another single-cycle ARM core with the legacy external register-file
interface, change `hardware` in `isa/arm.json` and pass matching `--core`
and `--lib`. The legacy gate board expects 32-bit `pc` and
`bulkAddrResult`. Set `AWIDTH` to 32 when elaborating in Genus. The
legacy parser expects flat non-ANSI Verilog with named scalar pin
connections and Liberty truth functions of up to six inputs.

## New ISA

| Work | Existing files to use as starting points | Estimated new or rewritten lines for a comparable fixed-width ISA |
|---|---|---:|
| Encodings, shared fields and search rules | `isa/arm.json`, ISA selection and width assumptions in `src/bin/tailor/isa.rs` | 60–180 |
| Instruction effects and decoding | `src/arm32/definitions.rs`, architecture-specific entry points | 1,000–2,300 |
| Execution, ABI, flow and deterministic lowering | `src/arm32/{arm,flow,lower}.rs` | 900–1,700 |
| ELF and bare-metal board | `src/arm32/program.rs`, `runtime/{start.S,link.ld,board.c}`, launch/filler in `src/bin/tailor/pipeline.rs` | 250–500 |
| Rewrite search interface and replacements | `src/arm32/stoke_arm.rs`, `src/bin/tailor/{rewrite,superopt,database,main}.rs` | 450–950 |
| New core binding and acceptance tests | ISA/core fixtures, benchmark runner, pipeline binding | 150–500 |

Total estimate for a comparable fixed-width ISA is **2,800–6,100 lines**.
The current six files under `src/arm32/` listed in the table total
approximately 4,300 lines, including tests and comments. Reuse depends
on the ISA's instruction families and the desired level of optimization.
The greatest work is defining observable effects and building a
constructive rewrite basis that can preserve flags, memory, and ABI.
A partial backend without those pieces can inspect encodings but cannot
certify general-purpose rewrites.

The GA, stochastic walk, Z3 expression checker, JSON graph, taint proof,
and protected partition audit are shared. Use a new rewrite database
for each ISA. Alternate word widths or mixed-width code also need
changes to `src/bdd.rs`, `src/field_policy.rs`, the word/PC layout in
the ELF translator, the legality monitor, and the pipeline word-binding
width checks. No second ISA has been ported, so the code counts are
planning figures rather than measured port effort.

## Runtime assumptions

The ARM backend targets deterministic, aligned, single-threaded
bare-metal C. The ELF entry is 0x10000, the heap ends below 0xe00000,
and the stack starts at 0x1000000 with room for spills. UART and exit are
at 0xffff0000 and 0xffff0004. The ISA excludes self-modifying code,
asynchronous exceptions, and Thumb execution. See [ISA coverage](isa.md)
and [pipeline specialization](pipeline-support.md) for the proof and
speculative-fetch contracts.

The post-decode proposal pass in `src/bin/tailor/pipeline/trace.rs`
uses the existing binding and legal-word predicate. A new core under the
same port contract requires no trace code or manual stage-by-stage liveness
annotations. This pass uses Verilator with timing support. Arithmetic
width proposals follow the elaborated graph and require no multiplier
stage aliases.
