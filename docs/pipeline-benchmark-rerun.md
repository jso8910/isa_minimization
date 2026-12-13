# Pipeline benchmark rerun

The benchmark binary was built in release mode from TAILOR `7e465a4`.
The seven-stage ARM core was re-elaborated from `3ca38de`. The resulting
JSON matched the previous input byte for byte. Embench-IoT was pinned
at `09c2ed8c3b7008c95d08b038de4a3f6dc103ed70`. The run used ARM GCC
16.2.0, Yosys 0.66 (`86f2ddebc`), and Verilator 5.054 with the same
Nangate typical library.

Area is the mapped Nangate cell-area sum. Each percentage uses its own
matching mapper and core baseline. Pipeline clocks are measured by gate
simulation of each ELF and include the existing bare-metal board
startup. The suite ran the published fixed policies, a capped automatic policy
search on each workload, and a corrected single-cycle comparison on
each workload. [Exact result counts](embench-pipeline-rerun.csv)

## Fixed policies

The four previously best reported configurations reproduced both
mapped area and the exact gate clock counts. Their specialized mapped
Verilog and the instruction images loaded by the original and specialized
gate runs also matched the previous runs byte for byte.

| Embench workload | Mapping | Matched area before → after | Area saved | Gate clocks before → after | Clock change |
|---|---|---:|---:|---:|---:|
| `md5sum` | Standard | 32,829.986 → 20,007.988 | 39.06% | 2,856,707 → 2,863,644 | +0.24% |
| `matmult-int` | Fast | 37,550.954 → 32,405.450 | 13.70% | 3,727,270 → 3,870,198 | +3.83% |
| `qrduino` | Fast | 37,550.954 → 33,558.560 | 10.63% | 4,307,184 → 4,313,361 | +0.14% |
| `picojpeg` | Fast | 37,550.954 → 33,931.492 | 9.64% | 4,524,396 → 4,565,147 | +0.90% |

Fixed trials used a 1.2× clock cap and no new STOKE walks. Automatic
pipeline trials used the fast mapper, seed 42, a 740-second budget, and
no new STOKE walks. The single-cycle trials used the same numerical
slowdown cap, seed 42, a 500-second budget, and up to 32 STOKE walks. All
trials used cold search caches.

The aggressive `picojpeg` policy again passed the application
self-check. It mapped to 33,558.560 area units
and was rejected by the cap at 15,562,597 clocks
versus 4,524,396.

## Automatic pipeline search

| Embench workload | Mapped area after | Area saved | Gate clocks after | Clock change | Policies evaluated |
|---|---:|---:|---:|---:|---:|
| `matmult-int` | 33,453.224 | 10.91% | 3,905,171 | +4.77% | 4,328 |
| `md5sum` | 24,004.638 | 36.07% | 2,863,644 | +0.24% | 1,681 |
| `qrduino` | 35,556.220 | 5.31% | 4,313,361 | +0.14% | 3,930 |
| `picojpeg` | 24,217.172 | 35.51% | 4,850,568 | +7.21% | 5,069 |

All four use the 37,550.954 fast-mapping baseline. The automatic
`matmult-int` result reproduced the prior run. The `md5sum` winner adds
a SWP exclusion to the fixed multiply, block and halfword policy.
The automatic `qrduino` result saves 5.31% with the same clock count as
the 10.63% fixed result. The automatic `picojpeg` winner removes all
multiply, keeps halfword forms subject to a destination restriction,
and uses 35.51% less area.

## Single-cycle comparison

| Embench workload | Matched area before → after | Area saved | Gate clocks before → after | Clock change |
|---|---:|---:|---:|---:|
| `matmult-int` | 9,188.704 → 5,290.208 | 42.43% | 2,409,565 → 2,606,485 | +8.17% |
| `md5sum` | 9,188.704 → 2,559.186 | 72.15% | 2,486,718 → 2,894,481 | +16.40% |
| `qrduino` | 9,188.704 → 5,990.852 | 34.80% | 2,904,973 → 2,999,198 | +3.24% |
| `picojpeg` | 9,188.704 → 2,569.826 | 72.03% | 3,353,017 → 3,975,173 | +18.56% |

The single-cycle area excludes its external register file. The pipeline
incorporates its register file. Use each area percentage with its own
matched core baseline. The single-cycle gate harness also has a different
startup and instruction timing contract.

## Verification

All ten previously reported cases reproduced their mapped area and both
gate clock counts, including the expected clock-cap rejection. All
16 accepted configurations passed fresh mapped gate execution and
independent verification. The independent pass rechecked the emitted
hardware, instruction legality, and ELF behavior with gate simulation
disabled. The accepted pipeline maps had zero structurally unreferenced
cells outside their protected control partition. Candidate proof
timeouts remain in the per-run logs.

Formatting and all 173 Rust tests passed. The full local artifacts are
under `target/pipeline-rerun-7e465a4/`. Each accepted run preserves its
original gate verification status and a separate independent replay
manifest.
