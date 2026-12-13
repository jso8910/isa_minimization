# RV32IM Ibex results

## Software

Each C/newlib Embench executable passed its own self-check, the rewritten
ELF legality scan, and reference execution with matching output, status
and final data/heap memory. These are interpreter instruction counts
for the explicit policy that excludes all eight M forms. The measurements
include startup and executable library code.

| Embench program | Linked words | Executed instructions | Instruction ratio |
|---|---:|---:|---:|
| aha-mont64 | 631 → 2,582 | 4,980,232 → 14,985,549 | 3.01× |
| crc32 | 157 → 189 | 4,180,224 → 38,473,984 | 9.20× |
| edn | 594 → 1,471 | 3,233,011 → 80,913,307 | 25.03× |
| matmult-int | 280 → 467 | 2,717,757 → 32,274,137 | 11.88× |
| md5sum | 417 → 449 | 3,275,424 → 3,277,602 | 1.00× |
| nettle-aes | 1,038 → 1,081 | 4,088,355 → 6,896,099 | 1.69× |
| picojpeg | 4,077 → 5,632 | 2,895,355 → 9,190,395 | 3.17× |
| statemate | 1,686 → 1,686 | 3,380,505 → 3,380,505 | 1.00× |

A separate `picojpeg` run combined a shift-amount bit restriction on
`slli` and a register-number bit restriction on `mul`. Its verified
ELF had 4,816 words instead of 4,077 and executed 3,046,210 instructions
instead of 2,895,355. This exercises field predicates and native
fallbacks independently of removing the entire M extension.

An independent Sail 0.13.1 run of both smoke ELFs reached the common
`_exit` address and matched the final data/heap bytes from the Ibex
gate replay. The gate replay also checked newlib stdout and exit status.

## Hardware

The pinned Ibex Small wrapper mapped to 31,779.286 Nangate area units
using Yosys/ABC fast mapping. The fixed-width legal instruction-bus
contract removed 63.574 area units, or **0.20%**. The certified result
had 10 substituted input pins and 31,715.712 area units. The structural
audit found zero dangling mapped cells outside the preserved controller
partition.

| Run | Hardware result | Mapped cycles, original → restricted |
|---|---|---:|
| C/newlib smoke, no M | 31,715.712 area units | 4,540 → 9,091 |
| Embench `md5sum`, automatic search | 31,715.712 area units | 11,176,189 → 11,176,189 |
| Hardware-only combined word-sign and shift field policy | 31,687.782 area units | Hardware proof and remap only |

The `md5sum` search evaluated 1,702 policies in 25 generations. It
selected the fixed-width baseline after the additional candidates failed
to improve its proved area. The original and selected mapped Ibex models
had identical cycle counts.

The no-M `matmult-int` ELF also ran on the elaborated Ibex model, with
10,064,167 original cycles and 130,127,257 rewritten cycles. Exit
status, UART, and the data/heap bytes matched. These are pre-mapping
simulation measurements.

The sign-and-shift policy fixes an additional raw word bit and admits a
smaller set of programs than the general RV32 lowering basis. Its area
was **0.29%** below the unconstrained baseline. The proof checked 14 tied
pins. Field attempts with counterexamples or proof timeouts remained
rejected. Under the no-M policy, software successfully replaced M
instructions, but the hardware proof timed out on the multiplier
datapath. The emitted hardware retains it. The measured 0.20% is the
fixed-width contract saving.

## Comparison

æSIP Table III reports an additional 5.9% geometric-mean minimum-area
reduction over its PDAG baseline at 1.2× latency and 17.0% in its
uncapped experiment. The matching benchmark names here include
`matmult-int`, for which æSIP reports 8.5% and 24.0%, and `md5sum`,
for which it reports 0.5% in both settings. Those numbers use SKY130
and iso-frequency physical comparisons against PDAG. This port uses
Nangate gate area, a different board and link image, and an unconstrained
Ibex baseline. It establishes execution and a small proved area gain on
the pinned core. [æSIP, Table III](https://jerrygao.me/assets/papers/aesip.pdf#page=10)

TAILOR's existing ARM results use a different datapath and are separately
reported for the [single-cycle core](results.md) and the
[seven-stage core](pipeline-results.md). The extracted ARM target replayed
the saved pipelined `md5sum` and `matmult-int` artifacts through the shared engine, including
static legality, software equivalence, and sequential proof/remapping.
See [reproduction and scope](riscv-ibex.md).
