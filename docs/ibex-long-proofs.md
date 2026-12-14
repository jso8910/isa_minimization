# Ibex with longer hardware proofs

These runs used the pinned æSIP Ibex Small core, the same Nangate
Liberty, and Yosys/ABC fast mapping. The unrestricted mapped area was
31,779.286. The earlier fixed-width baseline was 31,715.712.
See [core setup](riscv-ibex.md).

## Proof changes

`--resource-proof-seconds` allocates a shared pool for resource-removal
proofs within the existing tool budget. The hardware-only experiments
used `--budget 1200 --resource-proof-seconds 940`, giving each of two
initial resource proposals about 470 seconds including proof setup.
Handshake taint proofs use ABC PDR with abstraction refinement on the
same sequential witness.

The isolated multiplier proof passed in 105.62 seconds of ABC-reported
time and mapped to 27,404.916. A combined field-edit proof passed in
151.24 seconds and reached 26,605.054. A separate verification run proved and remapped that edit set.
Recognizing duplicate decode flops by their data and hold muxes exposed
six more candidate ties. This is discovery only. The sequential
certificate still checks the real flops and their initial states.

## Mapped area

| Policy or reference | Mapped area | Reduction from original |
|---|---:|---:|
| RV32IM, fixed-width bus constraints | 31,715.712 | 0.20% |
| Exclude all M, multiplier cut alone | 27,404.916 | 13.77% |
| Exclude all M, multiplier cut and 20 field ties | 26,605.054 | 16.28% |
| Exclude all M, with duplicate decode discovery | 25,369.218 | 20.17% |
| Constructive basis only | 27,404.916 | 13.77% |
| Exclude multiply, retain divide/remainder | 31,715.712 | 0.20% |
| Exclude divide/remainder, retain multiply | 31,715.712 | 0.20% |
| Ibex RTL configured with `RV32MNone`, fixed-width bus constraints | 24,782.156 | 22.02% |

The last row is a manually configured reference, with the same mapping
flow. Its area before fixed-width bus constraints was 24,849.454.
TAILOR's best automatic no-M map removes the multiplier and divider
numerator register. The division counter and three control-state bits
remain. Proof
counterexamples rejected the multiplier cut when the policy kept
multiply instructions. Narrower policies can also require harder proofs
because more instruction histories remain possible.


The 25,369.218 map passed independent proof and remapping.

## Embench on the 25,369.218 map

Mapped cycle counts include startup and C library code. Original and
rewritten executions agreed on exit status, UART bytes, and data memory.
The final map also matched the gate replay on the 27,404.916 map.

| Workload | Original cycles | No-M cycles |
|---|---:|---:|
| md5sum | 11,176,189 | 11,181,247 |
| statemate | 11,657,038 | 11,657,038 |

The separate `md5sum` GA scored 1,773 candidates in 24 generations and
selected a 27,404.916-area design. The ELF executed 3,304,204
instructions versus 3,275,424 originally. This search used interpreter
instruction counts and skipped gate simulation.

On the same isolated multiplier witness, ABC abstraction proved the
property in 61.55 seconds in a diagnostic run. Sequential sweeping
followed by ordinary PDR took 424.45 seconds. These are solver-reported
times from separate runs. A multiply-only exclusion that retained
division timed out on both resource groups.
