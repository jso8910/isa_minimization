# Concrete evaluation of instruction semantics

`tailor_core::evaluator` runs the effects in an `ISA` on concrete values. Use it
as an oracle for a native interpreter or a new ISA definition. It walks
expression trees, so it does not replace the native interpreters.

```rust
use tailor_core::evaluator::{PcConvention, PreparedInstruction};

let decoded = isa.decode(&bits).expect("legal encoding");
let instruction = PreparedInstruction::new(&decoded, &isa)?; // once per encoding
let target = PcConvention::RV32.step(&instruction, &mut state)?; // many times
```

## API

| Item | Purpose |
|---|---|
| `PreparedInstruction::new` | Substitute fields and derived values, fold constants, check widths and register names |
| `PreparedInstruction::writes`, `writes_into` | Compute a `WriteSet` from the pre-state without changing it. `writes_into` reuses buffers. |
| `WriteSet::{registers, memory, pc, commit}` | Inspect the simultaneous writes or apply them |
| `PreparedInstruction::execute` | Compute and commit. Return the value written to the PC, if any. |
| `PcConvention::step` | `execute` with a PC read offset and a fallthrough rule |
| `evaluate` | Evaluate one expression that has no fields or derived values |
| `ReadState`, `State` | Adapter traits for a target's registers and bytes |

`MachineState` implements `State` as a sparse map. It is the type of a Z3
counterexample. An absent register or byte is an error on reads and writes, so
insert a placeholder for each location a program may define. A dense adapter
can report `Unmapped`, `Uninitialized`, `ReadOnly` and `Misaligned` separately.
`register_width` describes a register that exists even if it has no value yet.

## Semantics

1. All guards, destinations and values read the pre-state. Writes commit
   together after every check passes, so an error leaves the state unchanged.
2. Two enabled writes to one register or byte are an error, even with equal
   values. The Z3 model instead keeps the last effect. Definitions should
   exclude such encodings with a form predicate.
3. A disabled effect and the untaken arm of a `Select` do not read state. A
   predicated load therefore cannot fault. Their widths are still checked.
4. Conditions fixed by the encoding are decided in `new`. What they rule out
   is not part of the decoded instruction and is not checked. The ARM store
   definition relies on this to cover byte and word transfers.
5. A register named by the encoding must be in `ISA::registers`, or be the SP
   or PC, with the same identifier width and value width.
6. Memory is little-endian. Byte addresses wrap at the address width.

Every error is an `EvalError`: an unresolved or recursive name, a width
mismatch, an unknown register, a refused access or a conflicting write.

The evaluator does not know an ISA's alignment rules. Check them in
`ReadState::check_access`. An always-zero register needs no state if the
definition selects zero for its reads and guards its writes.

## Program counter

Effects describe PC writes and have no fallthrough rule. `execute` treats the
PC as an ordinary register and never advances it. `step` keeps the address of
the next instruction in the PC register. During the instruction, PC reads
return that address plus `read_offset`, which is 8 for ARM state because its
definitions assume PC+8, and 0 for RISC-V. Without a PC write, `step` adds
`instruction_bytes`. It does not check the alignment or mode bits of a target.

## Division

`UnsignedDivide` and `UnsignedRemainder` follow SMT-LIB `bvudiv` and `bvurem`.
A zero divisor yields all ones and the dividend, which also matches RISC-V
`DIVU` and `REMU`. `riscv_signed_divide` and `riscv_signed_remainder` build
`DIV` and `REM` from them:

| Case | Quotient | Remainder |
|---|---|---|
| Zero divisor | -1 | Dividend |
| Minimum / -1 | Minimum | 0 |
| Otherwise | Rounded toward zero | Takes the dividend's sign |

An ISA with other rules, such as Arm `SDIV` with zero, must select its own
result for those operands.

## Tests

`cargo test -p tailor-core evaluator` checks errors, commits and PC handling,
and compares with Z3. The comparison covers every operator at eight widths from
1 to 128 bits on edge and random operands, plus four-instruction sequences with
state reads, guards and wrapping addresses. `cargo test -p tailor-core division`
checks the signed rules over all 4-bit inputs and proves them for all 8-bit
inputs. Constant folding in `Expr::collapse` shares its arithmetic with the
evaluator, so Z3 is the independent check.
