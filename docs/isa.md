# Defining a restriction

The supplied [ARM description](../isa/arm.json) follows Chapter 4 of the ARM7TDMI manual. Each form specifies its name, hexadecimal mask, required value, and shared fields. Bits use zero-based ARM numbering. Comma-separated slices concatenate from most to least significant. Encoding exceptions resolve overlaps before global exclusions apply.

A policy removes every instruction matching any expression in `exclude`. For example, to prohibit a set second-lowest immediate shift bit in all applicable forms, use

```json
{"exclude":[{"field":"shift_imm","mask":2,"eq":2}]}
```

To prohibit register-offset loads that overwrite their address register and also exclude long multiplication, use

```json
{"exclude":[
  {"all":[{"form":"mem_reg"},{"field":"l","eq":1},{"field":"rd","same":"rn"}]},
  {"form":"long"}
]}
```

| Predicate | Meaning |
|---|---|
| `form` | Exact form name or prefix ending in `*` |
| `field`, `eq` | Exact value, optionally after bitwise AND with `mask` |
| `field`, `range` | Inclusive pair of unsigned bounds |
| `field`, `same` | Equality of two equal-width fields |
| `any`, `all` | Disjunction or conjunction of child expressions |
| `not` | Complement of a child expression |

A field comparison is false outside forms declaring that field. Scope negation explicitly when needed. `cond` and `word` apply to every form. Boolean combinations of masked `word` predicates can describe any set of 32-bit encodings. Numeric policy literals are decimal JSON integers. Both hardware backends accept this policy format. The [pipeline flow](pipeline-support.md) evaluates the same predicate for decode-derived input ties and sequential resource removal.

## Computational completeness

The language can describe machines that cannot run general programs.
Automatic search and C rewriting require the constructive fallback basis.
Pipeline `specialize --hardware-only` accepts any nonempty encoding subset
and reports the basis check separately. `isa/basis.json` selects only that basis. It includes unconditional B and four single-flag branch tests, unshifted arithmetic and logic, the shifts needed for flag handling, indirect MOV to PC, and byte/word memory access. See [fallback bases](fallback-basis.md) and `lower::basis` for exact masks.

For example, subtract a register from itself to obtain zero. Complement zero, double it, then complement again to obtain one. Shift and add to build any constant. XOR can use OR, AND and complement. This permits removing the entire immediate data-processing form or every EOR.

Together these implement constant construction, unbounded loops and addressable storage under the usual idealization of extensible memory. Actual execution has finite 32-bit addresses and board limits. This is a sufficient test. Some general-purpose subsets with different primitives will be rejected.

## Coverage

The ARM-state backend covers the sixteen data operations, predication, NZCV, shifts and rotates, B/BL/BX, short and long multiply including accumulation, single and block transfers, halfword and signed loads, and SWP/SWPB. Excluded are Thumb execution, coprocessor instructions, PSR transfers, privileged modes, exception entry/return and software interrupts. The encoding predicate conservatively retains some architecturally unpredictable operands. Do not depend on their behavior.

The supplied core exposes external register, RAM and bulk-transfer interfaces. The `probe` command observes write enables, addresses, control signals and PC at a fixed input and state. Examples include dual write enables on long multiplies, separate signed load modes and bulk enables for LDM and STM. This is evidence of decode support. The complete behavior of external components, atomicity of SWP and Thumb transitions cannot be inferred from these observations. See [porting](porting.md) for the backend files.

## Search configuration

The `search` object in the ISA definition controls automatic proposals. `forms` excludes entire families, `values` excludes individual field values, and `bits` tests each bit for one. Each `scoped_rules` expression is also tried within each `scoped_forms` selector. Duplicate or empty rules and any that would remove a basis instruction are discarded. The remaining rules form at most 128 genes. The policy language has no such rule count limit. Use `anchor` for a second, cheaper synthesis calibration design.
