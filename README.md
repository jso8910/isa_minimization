# ISA Minimization

## Genetic ISA Field Restrictions

The genetic ISA optimizer mutates and crosses over entries in
`ISACandidate.valid_field_uses`. During those GA reproduction steps, fields
marked with `InstructionField::register_read()`,
`InstructionField::register_write()`, or
`InstructionField::register_read_write()` are not selectable genes. Examples
include ARM register operand selectors such as `Rn`, `Rm`, `Rd`, and `Rs`.

## Program input restrictions

TAILOR makes two key assumptions about the input assembly:

1. For ARM32 specifically, no data processing operations (eg ADD, MVN, etc.) which impact the
   program counter are generated. If these operations were generated, they would make it incredibly
   difficult to optimize the ISA.
2. In general, all branch destinations should either be distinguishable as the start of a basic
   block by being either an immediate offset branch or by being immediately after another branch
   operation.

If these two assumptions are not met, TAILOR will not be able to guarantee the creation of a
functionally equivalent program.

## Compiling programs for ARM7TDMI

This guide is for Arch Linux, for now. Debian-based systems will be added later.

```
sudo pacman -S arm-none-eabi-newlib arm-none-eabi-gcc
```

To compile a progam, `main.c` to a destination binary `main.o`. You will also want to link your
startup files and include a linker script for your actual hardware, as well as an actual standard
library.

Programs should not include any meta-programming which reads instructions. That is, you shouldn't
ever do anything where you look at a memory address and change the execution of the program
depending on what instrution is at that memory address — the exact locations of certain instructions
and the exact instructions in a program will not be maintained by the superoptimization process.

```

patch -d newlib -p1 < newlib-no-mode-stack-init.patch

arm-none-eabi-gcc \
  -mcpu=arm7tdmi \
  -marm \
  -mfloat-abi=soft \
  -DNO_MODE_STACK_INIT \
  -I"$PWD/newlib/libgloss/arm" \
  -I"$PWD/newlib/include" \
  -I/usr/arm-none-eabi/include \
  -x assembler-with-cpp \
  -c "$PWD/newlib/libgloss/arm/crt0.S" \
  -o "$PWD/startup-override/crt0.o"

clang -target arm-none-eabi \
  -mcpu=arm7tdmi \
  -mfloat-abi=soft \
  -marm \
  -fno-jump-tables \
  -fno-exceptions \
  -fno-unwind-tables \
  -fno-asynchronous-unwind-tables \
  -fno-pic \
  --sysroot=/usr/arm-none-eabi \
  -save-temps=obj \
  -O3 \
  -c main.c -o out/main.o

arm-none-eabi-gcc \
  -mcpu=arm7tdmi \
  -marm \
  -mfloat-abi=soft \
  -B"$PWD/startup-override/" \
  out/main.o \
  -T main.ld \
  -Wl,-e,_start \
  -specs=nosys.specs \
  -Wl,--gc-sections \
  -Wl,-Map=out/main.map \
  -o out/main.elf
```


## Greenthumb

ISA notes: superoptimization must reject instructions which modify the PC (ie branch operations or
other similar operations). It must, however, also not be affected by the program counter being a
live-out register (the only concern is, if the semantic effect of the modification to the PC is
encoded by each)
## ARM32 prototype rewrite

The rewrite command needs `clang`, the `arm-none-eabi` tools, Racket, and Z3. It builds a
workdir copy of newlib if `build-newlib` is absent there. The repository's newlib source
and patch are only read. The workdir contains the generated assembly, rebuilt archives,
GreenThumb cases, and final ELF. The workdir build passes
`--disable-newlib-supplied-syscalls`; `libnosys` provides placeholder system calls,
so this prototype does not provide host I/O.

```sh
cargo run --example arm32_rewrite -- --emit-max-candidate /tmp/arm32-max.json
cargo run --example arm32_rewrite -- program.c \
  --candidate /tmp/arm32-max.json --workdir /tmp/arm32-rewrite
cargo run --example arm32_rewrite -- program.c \
  --candidate /tmp/arm32-max.json --workdir /tmp/arm32-rewrite \
  --rewrite-instructions 4
```

The default rewrites whole basic blocks. `--rewrite-instructions N` partitions eligible
runs within each basic block into nonoverlapping groups of at most `N` instructions. The
last group can be shorter. Immutable instructions and source-file boundaries always end a
group. `N` must be positive. The command prints the final ELF path.

The candidate JSON has `active_forms`, mapping every ISA instruction name to its active
form names, and `field_uses`, mapping every field name to either
`{"kind":"uses","patterns":["...", ...]}` or
`{"kind":"variable_bits","pattern":"..."}`. The latter pattern can also be `null`.
Patterns have the field's width and use `0`, `1`, and `x`. Edit a generated maximal
candidate to remove forms or narrow field patterns; the command validates the complete
file before compiling.

To exercise both grouping modes, a scratch replacement, and a GreenThumb rewrite with
proof metadata and final ELF candidate checks, run:

```sh
tests/arm32_rewrite_e2e.sh /tmp/arm32-rewrite-e2e
```

This checks local rewrites and every decoded linked executable instruction against the
candidate. It does not prove semantic equivalence of the entire linked program.

## ARM32 ISA optimization output

The optimizer command uses the ARM32 configuration in
`tests/arm32_isa_optimization.rs` and writes its best candidate as JSON that
`arm32_rewrite` can read. It accepts either a text file with one 32-bit
binary instruction per line, as in `examples/matdet_stdlib.bin`, or a C source.
For C input it compiles and links the source with newlib in the specified
workdir and optimizes the decoded linked instructions before any rewrite.

```sh
cargo run --example arm32_optimize -- examples/matdet_stdlib.bin \
  --output /tmp/arm32-optimized.json --generations 10
```

The test configuration defaults to 10,000 generations, a population of 50,
four elites, and seed `0xA32`. Use `--generations`, `--population`, `--elite`,
`--seed`, `--netlist`, and `--stdcell` to change those settings. This command
writes candidate JSON and a commented optimized netlist beside it (`.v`). Use
`--netlist-output FILE` to choose another netlist path. The existing `optimize()`
entrypoint keeps its gate netlist output behavior.

For an Embench `matmult-int` example, the rewrite command needs one C
translation unit. With the local Embench checkout, create a wrapper and
rewrite it as follows:

```sh
EMBENCH=/home/jason/Research/cores/riscv/third_party/embench-iot
cat > /tmp/embench-matmult.c <<EOF2
#define GLOBAL_SCALE_FACTOR 1
#include "$EMBENCH/src/matmult-int/matmult-int.c"
int main(void) {
    initialise_benchmark();
    int result = benchmark();
    return !verify_benchmark(result);
}
EOF2
CPATH="$EMBENCH/support" cargo run --example arm32_optimize -- \
  --source /tmp/embench-matmult.c --workdir /tmp/embench-matmult-work \
  --output /tmp/embench-matmult-candidate.json \
  --generations 1 --population 3 --elite 1
CPATH="$EMBENCH/support" cargo run --example arm32_rewrite -- \
  /tmp/embench-matmult.c --candidate /tmp/embench-matmult-candidate.json \
  --workdir /tmp/embench-matmult-work --rewrite-instructions 4
```

The first command writes the candidate JSON and commented netlist before the
second starts rewriting. This one-generation run is a quick example; increase
`--generations` and `--population` for a longer search. The rewrite command
reports the baseline and final linked `text + data` size, including byte and
percentage change. Its last line is the resulting ELF path, and it checks that
ELF against the candidate.

Candidate generation preserves the concrete encodings of static instructions
present in the linked input program when they have no scratch replacement path,
including instructions emitted by assembly macros. This is a hard validity
requirement: repairs restore only the needed forms and field values, while other
encodings sharing those fields remain restrictable. Scratch-rewriteable static
instructions can still be removed. Regenerate candidate JSON files produced
before this requirement was added.

ARM32 instructions that read PC are also treated as immutable, including call
setup instructions such as `movne lr, pc` before `bxne r3`. They are isolated
from preceding rewrites so spill restores finish before the call setup and do
not break its return address. This metadata is applied to both linked ELF and
binary optimizer inputs; the required support remains specific to the encodings
present in the input program.

The rewriter runs up to `THREAD_COUNT` block rewrite jobs concurrently. Its default
is one fewer than the available logical CPU count (`nproc - 1`), with a minimum of
one job. Each GreenThumb search uses one worker (`GREENTHUMB_CORES = 1`). Retries
and isolated instruction searches for a block remain within that block's job.

All jobs use the same immutable assembly/liveness snapshot and separate search and
assembly-check files. Completed jobs stage one replacement for their original
window, including any isolated rewrites. Source edits are applied in reverse source
order only after the complete batch succeeds; a faster job cannot move a slower
job's instructions or invalidate a later split. A failed job prevents the batch
from applying partial replacements.

GreenThumb initially searches for a proven rewrite for 60 seconds. If that fails
without a reported scratch-register shortage, the ARM32 rewriter starts a fresh
180-second search with the same registers, liveness, and instruction budget before
trying spills. A reported shortage skips that longer attempt. Its logs are kept
in the block's `no_spill_retry` directory. If search still fails, the rewriter
retries with one, two, and then three scratch registers saved on the stack. Three is the
maximum number of saved registers per search, including isolated instruction searches;
plans needing more are skipped. It borrows only live-through registers unused by
the original block and restores them after the replacement. Saves and restores use scalar `str`/`ldr` with SP writeback,
so they also work when `push`/`pop` and block transfers are excluded. Restricted
scalar instructions must themselves receive a proven, candidate-compatible
rewrite. Spill frames preserve stack alignment and remain separate from
GreenThumb's scratch memory. Blocks that refer to SP or PC cannot use this
fallback. Retry inputs, logs, and the complete wrapped assembly are retained in
the block's `spill_retry_*` directories under the workdir.

After these block retries are exhausted, a multi-instruction window receives one
final fallback: every unsupported instruction is searched separately, and supported
instructions stay in their original order. Each isolated search inherits the normal
parent window's search length (twice the original instruction count, capped at 12),
rather than always starting at 12 instructions. For example, a four-instruction
window and each of its isolated searches start with eight candidate instructions.
Each isolated search uses the same timeout sequence and three-register spill cap.
Liveness at each new boundary is computed using the original window's global live-outs,
including the ARM calling-convention adjustments; only the individual NZCV flags that
are live are exported to GreenThumb. This preserves dependencies such as carry between
`adds` and `adc`. Isolation can impose stricter intermediate-state requirements,
so it does not guarantee a rewrite. Singleton failures do not split recursively.

The fallback keeps inputs and search logs in
`block_N/split_retry/instruction_I/`, where `I` is the original instruction index.
A combined `split_retry/wrapped.s` is staged only when every unsupported instruction
has a proven replacement and the combined sequence passes candidate checks. Parser,
assembly, and validation errors remain fatal. No partial fallback is applied when a
later instruction fails.

GreenThumb's flag-writing opcode bias applies only to live flags written by the
source window. Flags passed through unchanged, such as Z across non-S `mvn`, do
not trigger the bias. Partial flag updates are tracked independently, including
preserved V and carry preserved by an unrotated immediate or `lsl #0`. When bias
is enabled it prefers opcodes that write the required flags; all other legal
opcodes remain reachable.

Each proven GreenThumb rewrite and each applied scratch-template replacement prints
its source file and one-based line number to stderr in cyan (when terminal color is
enabled). Successful block, isolated-instruction, and spill-instruction searches all
produce these messages.

Proven GreenThumb outputs are learned automatically into
`WORKDIR/rewrite_templates.json`. The new cache contains no handwritten recipes and
does not learn from failed searches or from the existing scratch-template catalog.
Registers become generic parameters; their aliasing is retained, SP/PC remain fixed,
and additional temporary registers are allocated only from dead, unused GPRs.
Conditions and immediates remain specific to the source pattern.

The cache is shared by concurrent jobs and loaded on subsequent runs in the same
workdir. Each search/retry checks it again, so a completed search can supply a recipe
to another job that later retries or splits. Before reuse, every instantiation is
assembled, checked against the current candidate ISA, and re-proved by GreenThumb's
validator with the actual registers, live flags, memory effects, and stack policy.
A failed check falls back to search. Proof logs are retained beside the search in
`*.template_checks/`; a successful hit writes `cache_hit.txt` and reports success in
cyan. Persistent updates are serialized and atomically renamed.

At startup, the rewriter prints the cache filename and number of templates loaded.
Completed blocks and isolated instructions use the same cyan
`GreenThumb rewrite succeeded at FILE:LINE` prefix, including cache hits. A parent
block also gets a completion message after all its isolated rewrites succeed.
Entering the split fallback alone is not a success; failed or incomplete fallbacks
do not print a success message.

Completion messages include the route (`initial`, `longer_no_spill`, `spill`, or
`split`), attempt/search counts, verified cache-hit counts, maximum saved-register
count, isolated-instruction progress, and elapsed time. `cache_used=true` means a
cache result contributed to the final replacement. Counters include all attempts,
including discarded candidates and failed parent searches, so cache-hit counts can
be nonzero even when the final replacement has `cache_used=false`.

Machine-readable history is written to:

- `WORKDIR/rewrite_metrics.json`: run totals and per-block histories, also on normal
  search failure before the final error is reported.
- `block_N/rewrite_metrics.json`: the complete logical block result, including splits.
- Each search window's `search_metrics.json`: its attempt history and selected attempt.
- Each attempt's output directory contains `attempt_metrics.json`: stage, search
  length, timeout, spill count, elapsed time, cache proof/ISA rejection counters,
  cache hits, whether a stochastic search ran, and its outcome.

The learned cache is a versioned JSON object with a `templates` array. Each entry
has `source` (the normalized source pattern), `replacement` (parameterized assembly),
`temporaries` (the number of additional registers), and `proof` (the original search
output directory for reference). `{r0}`, `{r1}`, etc. bind source registers in
first-occurrence order; `{t0}`, etc. bind additional dead registers. On load,
`serde_json` deserializes the file into `CacheFile`/`Template` Rust structs and indexes
them in `RewriteTemplates`' mutex-protected `BTreeMap`. No Rust source is generated.
The file is created when the first new proven template is learned, persists across
runs in the same workdir, and is rewritten atomically when new entries are added.
The stored proof path is provenance; each reuse still requires a fresh proof.
