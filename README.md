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
