#!/usr/bin/env bash
# Compile one gate model against the board, preserving the original core files.
set -eu
rtl="${4:-examples/arm32/arm32_single_cycle}"
runtime=$(dirname "$0")
mkdir -p "$1"
sed 's/define AWIDTH 8/define AWIDTH 32/' "$rtl/params.vh" > "$1/params.vh"
# Use behavioral Liberty models to avoid unsupported UDP scheduling.
yosys -Qq -p "read_liberty -ignore_miss_func -ignore_miss_dir \"$3\"; write_verilog -noattr \"$1/cells.v\""
exec verilator --binary --timing -j 4 -Wno-fatal --top-module arm32_cycle_tb --Mdir "$1/obj" -I"$1" "$runtime/cycle_tb.v" "$2" "$1/cells.v" "$rtl/regfile.v"
