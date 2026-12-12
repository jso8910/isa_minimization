#!/usr/bin/env bash
# Exercise a synthesized core with the same Liberty functions used for mapping.
set -euo pipefail
mkdir -p target
tmp=$(mktemp -d target/flags.XXXXXX)
trap 'rm -f "$tmp/cells.v" "$tmp/sim"; rmdir "$tmp"' EXIT
yosys -Qq -p "read_liberty -ignore_miss_func -ignore_miss_dir examples/NangateOpenCellLibrary_typical.lib; write_verilog -noattr $tmp/cells.v"
iverilog -g2012 -s conditional_flags -o "$tmp/sim" tests/conditional_flags.v "${1:-examples/arm32_core_syn.v}" "$tmp/cells.v"
vvp "$tmp/sim"
