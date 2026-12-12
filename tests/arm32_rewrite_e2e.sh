#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
workdir="$(realpath -m "${1:-/tmp/tailor-arm32-rewrite-e2e}")"
mkdir -p "$workdir"
fixture="$PWD/tests/fixtures/arm32"

cargo run --quiet --example arm32_rewrite -- --emit-max-candidate "$workdir/max.json" >/dev/null
python3 - "$workdir" <<'PY'
import json, pathlib, sys
root = pathlib.Path(sys.argv[1])
maximal = json.loads((root / 'max.json').read_text())
for name, instruction, form in (
    ('no-mul', 'multiply_ops_mul', 'base'),
    ('no-mvn', 'move_s0_reg_op2', 'mvn_register_immediate_shift'),
):
    candidate = json.loads(json.dumps(maximal))
    candidate['active_forms'][instruction].remove(form)
    (root / f'{name}.json').write_text(json.dumps(candidate, indent=2) + '\n')
PY

run_rewrite() {
    local source="$1" candidate="$2"
    shift 2
    local elf
    elf="$(cargo run --quiet --example arm32_rewrite -- "$fixture/$source" --candidate "$workdir/$candidate" --workdir "$workdir" "$@" | tail -n 1)"
    test -s "$elf"
}

run_rewrite simple.c max.json
run_rewrite simple.c max.json --rewrite-instructions 4
run_rewrite dead_mul.c no-mul.json --rewrite-instructions 4
grep -q 'scratch replacement' "$workdir/out/main.s"
run_rewrite mvn.c no-mvn.json --rewrite-instructions 1
# A fresh walk and a cache hit both require a fresh solver proof.
grep -q '"succeeded": 1' "$workdir/rewrite_metrics.json"
find "$workdir" -path '*/block_*/result.txt' -exec grep -l -x proved {} + | grep -q .
echo "ARM32 basic-block, window, scratch, and STOKE rewrites passed: $workdir/out/main.elf"
