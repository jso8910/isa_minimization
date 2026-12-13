#!/usr/bin/env bash
# Each run keeps the profile, policy, attempts, ELF files and verification logs.
set -euo pipefail
: "${EMBENCH:?Set EMBENCH to an Embench-IoT checkout}"
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-3}
export OUT=${OUT:-bench-results/optimized}
mkdir -p "$OUT"
cargo build --release --locked --bin tailor
run_one() {
    local name=$1
    local dir="$OUT/$name"
    local -a opts=()
    if [[ -n ${TAILOR_CORE:-} ]]; then opts+=(--core "$TAILOR_CORE"); fi
    if [[ -n ${TAILOR_PIPELINE_BINDING:-} ]]; then
        : "${TAILOR_CORE:?Set TAILOR_CORE to the elaborated pipeline JSON}"
        opts+=(--pipeline-binding "$TAILOR_PIPELINE_BINDING")
    fi
    if [[ -n ${DATABASE:-} ]]; then opts+=(--database "$DATABASE"); fi
    if [[ -n ${CAP:-} ]]; then opts+=(--max-slowdown "$CAP"); fi
    if [[ ${GATES:-1} == 0 ]]; then opts+=(--no-rtl); fi
    if [[ ${COLD:-0} == 1 ]]; then opts+=(--no-cache); fi
    echo "Running $name"
    target/release/tailor optimize "$EMBENCH/src/$name" --budget "${BUDGET:-240}" --searches "${SEARCHES:-32}" --schedule "${SCHEDULE:-payoff}" -o "$dir" "${opts[@]}" >"$dir.log" 2>&1 &&
    target/release/tailor verify "$dir" --budget "${VERIFY_BUDGET:-180}" "${opts[@]}" >>"$dir.log" 2>&1 || { tail -8 "$dir.log"; return 1; }
}
export -f run_one
if [[ $# -eq 0 ]]; then set -- "$EMBENCH"/src/*/; fi
for f in "$@"; do basename "$f"; done | xargs -P "${JOBS:-1}" -n1 bash -c 'run_one "$1"' _
