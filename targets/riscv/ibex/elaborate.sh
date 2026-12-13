#!/usr/bin/env bash
# Inputs are the pinned upstream Ibex and the public æSIP test artifact.
set -euo pipefail
ibex=$(realpath "$1")
aesip=$(realpath "$2")
output=$(realpath -m "$3")
adapter=$(realpath "$(dirname "$0")/tailor_ibex.sv")
mkdir -p "$(dirname "$output")"
cd "$ibex/rtl"

mapfile -t rtl < <(sed '/^\/\//d; /^$/d' ibex_core.f)
args=()
for path in "${rtl[@]}" ibex_branch_predict.sv ibex_csr.sv ibex_dummy_instr.sv ibex_icache.sv ibex_pmp.sv ibex_wb_stage.sv; do
    args+=("$path")
done
prim="$ibex/vendor/lowrisc_ip/ip/prim/rtl"
dv="$ibex/vendor/lowrisc_ip/dv/sv/dv_utils"
artifact_wrapper="$aesip/PdatScorrWrapper/ScorrPdat/ibex_core_with_rf.sv"
wrapper="$(dirname "$output")/ibex_core_with_rf.compat.sv"
# The artifact simulator pins an older register-file interface than its
# synthesis wrapper. The absent checks default to off and err_o is unused.
sed -E '/^[[:space:]]*\.(WrenCheck|RdataMuxCheck|err_o)[[:space:]]*\(/d; s/(\.we_a_i[[:space:]]*\(rf_we_wb\)),/\1/' "$artifact_wrapper" > "$wrapper"
"${YOSYS_SLANG:-yosys}" -m slang -Q -p     "read_slang --top tailor_ibex -D SYNTHESIS -I $prim -I $dv ${args[*]} $wrapper $adapter; hierarchy -check -top tailor_ibex; proc; flatten; opt_expr; opt_clean; memory_map; opt -nodffe -nosdff; dffunmap; bmuxmap; demuxmap; opt_expr; opt_clean; check -assert; write_json $output"
