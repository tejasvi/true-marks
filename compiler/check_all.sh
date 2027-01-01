#!/bin/bash
# check_all.sh [PUBLIC_MODEL_DIR]
# Reruns every check of the added layers and prints one line per check, PASS or FAIL, then the totals. It works in its own
# folder, reads the layer files from ../builder, and writes its outputs into check_output/. Exit status 0 only if every check
# passed. Needs Python 3 with numpy.
#
# Without an argument, only the checks that need nothing beyond this material run. With the folder of the public Qwen3-4B
# (revision 1cfa9a72) as the argument, two more run: the rebuild of layers 1-12 and the margins of the verdict rows.
set -u
M=${1:-}
if [ -n "$M" ]; then M=$(cd "$M" && pwd) || { echo "no folder $1"; exit 2; }; fi
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE" || exit 2
B=../builder; O=check_output; PY="${PYTHON:-python3} -B"
mkdir -p $O
np=0; nf=0
ok() { echo "PASS  $1"; np=$((np + 1)); }
no() { echo "FAIL  $1 (see $2)"; nf=$((nf + 1)); }

# 1. every unit of the 15 layer files against the veto and block clauses of the arithmetic contract
if $PY -I block_check_layers.py $B/layers $B/read_layer.json $B/sparse_veto_40.json $O/block_check.json > $O/block_check.log 2>&1 &&
   grep -q '"units_failing_total": 0' $O/block_check.json; then
  ok "block check of the 15 layer files: 0 units failing the gate clause"
else no "block check of the 15 layer files" $O/block_check.log; fi

# 2. the same veto clause, checked by a second program written separately, with the margin 109727/10 of the sparse veto
if $PY -I check_veto_layers_k40.py 109727/10 $B/read_layer.json $B/sparse_veto_40.json $B/layers/layer*.json > $O/check_veto_layers.log 2>&1 &&
   grep -q 'TOTAL violations: 0' $O/check_veto_layers.log; then
  ok "veto clause of every unit, second program: 0 violations"
else no "veto clause, second program" $O/check_veto_layers.log; fi

# 3. the leads of the look-up heads, computed from layers 10 and 11 (at least 200 are needed)
if $PY -I leads_from_layer.py . $B/layers RotQwen3.lean $O/leads.json > $O/leads.log 2>&1 && cmp -s $O/leads.json leads_final.json; then
  ok "look-up leads from the layer files: $(grep 'leads of the final layer 11' $O/leads.log | sed 's/.*: //'), equal to leads_final.json"
else no "look-up leads" $O/leads.log; fi

# 4. the moduli of the residue checks of layers 13-15 and their tables of representatives, recomputed
if $PY -I moduli.py $O/moduli.json > $O/moduli.log 2>&1 && cmp -s $O/moduli.json moduli.json; then
  ok "moduli of the residue checks recomputed: equal to moduli.json"
else no "moduli of the residue checks" $O/moduli.log; fi

# 5. the arithmetic and decision layers 13-15: rebuilt from their tables, written as layer files, compared byte for byte, and
#    certified over every input their tables allow
mkdir -p $O/arith_build $O/arith_layers
if $PY -I build_arith.py iface.json mark_vectors.json moduli.json $O/arith_build > $O/build_arith.log 2>&1 &&
   cmp -s $O/arith_build/arith_layers.json arith_layers.json && cmp -s $O/arith_build/arith_columns.json arith_columns.json &&
   $PY -I write_layers.py $O/arith_build $O/arith_layers 13 > $O/write_layers.log 2>&1 &&
   cmp -s $O/arith_layers/layer13.json $B/layers/layer13.json && cmp -s $O/arith_layers/layer14.json $B/layers/layer14.json &&
   cmp -s $O/arith_layers/layer15.json $B/layers/layer15.json; then
  ok "layers 13-15 rebuilt from their tables: 3 of 3 layer files byte-equal"
else no "rebuild of layers 13-15" $O/build_arith.log; fi
if $PY -I cert_arith.py $O/arith_build iface.json moduli.json mark_vectors.json $O/cert_arith.json > $O/cert_arith.log 2>&1 &&
   grep -q '"result": "ALL CHECKS PASS"' $O/cert_arith.json && cmp -s $O/cert_arith.json cert.json; then
  ok "certificate of layers 13-15 over every allowed input: ALL CHECKS PASS, equal to cert.json"
else no "certificate of layers 13-15" $O/cert_arith.log; fi

if [ -n "$M" ]; then
  # 6. layers 1-12 rebuilt from the public model and the design files, byte for byte
  mkdir -p $O/rebuilt
  if $PY -I build_layers.py "$M" $B/read_layer.json . $O/rebuilt > $O/build_layers.log 2>&1; then
    same=0
    for n in 01 02 03 04 05 06 07 08 09 10 11 12; do cmp -s $O/rebuilt/layer$n.json $B/layers/layer$n.json && same=$((same + 1)); done
    if [ $same = 12 ]; then ok "layers 1-12 rebuilt from the public model: 12 of 12 byte-equal"
    else no "rebuild of layers 1-12: $same of 12 byte-equal" $O/build_layers.log; fi
  else no "rebuild of layers 1-12" $O/build_layers.log; fi
  # 7. the margins of the verdict rows against every other output row (at least 260 are needed)
  if $PY -I cut_tables.py "$M" $O/tables > $O/cut_tables.log 2>&1 &&
     $PY -I margins_cert.py $O/tables/embed_4b.bin $O/tables/fnorm_4b.bin $B/verdict_rows.json mark_vectors.json $O/margins.json \
        --mark-row mark_row_125.npy --need 260 > $O/margins.log 2>&1; then
    ok "verdict margins: $(grep -i 'worst certified gap' $O/margins.log | tail -n 1)"
  else no "verdict margins" $O/margins.log; fi
fi
echo "$np passed, $nf failed"
[ $nf = 0 ]
