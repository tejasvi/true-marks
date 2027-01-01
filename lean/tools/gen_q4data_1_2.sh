#!/bin/bash
# gen_q4data_1_2.sh ROOT OUT.lean   (interface 1.2) writes TM/Q4Data.lean: the frozen data of the true-marks file on Qwen3-4B,
# generated with jq from ROOT/alphabet.json, ROOT/a/lookup/name_codes.json, ROOT/a/lookup/layout.json,
# ROOT/a/lookup/layout_b.json, ROOT/a/lookup/reserved_columns.json, ROOT/a/lookup/sparse_veto_40.json, ROOT/a/arith/iface.json
# and ROOT/a/verdict/mark_vectors.json, and with gen_tqz.py (beside this script) from ROOT/a/lean/Models/Qwen3_4B/P.lean
# (their sha256 are written into the file).  ROOT is the project folder true-marks.
# Version 1.0 of this script (gen_q4data.sh) lacks the HASNAME columns (layout_b.json) and the columns of v40; version 1.1
# (gen_q4data_1_1.sh) lacks the thresholds tqZ.
set -u -o pipefail
T=$1; shift
AL=$T/alphabet.json; NC=$T/a/lookup/name_codes.json; LY=$T/a/lookup/layout.json; RC=$T/a/lookup/reserved_columns.json
IF=$T/a/arith/iface.json; MV=$T/a/verdict/mark_vectors.json; LB=$T/a/lookup/layout_b.json; SV=$T/a/lookup/sparse_veto_40.json
PL=$T/a/lean/Models/Qwen3_4B/P.lean; GT=$(dirname "$0")/gen_tqz.py
TQZ=$(python3 -I "$GT" "$T") || exit 1
OUT=$1
sh() { sha256sum "$1" | cut -c1-64; }
arr() { jq -r "$1 | map(tostring) | join(\", \")" "$2"; }
{
cat <<EOF
/-
TM.Q4Data (interface 1.2): the data of the true-marks file on Qwen3-4B that the interface fixes, generated
(gen_q4data_1_2.sh, jq and gen_tqz.py) from:
  alphabet.json                  $(sh $AL)
  a/lookup/name_codes.json       $(sh $NC)
  a/lookup/layout.json           $(sh $LY)
  a/lookup/layout_b.json         $(sh $LB)
  a/lookup/reserved_columns.json $(sh $RC)
  a/lookup/sparse_veto_40.json   $(sh $SV)
  a/arith/iface.json             $(sh $IF)
  a/verdict/mark_vectors.json    $(sh $MV)
  a/lean/Models/Qwen3_4B/P.lean  $(sh $PL)
Every table is a plain list of whole numbers (the name code words: of bits); nothing here is computed.
-/
import Mathlib

namespace TM.Q4

/-! ## Tokens (alphabet.json) -/

/-- the four new tokens -/
def markId : ℕ := $(jq -r '[.rows[] | select(.role=="mark")][0].id' $AL)
def yesId : ℕ := $(jq -r '[.rows[] | select(.role=="yes")][0].id' $AL)
def noId : ℕ := $(jq -r '[.rows[] | select(.role=="no")][0].id' $AL)
def givenId : ℕ := $(jq -r '[.rows[] | select(.role=="given")][0].id' $AL)

/-- the 474 names: (token id of the plain form, token id of the spaced form), by name index -/
def nameIds : List (ℕ × ℕ) := [$(jq -r '.names | map("(\(.plain_id), \(.space_id))") | join(", ")' $NC)]

/-- the 22-bit code word of each name (a/lookup/name_codes.json; weight 11, pairwise distance at least 8), by name index -/
def nameCode : List (List Bool) := [$(jq -r '.names | map("[" + (.code | map(if . == 1 then "true" else "false" end) | join(", ")) + "]") | join(", ")' $NC)]

/-- the ten digit tokens, by digit value -/
def digitIds : List ℕ := [$(jq -r '[.rows[] | select(.cls=="digit")] | sort_by(.value) | map(.id | tostring) | join(", ")' $AL)]

/-- the lone space token -/
def spaceId : ℕ := $(jq -r '[.rows[] | select(.cls=="space")][0].id' $AL)

/-- the signs, in this order: ␣= ␣+ ␣- ␣* ␣/ ␣// ␣% ␣< ␣> and the comma -/
def signIds : List ℕ := [$(jq -r '[.rows[] | select(.cls=="sign")] | map(.id | tostring) | join(", ")' $AL)]

/-- the nine break tokens -/
def breakIds : List ℕ := [$(jq -r '[.rows[] | select(.cls=="break")] | map(.id | tostring) | join(", ")' $AL)]

/-! ## Columns (a/lookup/layout.json, a/lookup/reserved_columns.json, a/arith/iface.json) -/

/-- the ten anchor columns (1.0 at a MARK) -/
def anchors : List ℕ := [$(arr '.anchors' $IF)]

/-- the support of the certified veto (its nonzero columns) -/
def vetoSupport : List ℕ := [$(arr '.veto_support' $IF)]

/-- the interface flag wf -/
def colWF : ℕ := $(jq -r '.IFACE.WF' $LY)

/-- the form flags, in this order: given, product, exact division, //, %, sum, <, >, = -/
def colForm : List ℕ := [$(jq -r '.IFACE.form | [.given, .product, .exact, .quot, .rem, .sum, .lt, .gt, .eq] | map(tostring) | join(", ")' $LY)]

/-- per slot 0..13: the flags name, number and found -/
def colName : List ℕ := [$(arr '.IFACE.name' $LY)]
def colNumber : List ℕ := [$(arr '.IFACE.number' $LY)]
def colFound : List ℕ := [$(arr '.IFACE.found' $LY)]

/-- per slot 0..13: the minus flag of a sum part (slots 2..13; 0 marks "no column" for slots 0 and 1) -/
def colMinus : List ℕ := [0, 0, $(jq -r '.IFACE.minus | [range(2;14) as $s | .[($s|tostring)]] | map(tostring) | join(", ")' $LY)]

/-- per slot 0..13: the 36 BCD bit columns, digit j (weight 10^j) and bit k (weight 2^k) at index 4 j + k -/
def colBit : List (List ℕ) := [$(jq -r '.IFACE.value | map("[" + (map(tostring) | join(", ")) + "]") | join(", ")' $LY)]

/-- the 36 BCD bit columns of V1 (the value after the last ␣=) and of V2 (the second value of // and %), index 4 j + k -/
def colV1 : List ℕ := [$(arr '.IFACE.V1' $LY)]
def colV2 : List ℕ := [$(arr '.IFACE.V2' $LY)]

/-- per slot 0..13: the 22 columns of the slot's name code (bit b of the code word at index b) -/
def colSlotCode : List (List ℕ) := [$(jq -r '.SLOTCODE | [range(0;14) as $s | .[($s|tostring)]] | map("[" + (map(tostring) | join(", ")) + "]") | join(", ")' $LY)]

/-- the record payload: the flag DF (the line defines a name), the 22 bits of the defined name's code word, and the 36 BCD
bits of the defined value (index 4 j + k) -/
def colDF : ℕ := $(jq -r '.PAYLOAD.DF' $LY)
def colDB : List ℕ := [$(arr '.PAYLOAD.DB' $LY)]
def colDV : List ℕ := [$(arr '.PAYLOAD.DV' $LY)]

/-- the 60 copy columns of the verdict rows (the record copy writes there) -/
def colCopy : List ℕ := [$(arr '.copy_columns' $LY)]

/-- POOL_A: the 518 columns that the parse's scratch, the look-up's temporaries and the arithmetic's codes use in turn (each
erased before the next); it holds the look-up temporaries and the arithmetic's 320 columns -/
def colPoolA : List ℕ := [$(arr '.pool_a' $LY)]

/-- the 320 columns of the arithmetic layers' codes -/
def colArith : List ℕ := [$(arr '.ARITH' $LY)]

/-- the 101 columns that the rows of YES and GIVEN hold at exactly 0 -/
def colReserved : List ℕ := [$(jq -r '.yes_given_rows.zero_columns | map(tostring) | join(", ")' $RC)]

/-- per slot 0..13: the parse's flag HASNAME_s (a/lookup/layout_b.json): the place of slot s holds a token that is not part of
the skeleton (slots 1..13; 0 marks "no column" for slot 0) -/
def colHasName : List ℕ := [0, $(jq -r '.HASNAME | [range(1;14) as $s | .[($s|tostring)]] | map(tostring) | join(", ")' $LB)]

/-- the 40 columns of the sparse veto v40 (a/lookup/sparse_veto_40.json; its weights are those of the full veto there) -/
def v40Cols : List ℕ := [$(arr '.columns' $SV)]

/-- the thresholds of the host facts: the joint table certificate's column thresholds (the field tq of
Models/Qwen3_4B/P.lean, copied unchanged from the joint paper) with the 101 columns that the rows of YES and GIVEN hold at 0
set to 0; 16 bits per column, column c at bits 16 c to 16 c + 15 (gen_tqz.py) -/
def tqZ : ℕ := ${TQZ}

/-! ## The mark vectors u_v (a/verdict/mark_vectors.json): the MARK holds exactly 2^49 u_v[c] on the support of u_v -/

/-- the exponent of the mark vectors -/
def markExp : ℕ := $(jq -r '.k' $MV)

/-- the support of u_YES, u_NO, u_GIVEN: the columns where the entry is +63 (pos) and -63 (neg); every other entry is 0 -/
def uPosYES : List ℕ := [$(jq -r '.vectors.YES.u | to_entries | map(select(.value > 0) | .key | tostring) | join(", ")' $MV)]
def uNegYES : List ℕ := [$(jq -r '.vectors.YES.u | to_entries | map(select(.value < 0) | .key | tostring) | join(", ")' $MV)]
def uPosNO : List ℕ := [$(jq -r '.vectors.NO.u | to_entries | map(select(.value > 0) | .key | tostring) | join(", ")' $MV)]
def uNegNO : List ℕ := [$(jq -r '.vectors.NO.u | to_entries | map(select(.value < 0) | .key | tostring) | join(", ")' $MV)]
def uPosGIVEN : List ℕ := [$(jq -r '.vectors.GIVEN.u | to_entries | map(select(.value > 0) | .key | tostring) | join(", ")' $MV)]
def uNegGIVEN : List ℕ := [$(jq -r '.vectors.GIVEN.u | to_entries | map(select(.value < 0) | .key | tostring) | join(", ")' $MV)]

end TM.Q4
EOF
} > "$OUT"
echo "wrote $OUT: $(wc -c < "$OUT") bytes"
