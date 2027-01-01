#!/bin/bash
# full_replay.sh: the second checker, leanchecker, on every module of a list, by module name. Each module runs in its own systemd
# scope, capped in memory (12 GiB, or the module's cap from the list of big modules), without swap, at nice 10. leanchecker
# re-checks in the kernel every declaration of the named module, with the module's imports loaded from their compiled files; so
# a run over every module of a build re-checks every declaration of the build once.
#
# Usage: full_replay.sh TREE BUILD LIST BIG OUT [J]
#   TREE   the Lean tree (leanchecker runs in it)
#   BUILD  the folder of the compiled modules (BUILD/X/Y.olean for the module X.Y); it follows MATHLIB_PATH on LEAN_PATH
#   LIST   module names, one per line, in import order (tools/replay_list.py writes every module of the tree)
#   BIG    lines "MODULE CAP_GIB" for the modules known to need more than 12 GiB (tools/REPLAY_BIG.txt); '#' starts a comment
#   OUT    the record: one line per run ("replay MODULE rc N wall S s cap C G"), then a summary; leanchecker's output per
#          module in OUT.logs/
#   J      how many modules run at once (default 1: one at a time)
# Environment: PATH must reach the toolchain named in lean-toolchain (lean, leanchecker); MATHLIB_PATH must hold the compiled
# module folders of Mathlib and its packages, colon-separated. Needs passwordless sudo for systemd-run --scope.
# A module killed for memory below AGAIN_CAP (exit code 137; AGAIN_CAP defaults to 40 GiB) is run once more at AGAIN_CAP; the
# summary lists every module that ran with more than 12 GiB. leanchecker is never called without a module name: without one it replays whole libraries.
set -u

if [ "${1:-}" = "--one" ]; then
  # one run: --one TREE BUILD LOGS MODULE CAP
  tree=$2; build=$3; logs=$4; m=${5:-}; cap=${6:-12}
  case "$m" in ''|*[!A-Za-z0-9_.]*) echo "replay ${m:-?} rc 2 wall 0 s cap ${cap}G (not a module name; not run)"; exit 0;; esac
  case "$cap" in ''|*[!0-9]*) echo "replay $m rc 2 wall 0 s cap ?G (bad cap; not run)"; exit 0;; esac
  s=$(date +%s)
  sudo -n systemd-run --scope -q -p MemoryMax="${cap}G" -p MemorySwapMax=0 --uid="$(id -u)" --gid="$(id -g)" \
    env -C "$tree" PATH="$PATH" LEAN_PATH="$MATHLIB_PATH:$build" HOME="$HOME" nice -n 10 \
    leanchecker "$m" > "$logs/$m.log" 2>&1
  rc=$?
  echo "replay $m rc $rc wall $(( $(date +%s) - s )) s cap ${cap}G"
  exit 0
fi

TREE=$(cd "${1:?TREE}" && pwd) || exit 2
BUILD=$(cd "${2:?BUILD}" && pwd) || exit 2
LIST=${3:?LIST}; BIG=${4:?BIG}; OUT=${5:?OUT}; J=${6:-1}; AGAIN=${AGAIN_CAP:-40}
: "${MATHLIB_PATH:?set MATHLIB_PATH to the compiled module folders of Mathlib and its packages}"
LOGS=$OUT.logs
mkdir -p "$LOGS"
SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")

# the cap of each module: its line in BIG, else 12
JOBS=$OUT.jobs
awk 'NR == FNR { if ($1 !~ /^#/ && NF >= 2) cap[$1] = $2; next }
     NF { print $1, (($1 in cap) ? cap[$1] : 12) }' "$BIG" "$LIST" > "$JOBS"

{
  echo "FULL REPLAY start $(date -u +%FT%TZ)"
  echo "toolchain: $(lean --version | head -n 1)"
  echo "modules: $(wc -l < "$JOBS"), at most $J at once; cap 12 GiB unless $(basename "$BIG") names a larger one"
} > "$OUT"

# first runs
xargs -P "$J" -L 1 bash "$SELF" --one "$TREE" "$BUILD" "$LOGS" < "$JOBS" >> "$OUT"

# second runs at AGAIN_CAP for the modules killed for memory below that cap
awk -v a="$AGAIN" '$1 == "replay" && $4 == "137" { c = $9; sub(/G$/, "", c); if (c + 0 < a + 0) print $2, a }' "$OUT" > "$OUT.again"
if [ -s "$OUT.again" ]; then
  echo "second runs at $AGAIN GiB: $(wc -l < "$OUT.again")" >> "$OUT"
  xargs -P 1 -L 1 bash "$SELF" --one "$TREE" "$BUILD" "$LOGS" < "$OUT.again" >> "$OUT"
fi

# summary: the last run of each module decides
awk '$1 == "replay" { rc[$2] = $4; cap[$2] = $9 }
     END {
       n = 0; ok = 0; bad = ""; big = ""
       for (m in rc) { n++; if (rc[m] == "0") ok++; else bad = bad " " m " (rc " rc[m] ")"
                       c = cap[m]; sub(/G$/, "", c); if (c + 0 > 12) big = big " " m " (" cap[m] ")" }
       print "modules " n ", rc 0: " ok ", failures: " (n - ok)
       print "failed:" (bad == "" ? " none" : bad)
       print "ran with more than 12 GiB:" (big == "" ? " none" : big)
     }' "$OUT" >> "$OUT"
echo "FULL REPLAY end $(date -u +%FT%TZ)" >> "$OUT"
tail -n 4 "$OUT"
