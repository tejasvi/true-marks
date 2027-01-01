#!/usr/bin/env python3
"""Compare the library norm's definitions, restated in TM/Lib32Norm.lean, with the copied Chip/LibNorm.lean, byte for byte.

For each name, the block is the definition's doc comment (from its line starting with "/--"), the declaration line, and every
following line up to the next empty line.  Only the namespace line of the two files may differ; it is not part of any block.
Usage (in the folder lean/): python3 tools/libnorm_compare.py copies/Chip/LibNorm.lean TM/Lib32Norm.lean
"""
import hashlib
import re
import sys

NAMES = ["OneOver", "squares", "FactorLines", "LibFactor", "EntryLines", "LibNormG", "LibNorm"]

def block(lines, name):
    pat = re.compile(r"^(def|structure) " + re.escape(name) + r"\b")
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    if len(idx) != 1:
        raise SystemExit(f"{name}: found {len(idx)} declarations")
    i = idx[0]
    j = i
    while j > 0 and not lines[j].startswith("/--"):
        j -= 1
    if not lines[j].startswith("/--") or any(lines[k].strip() == "" for k in range(j, i)):
        raise SystemExit(f"{name}: no doc comment directly above")
    k = i
    while k + 1 < len(lines) and lines[k + 1].strip() != "":
        k += 1
    return "".join(lines[j:k + 1])

def main():
    a, b = sys.argv[1], sys.argv[2]
    la = open(a, encoding="utf-8").readlines()
    lb = open(b, encoding="utf-8").readlines()
    ok = True
    for n in NAMES:
        ba, bb = block(la, n), block(lb, n)
        ha = hashlib.sha256(ba.encode()).hexdigest()
        hb = hashlib.sha256(bb.encode()).hexdigest()
        same = ba == bb
        ok = ok and same
        print(f"{n:12s} {'SAME' if same else 'DIFFERENT'}  {len(ba.splitlines())} lines  sha256 {ha[:16]} / {hb[:16]}")
    print("ALL SAME" if ok else "NOT ALL SAME")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
