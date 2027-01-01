"""gen_tqz.py ROOT [CHECK_LEAN]: prints tqZ, the joint table certificate's column thresholds of Qwen3-4B (the field tq of
a/lean/Models/Qwen3_4B/P.lean, copied unchanged from the joint paper) with the 101 columns that the rows of YES and GIVEN hold
at 0 (a/lookup/reserved_columns.json, yes_given_rows.zero_columns) set to 0, as one hexadecimal whole number (16 bits per column,
column c at bits 16 c .. 16 c + 15).  With CHECK_LEAN (a Lean file that defines `tqZ : Nat := <literal>`), it only compares the
two values and prints EQUAL or DIFFERENT on standard error."""
import json
import re
import sys


def lean_nat(src, name):
    m = re.search(r"^def " + name + r" : Nat := (.*)$", src, re.M)
    if m is None:
        raise SystemExit("no definition of " + name)
    e = m.group(1).replace("^", "**")
    if not re.fullmatch(r"[0-9a-fx+*() ]+", e):
        raise SystemExit("unexpected characters in " + name)
    return eval(e, {"__builtins__": {}}, {})


def main():
    root = sys.argv[1]
    tq = lean_nat(open(root + "/a/lean/Models/Qwen3_4B/P.lean").read(), "tq")
    zero = json.load(open(root + "/a/lookup/reserved_columns.json"))["yes_given_rows"]["zero_columns"]
    if len(zero) != 101 or len(set(zero)) != 101 or not all(0 <= c < 2560 for c in zero):
        raise SystemExit("unexpected reserved columns")
    tqz = tq
    for c in zero:
        tqz &= ~(0xFFFF << (16 * c))
    if len(sys.argv) > 2:
        other = lean_nat(open(sys.argv[2]).read(), "tqZ")
        sys.stderr.write("EQUAL\n" if other == tqz else "DIFFERENT\n")
        return
    print(hex(tqz))


main()
