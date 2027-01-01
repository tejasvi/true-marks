#!/usr/bin/env python3
"""The row that shows why the rule for 2560-entry norms needs a condition on the depth of the addition tree.

A library that meets Lib32 (each 32-bit rounding exact where 24 bits suffice, otherwise off by at most 2^-23 relative, sums
in any order) may add the 2560 squares of a row one by one.  Row: the first entry v (1.0 in the basic form), then 2559 entries
x whose square is just under half a step of 32-bit numbers at 1 (round to nearest) or just under a whole step (cutting off):
every square is lost, and the sum of the squares, rho and the normalised entries are off by far more than 2^-16.
Exact rational arithmetic throughout (fractions.Fraction); no floating point is used for any number that is reported.
"""
from fractions import Fraction as F
import math

def round_bits(y, p, mode):
    """y rounded to p significant bits: mode 'near' (to nearest, ties to even) or 'cut' (towards zero)"""
    if y == 0:
        return F(0)
    s = -1 if y < 0 else 1
    a = abs(y)
    e = math.floor(math.log2(a.numerator) - math.log2(a.denominator))
    while F(2) ** e > a:
        e -= 1
    while F(2) ** (e + 1) <= a:
        e += 1
    q = F(2) ** (e - p + 1)
    t = a / q
    fl = t.numerator // t.denominator
    r = t - fl
    if mode == "cut":
        m = fl
    elif r < F(1, 2):
        m = fl
    elif r > F(1, 2):
        m = fl + 1
    else:
        m = fl if fl % 2 == 0 else fl + 1
    return s * m * q

def bf16(y):
    return round_bits(y, 8, "near")

def is_bits(y, p):
    return round_bits(y, p, "near") == y

def run(v, x, n, mode):
    row = [v] + [x] * (n - 1)
    for t in row:
        assert is_bits(t, 8), t
    squares = [t * t for t in row]
    true_sum = sum(squares)
    s = F(0)
    for q in squares:            # one by one, in order; each addition one 32-bit rounding
        exact = s + q
        s = exact if is_bits(exact, 24) else round_bits(exact, 24, mode)
        assert abs(s - exact) <= abs(exact) / 2 ** 23   # Op32's bound holds at every step
    eps = F(1, 10 ** 6)
    rho2_true = true_sum / n + eps
    rho2_lib = s / n + eps
    return row, true_sum, s, rho2_true, rho2_lib

def report(name, v, x, mode, n=2560):
    row, S, s, r2t, r2l = run(v, x, n, mode)
    rel_sum = (S - s) / S
    # relative error of 1/rho: sqrt(r2t / r2l) - 1, bracketed exactly by rationals
    ratio = r2t / r2l
    lo, hi = F(1), F(2)
    for _ in range(60):
        mid = (lo + hi) / 2
        if mid * mid <= ratio:
            lo = mid
        else:
            hi = mid
    print(f"{name}: mode {mode}, first entry {float(v)}, x = {float(x)} (= {x}), x^2 = {float(x * x / F(2) ** -24):.6f} * 2^-24")
    print(f"  true sum of squares {float(S):.12f}, library's sum {float(s):.12f}, low by {float(rel_sum):.6e} (relative)")
    print(f"  1/rho from the library is high by {float(lo - 1):.6e} .. {float(hi - 1):.6e} (relative); 2^-16 = {2 ** -16:.6e}")
    return row, S, s, r2t, r2l

def sqrt_bracket(a, steps=80):
    lo, hi = F(0), max(F(1), a)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid * mid <= a:
            lo = mid
        else:
            hi = mid
    return lo, hi

def rn24(y):
    return round_bits(y, 24, "near")

def inv_sqrt24(t):
    """the 32-bit number nearest to 1/sqrt(t) (a library rsqrt that rounds to nearest; Lib asks only 2^-20)"""
    target = F(1) / t
    lo, hi = F(0), max(F(1), target)
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid * mid <= target:
            lo = mid
        else:
            hi = mid
        if rn24(lo) == rn24(hi) and hi - lo < lo / 2 ** 40:
            break
    assert rn24(lo) == rn24(hi)
    return rn24(lo)

def violation(v, x, mode, n=2560):
    """the whole norm as the code computes it (Qwen3 RMSNorm, weight 1): the sum of the squares in order (mode), the mean as
    the sum times fl(1/n), + fl(1e-6), rsqrt rounded to nearest, the product x * f rounded to nearest, then bf16; is there an
    entry whose bf16 result is the rounded value of no t within 2^-16 of the true x / rho?"""
    row, S, s, r2t, r2l = run(v, x, n, mode)
    c = rn24(F(1, n))
    m = rn24(s * c)
    e = rn24(F(1, 10 ** 6))
    t = rn24(m + e)
    f = inv_sqrt24(t)
    rt_lo, rt_hi = sqrt_bracket(F(1) / r2t)
    found = []
    for u in sorted(set(row)):
        out = bf16(rn24(u * f))
        tru_lo, tru_hi = u * rt_lo, u * rt_hi
        a = bf16(tru_lo * (1 - F(1, 2 ** 16)))
        b = bf16(tru_hi * (1 + F(1, 2 ** 16)))
        if not (min(a, b) <= out <= max(a, b)):
            found.append((u, out, a, b))
    return found

print("== the basic row (the numbers of the counterexample row) ==")
report("round to nearest", F(1), (2 - F(1, 2 ** 7)) * F(2) ** -13, "near")
report("cutting off", F(1), F(181, 128) * F(2) ** -12, "cut")

print("== a first entry that turns this into a wrong bf16 result (rms_tight false) ==")
for mode, x in (("near", (2 - F(1, 2 ** 7)) * F(2) ** -13), ("cut", F(181, 128) * F(2) ** -12)):
    hits = []
    for m in range(128, 256):
        v = F(m, 128)
        w = violation(v, x, mode)
        if w:
            hits.append((v, w))
    print(f"mode {mode}: {len(hits)} of 128 first entries v in [1, 2) give an entry with a wrong bf16 result")
    for v, w in hits[:3]:
        for (t, out, a, b) in w:
            print(f"  v = {v} ({float(v)}): entry {float(t)} -> library bf16 {float(out)}, allowed {float(min(a, b))} .. {float(max(a, b))}")
