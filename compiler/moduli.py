"""moduli.py: the moduli of the residue checks, their bounds, and the per-bit representatives for BCD inputs.

    python3 -I moduli.py [OUT_JSON]

Numbers arrive as 36 BCD bits (digit j at 10^j, bits k = 0..3). For a modulus m, a field's value is congruent to
    S(m) = sum_{j,k} bit_{j,k} * c_m(j, k),   c_m(j, k) = 2^k 10^j (mod m), any representative.
The representatives are chosen per digit so that f_j(d) = sum_k bit_k(d) c_m(j, k) spans the shortest interval over the ten
digits d = 0..9 (f_j(0) = 0); the span of S(m) is the sum of these intervals. One table evaluates S(m) when its span is at
most 510 (two-sided ramps, each at most 255).

Bounds (every number and every record value lies in [0, 10^9 - 1], FORMAT.md sections 3 and 6):
  product      Z = A B - V          cut: t_A + t_B >= 9 (t = digits - 1) gives A B >= 10^9 > V, false; else |Z| < 10^10
  exact div.   Z = V B - A          cut on (V, B) likewise; B != 0 checked apart
  // and %     Z = Q B + R - A      cut on (Q, B): Q B >= 10^9 > A - R; else -10^9 < Z < 10^10 + 10^9
  sum          Z = sum s_f P_f - V  at most 13 parts (31 tokens >= 2k + 4): |Z| <= 13 (10^9 - 1)
With pairwise coprime moduli of product M > 13 (10^9 - 1), Z = 0 iff Z = 0 modulo every modulus (CRT and |Z| < M)."""
import itertools
import json
import math
import sys

MODULI = [29, 27, 25, 23, 19, 17, 13, 11]
NDIG = 9


def bits(d):
    return [(d >> k) & 1 for k in range(4)]


def best_reps(m, j):
    """representatives c_k of 2^k 10^j mod m (k = 0..3) minimising the span of f(d) over d = 0..9; ties: smaller sum |c|"""
    base = [(2 ** k * 10 ** j) % m for k in range(4)]
    cands = [[b + t * m for t in range(-2, 3)] for b in base]
    best = None
    for cs in itertools.product(*cands):
        f = [sum(b * c for b, c in zip(bits(d), cs)) for d in range(10)]
        key = (max(f) - min(f), sum(abs(c) for c in cs))
        if best is None or key < best[0]:
            best = (key, list(cs), min(f), max(f))
    return best[1], best[2], best[3]


def reps(m):
    out = []
    for j in range(NDIG):
        cs, lo, hi = best_reps(m, j)
        for d in range(10):
            assert sum(b * c for b, c in zip(bits(d), cs)) % m == (d * 10 ** j) % m
        out.append({'c': cs, 'lo': lo, 'hi': hi})
    return out


def main():
    M = 1
    for m in MODULI:
        M *= m
    for a, b in itertools.combinations(MODULI, 2):
        assert math.gcd(a, b) == 1, (a, b)
    E = 10 ** 9 - 1
    bounds = {
        'product_or_division_after_cut': 10 ** 10 - 1,
        'divrem_after_cut': 10 ** 10 + 10 ** 9 - 2,
        'sum_13_parts': 13 * E,
    }
    assert all(M > v for v in bounds.values())
    res = {'moduli': MODULI, 'M': M, 'bounds': bounds, 'reps': {}, 'span': {}}
    for m in MODULI:
        r = reps(m)
        lo, hi = sum(x['lo'] for x in r), sum(x['hi'] for x in r)
        res['reps'][m] = r
        res['span'][m] = [lo, hi]
        assert hi - lo <= 510, (m, lo, hi)
        print('m=%2d  S(m) in [%4d, %4d]  span %3d  reps %s' % (m, lo, hi, hi - lo, [x['c'] for x in r]))
    print('M = %d = %.4g; largest |Z| after the cuts: %d (sum); M / that = %.4f' % (M, M, bounds['sum_13_parts'],
                                                                                  M / bounds['sum_13_parts']))
    # the 31-token limit gives at most 13 sum parts: NAME, ' =', k parts, k-1 signs, ' =', VALUE (>= 2 tokens)
    kmax = max(k for k in range(1, 40) if 1 + 1 + k + (k - 1) + 1 + 2 <= 31)
    assert kmax == 13
    res['sum_parts_max'] = kmax
    if len(sys.argv) > 1:
        json.dump(res, open(sys.argv[1], 'w'), indent=1)


if __name__ == '__main__':
    main()
