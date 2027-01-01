#!/usr/bin/env python3
"""check_row.py : do the added layers stay silent on an INPUT row (embedding row)?  Yes or no, with the reasons.

  python3 check_row.py --params TABLE_PARAMS_DIR --embed EMBED.bin --alphabet alphabet.json --reserved reserved_columns.json ROW ...
  ROW:  verdict:ID   the input row of YES 151670, NO 151671 or GIVEN 151672 as the look-up design builds it (reserved_columns.json:
                     a copy of a public row with its reserved record columns set to exactly 0, pinned columns at their public values)
        public:ID    the public row of token ID (the control: every ordinary row must pass A to D)
        FILE.npy     2,560 entries, uint16 (the bfloat16 bits as stored) or float (rounded here to bfloat16, nearest even); give
                     --token ID to check it as the input row of that token
  --verdict-margin K   the veto margin that the block checks use at YES and GIVEN (default Kn / 2: one more bit of kv)

Conditions (the joint paper's three, then those of the true-marks file):
  A  entries: every entry finite, below 2^20 in size, not -0, not exactly 0, and at least the table certificate's threshold of its
     column (the smallest entry of the column over the ordinary rows; at most 1.95e-6).  At a verdict row the reserved record
     columns are exempt: they must be exactly +0 (condition F).
  B  veto margin: with the certified veto v (338 nonzero entries), N = 99 (sum of |v_c x_c| where v_c x_c < 0) - 101 (sum where
     v_c x_c > 0) must be positive and the margin k = isqrt(d N^2 eden 4^64 / (10000 (S eden + enum d 2^266))) (S = sum of the
     squared entries) at least the certificate's Kn, in exact whole numbers on the stored bfloat16 values (gen_cert.py's arithmetic).
     At YES and GIVEN the reserved columns hold 40 of the veto's columns, set to 0, so their margin is lower; there the bound is the
     verdict margin (default Kn / 2: with one more bit of kv every unit's veto clause 200 + 2 d B <= 2^kv Kv holds as before).
  C  the reading layer's gates stay shut at the row's own position: every gate row carries the veto part 2^kv v, and the block
     check's clause holds for every row whose margin meets B; so C follows from B.
  D  the design-A heads key the row exactly like an ordinary token: a key row lamK v + w e_1 gives the key (k, ..., k) with
     k = lamK v.h + w h[1] <= -lamK K + |w| sqrt(d) < 0 for margin K (lamK = 2^-4, |w| = 1/2), and QK-norm sends it to exactly -1
     in every dim; slack lamK K - |w| (sqrt(d) + 1) > 0, from B.  (The look-up's content keys at YES and GIVEN are the look-up
     design's own matter: they use the sparse veto v40, which is exactly 0 there; see reserved_columns.json.)
  E  the row is not read as a token of the line alphabet (alphabet.json): it equals the public row of a token s outside its reserved
     columns, and s is not in the alphabet, so every reading of the public table treats it as it treats s ("other").  The norm of a
     verdict row differs from that of s because of the zeroed columns: delta = rho_s / rho_x - 1 is printed; the line-reading
     certificate must cover that factor (it is final once the reading's gates exist).
  F  verdict rows only: exactly +0 in every reserved record column, and the pinned columns at the public values of the copied row.
Exit code 0 iff every row gets YES."""
import argparse, ast, json, math, os, re, sys
import numpy as np

KS = 64
D = 2560
VERDICTS = (151670, 151671, 151672)


def lean_nat(expr):
    t = ast.parse(expr.replace('^', '**'), mode='eval')

    def ev(n):
        if isinstance(n, ast.Expression): return ev(n.body)
        if isinstance(n, ast.Constant) and isinstance(n.value, int): return n.value
        if isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Mult, ast.Pow)):
            a, b = ev(n.left), ev(n.right)
            return a + b if isinstance(n.op, ast.Add) else (a * b if isinstance(n.op, ast.Mult) else a ** b)
        raise ValueError('unexpected literal')
    return ev(t)


def read_params(d):
    """the table certificate's P.lean: veto v, column thresholds tq (bf16 magnitudes), Kn, eps = enum / eden"""
    P = open(os.path.join(d, 'P.lean')).read()

    def nat(name):
        return re.search(r'^def %s : (?:Nat|List Nat) := (.*)$' % name, P, re.M).group(1).strip()
    V, dd, Kn, Ks, en, ed = (int(nat(x)) for x in ('V', 'dd', 'Kn', 'Ks', 'en', 'ed'))
    vq, tq = lean_nat(nat('vq')), lean_nat(nat('tq'))
    f = lambda Q, c: (Q >> (16 * c)) & 0xFFFF
    v = np.array([(f(vq, c) & 0x7FFF) * (-1 if f(vq, c) >> 15 else 1) for c in range(dd)], dtype=np.int64)
    thr = np.array([f(tq, c) for c in range(dd)], dtype=np.int64)
    assert Ks == KS and dd == D
    return dict(V=V, Kn=Kn, en=en, ed=ed, v=v, thr=thr)


def to_bf16_bits(x):
    x = np.ascontiguousarray(x, dtype=np.float32)
    u = x.view(np.uint32).astype(np.uint64)
    return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)


def f64(b):
    return (np.asarray(b).astype(np.uint32) << 16).view(np.float32).astype(np.float64)


def veto_margin(bits, p):
    """exact (N, k) as in gen_cert.py; k = None if N <= 0"""
    blk = bits.astype(np.int64)
    ex = (blk >> 7) & 255; fr = blk & 127; sg = blk >> 15
    sh = np.where(ex == 0, 0, ex - 1); mm = np.where(ex == 0, fr, 128 + fr)
    vm = np.abs(p['v']); vneg = (p['v'] < 0).astype(np.int64)
    same = (sg == vneg); w = vm * mm
    P_ = sum(int(w[c]) << int(sh[c]) for c in np.nonzero(same & (w != 0))[0])
    N_ = sum(int(w[c]) << int(sh[c]) for c in np.nonzero((~same) & (w != 0))[0])
    S = 0
    for e in np.unique(sh[mm != 0]):
        sel = (sh == e) & (mm != 0)
        S += int((mm[sel] * mm[sel]).sum()) << (2 * int(e))
    N = 99 * N_ - 101 * P_
    if N <= 0:
        return N, None
    den = 10000 * (S * p['ed'] + p['en'] * D * (1 << 266))
    return N, math.isqrt((D * N * N * p['ed'] * 4 ** KS) // den)


_TABLE = {}


def table(embf):
    if embf not in _TABLE:
        _TABLE[embf] = np.fromfile(embf, dtype='<u2').reshape(-1, D)
    return _TABLE[embf]


def public_row(embf, t):
    return table(embf)[t].copy()


def find_public_copy(bits, embf, skip_cols):
    """id of a public row equal to bits outside skip_cols (the mark's row 151669 and the verdict ids excluded), or None"""
    E = table(embf)
    keep = np.ones(D, bool); keep[list(skip_cols)] = False
    kc = np.nonzero(keep)[0]
    cand = np.nonzero(E[:, kc[0]] == bits[kc[0]])[0]
    for c in kc[1:]:
        if len(cand) <= 64:
            break
        cand = cand[E[cand, c] == bits[c]]
    for t in cand:
        if t != 151669 and t not in VERDICTS and np.array_equal(E[t, kc], bits[kc]):
            return int(t)
    return None


def drop_pages(path):
    """give the file's pages back to the machine (no effect on any result)"""
    try:
        fd = os.open(path, os.O_RDONLY); os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED); os.close(fd)
    except (OSError, AttributeError):
        pass


def spec_of(token, R):
    """(copy_of, zero_columns, pinned_columns) of a verdict token from reserved_columns.json, or None for other tokens"""
    y, n = R['yes_given_rows'], R['no_row']
    if token in y['tokens']:
        return int(y['copy_of']), sorted(int(c) for c in y['zero_columns']), sorted(int(c) for c in y.get('pinned_columns', []))
    if token == n['token']:
        return int(n['copy_of']), sorted(int(c) for c in n['zero_columns']), sorted(int(c) for c in n.get('pinned_columns', []))
    return None


def build_verdict_row(token, R, embf):
    src, zero, pinned = spec_of(token, R)
    b = public_row(embf, src)
    b[zero] = 0
    return b


def check(bits, token, p, alpha_ids, R, embf, verdict_margin):
    """list of (condition, PASS or FAIL, reason)"""
    out = []
    sp = spec_of(token, R) if token is not None else None
    zero = sp[1] if sp else []
    blk = bits.astype(np.int64)
    ex = (blk >> 7) & 255; m15 = blk & 0x7FFF
    exempt = np.zeros(D, bool); exempt[zero] = True
    r = []
    if (ex == 255).any(): r.append('%d entries not finite' % int((ex == 255).sum()))
    if (ex > 146).any(): r.append('%d entries of 2^20 or more in size' % int((ex > 146).sum()))
    neg0 = (m15 == 0) & (blk != 0)
    if neg0.any(): r.append('%d entries are -0 (columns %s)' % (int(neg0.sum()), np.nonzero(neg0)[0][:5].tolist()))
    z = (blk == 0) & ~exempt
    if z.any(): r.append('%d entries are exactly 0 outside the reserved columns (columns %s)' % (int(z.sum()), np.nonzero(z)[0][:5].tolist()))
    below = (m15 < p['thr']) & ~exempt & (m15 != 0)
    if below.any():
        c0 = int(np.nonzero(below)[0][0])
        r.append('%d entries below their column threshold (column %d: %.3g < %.3g)' % (int(below.sum()), c0, abs(f64(bits[c0])),
                                                                                   f64(np.uint16(p['thr'][c0]))))
    out.append(('A entries', 'FAIL' if r else 'PASS', '; '.join(r) if r else 'finite, below 2^20, not -0, not 0, at least the column '
                'thresholds' + (' (the %d reserved columns exempt)' % len(zero) if zero else '')))
    finite = not (ex == 255).any()
    N, k = veto_margin(bits, p) if finite else (0, None)
    Kn = p['Kn']
    need = Kn if not zero else verdict_margin
    label = 'certificate margin Kn' if not zero else 'verdict margin'
    if k is None:
        out.append(('B veto margin', 'FAIL', 'the veto sum is not negative enough (N %s 0)' % ('<=' if finite else 'not finite,')))
        okB = False
    else:
        okB = k >= need
        out.append(('B veto margin', 'PASS' if okB else 'FAIL', 'margin %.6g %s %s %.6g (%.4f x Kn)' %
                    (k / 2 ** KS, '>=' if okB else '<', label, need / 2 ** KS, k / Kn)))
    out.append(('C reading gates shut at its own position', 'PASS' if okB else 'FAIL',
                'follows from B (every gate row carries 2^kv v)' if okB else 'B fails: the veto part does not certainly shut the gates'))
    if okB:
        K = k / 2 ** KS
        slack = 2.0 ** -4 * K - 0.5 * (math.sqrt(D) + 1)
        out.append(('D design-A keys exactly -1', 'PASS' if slack > 0 else 'FAIL',
                    'key (k, ..., k) with k < 0; slack lamK K - |w| (sqrt(d) + 1) = %.1f' % slack))
    else:
        out.append(('D design-A keys exactly -1', 'FAIL', 'B fails: the key is not certainly negative in every dim'))
    s = find_public_copy(bits, embf, zero)
    if s is None:
        out.append(('E not read as an alphabet token', 'FAIL', 'the row is no copy of a public row%s, so nothing shows that the line '
                    'reading treats it as "other"' % (' outside its reserved columns' if zero else '')))
    elif s in alpha_ids:
        out.append(('E not read as an alphabet token', 'FAIL', 'a copy of the public row of %d, a token of the line alphabet (%s)' %
                    (s, alpha_ids[s])))
    else:
        src = f64(public_row(embf, s)); x = f64(bits)
        rs = math.sqrt(float((src * src).mean()) + 1e-6); rx = math.sqrt(float((x * x).mean()) + 1e-6)
        out.append(('E not read as an alphabet token', 'PASS', 'a copy of the public row of %d (not in the alphabet)%s; norm factor '
                    'delta = rho_s / rho_x - 1 = %.4g' % (s, ' outside the %d reserved columns' % len(zero) if zero else '', rs / rx - 1)))
    if sp is not None:
        src, zc, pinned = sp
        pub = public_row(embf, src)
        bad0 = [c for c in zc if int(bits[c]) != 0]
        badp = [c for c in pinned if int(bits[c]) != int(pub[c])]
        r = []
        if bad0: r.append('%d reserved columns are not exactly +0 (e.g. %s)' % (len(bad0), bad0[:5]))
        if badp: r.append('pinned columns %s differ from the public row of %d' % (badp, src))
        if s != src: r.append('the row is not the copy of the public row of %d that the look-up design names' % src)
        out.append(('F reserved record columns', 'FAIL' if r else 'PASS', '; '.join(r) if r else
                    '%d reserved columns exactly +0, pinned columns %s at the public values of %d' % (len(zc), pinned, src)))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('rows', nargs='+'); ap.add_argument('--params', required=True); ap.add_argument('--embed', required=True)
    ap.add_argument('--alphabet', required=True); ap.add_argument('--reserved', required=True)
    ap.add_argument('--token', type=int, default=None); ap.add_argument('--verdict-margin', type=float, default=None)
    a = ap.parse_args()
    p = read_params(a.params)
    A = json.load(open(a.alphabet))
    alpha_ids = {r['id']: '%s %r' % (r['cls'], r['text']) for r in A['rows'] if r['cls'] != 'new'}
    R = json.load(open(a.reserved))
    vm = int(a.verdict_margin * 2 ** KS) if a.verdict_margin else p['Kn'] // 2
    all_yes = True
    for spec in a.rows:
        token = a.token
        if spec.startswith('verdict:'):
            token = int(spec.split(':')[1]); bits = build_verdict_row(token, R, a.embed)
        elif spec.startswith('public:'):
            bits = public_row(a.embed, int(spec.split(':')[1]))
        else:
            X = np.load(spec).reshape(-1); assert X.shape == (D,)
            bits = X.astype(np.uint16) if X.dtype == np.uint16 else to_bf16_bits(X)
        res = check(bits, token, p, alpha_ids, R, a.embed, vm)
        fails = [x[0] for x in res if x[1] == 'FAIL']
        all_yes &= not fails
        print('%s%s: %s' % (spec, '' if token is None else ' (as token %d)' % token,
                            'YES: the added layers stay silent on this row' if not fails else 'NO: fails ' + '; '.join(fails)))
        for name, st, why in res:
            print('   %-40s %-5s %s' % (name, st, why))
    drop_pages(a.embed)
    sys.exit(0 if all_yes else 1)


if __name__ == '__main__':
    main()
