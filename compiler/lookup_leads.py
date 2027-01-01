"""Exact leads of the look-up heads (one query head per name slot; all heads share one layout), for texts of up to 4,096
tokens, from the exact query and keys and the kernel-checked rotation table, under the contract's rotation clause.

The layout (DESIGN_LOOKUP.md, section "Look-up heads"). Rotary pair i holds dims i and i + 64; theta_i = 10^6^(-i/64).
* Content pairs C (22 of the slowest pairs), one code bit per pair. The query holds (s alpha, s alpha) on pair 42 + b, s = +1
  when bit b of the looked-up name is 1 and -1 when it is 0. A record's key holds (s' a, s' a), s' from the record's name.
* Indicator pairs I. The query holds (beta, beta). Every new token that is not a record (marks, the current mark among them,
  and every verdict that is not a record) has the key (kappa, kappa) there, and 0 on the content pairs; records have 0 there.
* Padding pairs P (query 0): the key of a new token holds (kappa_p, kappa_p) there; they only set kappa through the key norm.
* Every other entry of the query and of the designed keys is 0. An ordinary token's key is -1 in every entry up to delta
  (certified separately over the whole table by ordinary_keys.py).
Because every query pair and every key pair is a multiple of (1, 1), each pair's product Q_i conj(K_i) is real and the exact
score at distance n is sum_i pr_i cos(n theta_i): no sine terms.

What is computed, all exactly (Fractions; the cosines as intervals from the powers of the rotation table RotQwen3.WL, one zmul
per step as in the Lean checker, each power within eN of the true one, plus the joint paper's slack 2^-20):
  * the final query (QK-norm: the bf16 rounding of q / rms(q), checked to lie at least 2^-16 from every rounding midpoint;
    times qn, a power of two) for a named slot and for an empty slot (no name: content part 0);
  * the final keys of a new token and of a record (QK-norm of their exact raw keys, checked the same way);
  * for n = 0 .. 4095 the bounds of every kind of score:
      M   the record of the looked-up name (n >= 1),
      NM  a record of any other name (code distance >= h, n >= 1), bounded over all codes,
      NEW a new token that is not a record (n >= 0; n = 0 is the current mark),
      ORD an ordinary token (n >= 1), bounded over all balanced codes and all keys within delta of -1,
    and the rotation error of each kind under the joint paper's kit bound and under the rotation lemma (read_margins.py).
The levels (each needs 200 sqrt(128) = 2262.76 in dot units, i.e. 200 in score units):
  present (attn_pick on the record): P1 M over NEW (all n), P2 M over ORD, P3 M over NM;
  absent (attn_zero: every position within 200 of the top has value 0): A1 the current mark over ORD, A2 over NM;
  empty slot: A0 the current mark over ORD and over every record.
Sizes: sum |q k| of the rotated vectors (with the rotation clause) at every kind of position, against 4096 sqrt(128).

  python3 -I lookup_leads.py ROT_QWEN3_LEAN OUT_JSON [key=value ...]
keys: qn (power of two), rI (raw indicator entry; the raw content entries are +-1), content (first pair of C), ind (first
pair of I), nI (pairs in I), pad (number of padding pairs, taken from pair 0 up), delta, h; and for the verdict rows that are
copies of public rows (DESIGN_LOOKUP.md section 3b): bias (a pair with query 0 whose key holds a small bias), bnew (the raw bias
of a MARK's key), krec and brec (raw content entry and raw bias of a record's key), gyes and byes (bound on the raw content
entries and the raw bias of a YES/GIVEN key that is not a record: only copies stand in its content columns). With these, a
YES/GIVEN that is not a record is its own kind (VER): value not 0, key almost all bias, score near 0 (levels P4 and A3).
"""
import json
import math
import sys
from fractions import Fraction as Fr

TWO = Fr(2)
EPS = Fr(1, 10 ** 6)
HD, MH = 128, 64
ONE = 2 ** 60
TMAX = 4096
LEAD = Fr(226276, 100)                                    # 200 sqrt(128) rounded up, as in the joint paper
EN = 4096 * (2 * (Fr(1, 10 ** 10) + Fr(2, 2 ** 60)))      # error of each power of the rotation table (gen_heads_4b.py)
SLACK = Fr(1, 2 ** 20)
SQ2 = Fr(99, 70)                                          # > sqrt(2)
SQ128 = math.sqrt(128.0)


# ------------------------------------------------------------------------------------------- exact bf16 (as simulator/sim.py)
def floor_log2(q):
    q = abs(Fr(q))
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if q >= TWO ** (e + 1):
        e += 1
    if q < TWO ** e:
        e -= 1
    return e


def pred(r):
    e = floor_log2(r)
    return r - TWO ** (e - 8) if r == TWO ** e else r - TWO ** (e - 7)


def succ(r):
    return r + TWO ** (floor_log2(r) - 7)


def round_exact(t):
    t = Fr(t)
    if t == 0:
        return Fr(0)
    e = floor_log2(t)
    assert -126 <= e <= 127
    a = abs(t)
    ulp = TWO ** (e - 7)
    lo = (a // ulp) * ulp
    hi = lo + ulp
    mid = (lo + hi) / 2
    assert a != mid, 'tie'
    r = lo if a < mid else hi
    return r if t > 0 else -r


def is_bf16(x):
    return x == 0 or round_exact(x) == x


def norm_exact(vec):
    """RMSNorm (weights 1, eps 10^-6) of a vector of exact values, as rms_tight fixes it: every nonzero entry's x / rho must lie
    at least 2^-16 (relative) from every rounding midpoint; zero entries give 0 (rms_ok)"""
    n = len(vec)
    rho2 = sum(v * v for v in vec) / n + EPS
    out = []
    for v in vec:
        if v == 0:
            out.append(Fr(0))
            continue
        t2 = v * v / rho2
        assert t2 >= TWO ** -252
        r = abs(round_exact(Fr(math.sqrt(float(t2)))))
        lo_mid, hi_mid = (pred(r) + r) / 2, (r + succ(r)) / 2
        # the float guess may be one step off: move to the bf16 number whose rounding interval holds sqrt(t2)
        while not (lo_mid * lo_mid < t2):
            r = pred(r)
            lo_mid, hi_mid = (pred(r) + r) / 2, (r + succ(r)) / 2
        while not (t2 < hi_mid * hi_mid):
            r = succ(r)
            lo_mid, hi_mid = (pred(r) + r) / 2, (r + succ(r)) / 2
        if not (lo_mid * lo_mid < t2 * (1 - TWO ** -16) ** 2 and t2 * (1 + TWO ** -16) ** 2 < hi_mid * hi_mid):
            raise ValueError('an entry lies within 2^-16 of a rounding midpoint')
        out.append(r if v > 0 else -r)
    return out


# ------------------------------------------------------------------------------------------- rotation table
def wl_from_lean(path):
    s = open(path).read()
    i = s.index('def WL : List (ℤ × ℤ) := [')
    j = s.index(']', i)
    body = s[s.index('[', i) + 1:j]
    pairs = []
    for part in body.split('),'):
        part = part.strip().strip('(').strip(')')
        if not part:
            continue
        a, b = part.split(',')
        pairs.append((int(a), int(b)))
    assert len(pairs) == 64
    return pairs


def zmul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) // ONE, (a[0] * b[1] + a[1] * b[0]) // ONE)


def cos_table(WL, pairs):
    """C[i][n] = real part of WL_i^n (unit 2^-60), the powers formed one zmul per step as the Lean checker forms them"""
    cur = {i: (ONE, 0) for i in pairs}
    C = {i: [] for i in pairs}
    for n in range(TMAX):
        for i in pairs:
            C[i].append(cur[i][0])
        cur = {i: zmul(cur[i], WL[i]) for i in pairs}
    return C


# ------------------------------------------------------------------------------------------- error terms
def err_terms(qabs, kabs):
    """qabs[i], kabs[i]: the common size of both entries of pair i (query / key; every pair is a multiple of (1, 1)).
    Returns (kit, lemma, size) in dot units, upper bounds: A = |Q_i| = sqrt2 q, ea = 3/256 * 2q + 2^-130, likewise B, eb."""
    kit = lem = size = Fr(0)
    tiny = TWO ** -130
    for i in range(MH):
        q, k = qabs.get(i, Fr(0)), kabs.get(i, Fr(0))
        A, B = SQ2 * q, SQ2 * k
        ea, eb = Fr(3, 256) * 2 * q + tiny, Fr(3, 256) * 2 * k + tiny
        kit += 2 * (A * eb + ea * B + ea * eb)
        lem += SQ2 * (A * eb + ea * B) + 2 * ea * eb
        size += (A + SQ2 * ea) * (B + SQ2 * eb)
    return kit, lem, size


# ------------------------------------------------------------------------------------------- main
def main():
    rot, out = sys.argv[1], sys.argv[2]
    P = dict(qn='256', rI='1', content='42', ind='37', nI='5', pad='0', delta='1/128', h='8', nbits='22', bias='-1', bnew='0',
             krec='1', brec='0', gyes='0', byes='0')
    for a in sys.argv[3:]:
        k, v = a.split('=')
        assert k in P, k
        P[k] = v
    qn, rI, delta = Fr(P['qn']), Fr(P['rI']), Fr(P['delta'])
    c0, i0, nI, npad, h, nb = (int(P[k]) for k in ('content', 'ind', 'nI', 'pad', 'h', 'nbits'))
    assert qn.denominator == 1 and qn.numerator & (qn.numerator - 1) == 0, 'qn must be a power of two'
    assert is_bf16(rI)
    C_pairs = list(range(c0, c0 + nb))
    I_pairs = list(range(i0, i0 + nI))
    P_pairs = list(range(0, npad))
    bp = int(P['bias'])
    bnew, krec, brec = Fr(P['bnew']), Fr(P['krec']), Fr(P['brec'])
    gyes, byes = Fr(P['gyes']), Fr(P['byes'])
    assert bp < 0 or bp not in set(C_pairs) | set(I_pairs) | set(P_pairs)
    assert C_pairs[-1] <= 63 and not (set(C_pairs) & set(I_pairs)) and not (set(P_pairs) & (set(C_pairs) | set(I_pairs)))

    def vec(entries):
        v = [Fr(0)] * HD
        for i, x in entries.items():
            v[i] = v[i + MH] = x
        return v

    # final query of a named slot (content raw +-1, the sign does not change the norm) and of an empty slot
    qh = norm_exact(vec({**{i: Fr(1) for i in C_pairs}, **{i: rI for i in I_pairs}}))
    alpha, beta = qn * qh[C_pairs[0]], qn * qh[I_pairs[0]]
    assert all(qn * qh[i] == alpha for i in C_pairs) and all(qn * qh[i] == beta for i in I_pairs)
    qh0 = norm_exact(vec({i: rI for i in I_pairs}))
    beta0 = qn * qh0[I_pairs[0]]
    # final keys: a new token (raw 8 on the indicator and padding pairs), a record (raw +-1 on the content pairs)
    kn = norm_exact(vec({**{i: Fr(8) for i in I_pairs + P_pairs}, **({bp: bnew} if bp >= 0 and bnew else {})}))
    kappa = kn[I_pairs[0]]
    kr = norm_exact(vec({**{i: krec for i in C_pairs}, **({bp: brec} if bp >= 0 and brec else {})}))
    a = kr[C_pairs[0]]
    # a YES/GIVEN that is not a record: bias byes on the bias pair, content entries at most gyes; its normalised content
    # entries are at most eps_v (the bias pair dominates the norm; one bf16 step of slack for the rounding)
    eps_v = Fr(0)
    if bp >= 0 and byes:
        eps_v = gyes / byes * 8 * Fr(129, 128) if gyes else Fr(0)     # bias entries normalise to about sqrt(128/2) = 8
    for x in (alpha, beta, beta0, kappa, a):
        assert is_bf16(x) and x > 0

    WL = wl_from_lean(rot)
    Ct = cos_table(WL, C_pairs + I_pairs)
    E = EN                                               # each cosine within E of C / 2^60

    def clo(i, n):
        return Fr(Ct[i][n], ONE) - E

    def chi(i, n):
        return Fr(Ct[i][n], ONE) + E

    pm, pn, pnew = 2 * alpha * a, 2 * alpha, 2 * beta * kappa
    pnew0, pind, pind0 = 2 * beta0 * kappa, 2 * beta, 2 * beta0
    dev = 2 * delta * (nb * alpha + nI * beta)           # |Q_i| sqrt2 delta summed over the query's pairs
    dev0 = 2 * delta * (nI * beta0)
    half = nb // 2
    M_lo, NM_hi, NEW_hi, ORD_hi, ORD0_hi, VER_hi = [], [], [], [], [], []
    for n in range(TMAX):
        lo = [clo(i, n) for i in C_pairs]
        hi = [chi(i, n) for i in C_pairs]
        assert min(lo) > 0, 'a content cosine may be <= 0 at n = %d' % n
        ilo = sum(clo(i, n) for i in I_pairs)
        ihi = sum(chi(i, n) for i in I_pairs)
        M_lo.append(pm * sum(lo) - SLACK)
        NM_hi.append(pm * (sum(hi) - 2 * sum(sorted(lo)[:h])) + SLACK)
        NEW_hi.append(pnew * ihi + SLACK)
        part = sum(sorted((x + y for x, y in zip(hi, lo)), reverse=True)[:half]) - sum(lo)
        ORD_hi.append(pn * part - pind * ilo + dev + SLACK)
        ORD0_hi.append(-pind0 * ilo + dev0 + SLACK)
        VER_hi.append(2 * alpha * eps_v * nb + SLACK)
    NEW_lo0 = pnew * sum(clo(i, 0) for i in I_pairs) - SLACK
    NEW0_lo0 = pnew0 * sum(clo(i, 0) for i in I_pairs) - SLACK

    qa = {**{i: alpha for i in C_pairs}, **{i: beta for i in I_pairs}}
    qa0 = {i: beta0 for i in I_pairs}
    ko = {i: 1 + delta for i in range(MH)}
    knw = {**{i: kappa for i in I_pairs}, **{i: kn[i] for i in P_pairs}, **({bp: kn[bp]} if bp >= 0 else {})}
    krc = {**{i: a for i in C_pairs}, **({bp: kr[bp]} if bp >= 0 else {})}
    kve = {**{i: eps_v for i in C_pairs}, **({bp: Fr(8) * Fr(129, 128)} if bp >= 0 else {})}
    E_ord, E_new, E_rec = err_terms(qa, ko), err_terms(qa, knw), err_terms(qa, krc)
    E_ver = err_terms(qa, kve)
    E_ord0, E_new0, E_rec0 = err_terms(qa0, ko), err_terms(qa0, knw), err_terms(qa0, krc)

    mM = min(M_lo[1:])
    nM = 1 + M_lo[1:].index(mM)
    xNEW = max(NEW_hi)
    xORD = max(ORD_hi[1:])
    xNM = max(NM_hi[1:])
    xORD0 = max(ORD0_hi[1:])
    xVER = max(VER_hi[1:])
    res = {}
    for form, j in (('kit', 0), ('lemma', 1)):
        L = {
            'P1_match_over_new_tokens': mM - E_rec[j] - (xNEW + E_new[j]),
            'P2_match_over_ordinary': mM - E_rec[j] - (xORD + E_ord[j]),
            'P3_match_over_other_records': mM - E_rec[j] - (xNM + E_rec[j]),
            'A1_current_mark_over_ordinary': NEW_lo0 - E_new[j] - (xORD + E_ord[j]),
            'A2_current_mark_over_other_records': NEW_lo0 - E_new[j] - (xNM + E_rec[j]),
            'A0_empty_slot_mark_over_ordinary': NEW0_lo0 - E_new0[j] - (xORD0 + E_ord0[j]),
            'A0_empty_slot_mark_over_records': NEW0_lo0 - E_new0[j] - (SLACK + E_rec0[j]),
        }
        if bp >= 0 and byes:
            L['P4_match_over_verdicts_not_records'] = mM - E_rec[j] - (xVER + E_ver[j])
            L['A3_current_mark_over_verdicts_not_records'] = NEW_lo0 - E_new[j] - (xVER + E_ver[j])
        res[form] = {k: {'dot': [v.numerator, v.denominator], 'score_units': float(v) / SQ128, 'ok': bool(v >= LEAD)}
                     for k, v in L.items()}
    sizes = {'ordinary': E_ord[2], 'new_token': E_new[2], 'record': E_rec[2], 'ordinary_empty_slot': E_ord0[2],
             'new_token_empty_slot': E_new0[2], 'record_empty_slot': E_rec0[2], 'verdict_not_record': E_ver[2]}
    size_ok = all(s <= 46340 for s in sizes.values())
    summary = {
        'params': P, 'alpha': float(alpha), 'beta': float(beta), 'beta_empty': float(beta0), 'kappa': float(kappa),
        'kappa_pad': float(kn[P_pairs[0]]) if P_pairs else None, 'a': float(a),
        'levels_raw_dot': {'match_min': float(mM), 'match_min_at_n': nM, 'new_max': float(xNEW), 'new_at_0_min': float(NEW_lo0),
                           'ordinary_max': float(xORD), 'other_records_max': float(xNM), 'ordinary_max_empty_slot': float(xORD0),
                           'new_at_0_min_empty_slot': float(NEW0_lo0)},
        'errors_dot': {k: {'kit': float(v[0]), 'lemma': float(v[1])} for k, v in
                       (('ordinary', E_ord), ('new_token', E_new), ('record', E_rec), ('ordinary_empty', E_ord0),
                        ('new_token_empty', E_new0), ('record_empty', E_rec0))},
        'sizes': {k: float(v) for k, v in sizes.items()}, 'sizes_ok': size_ok,
        'leads': res, 'all_ok_kit': all(x['ok'] for x in res['kit'].values()) and size_ok,
        'smallest_lead_score_units_kit': min(x['score_units'] for x in res['kit'].values()),
        'smallest_lead_score_units_lemma': min(x['score_units'] for x in res['lemma'].values()),
        'bits': {'query_named': [str(x) for x in qh], 'query_empty': [str(x) for x in qh0], 'key_new': [str(x) for x in kn],
                 'key_record': [str(x) for x in kr], 'qn': str(qn)},
    }
    json.dump(summary, open(out, 'w'), indent=1)
    print('alpha %.3f beta %.3f (empty slot %.3f) kappa %.4f a %.4f' % (alpha, beta, beta0, kappa, a))
    print('raw levels (dot): match >= %.1f (n = %d), new tokens <= %.1f (current mark >= %.1f), ordinary <= %.1f, '
          'other records <= %.1f' % (mM, nM, xNEW, NEW_lo0, xORD, xNM))
    print('errors (kit, dot): ordinary %.1f, new %.1f, record %.1f; sizes: %s (<= 46340: %s)' % (
        E_ord[0], E_new[0], E_rec[0], ', '.join('%s %.0f' % (k, v) for k, v in sizes.items()), size_ok))
    for form in ('kit', 'lemma'):
        print('%s: ' % form + '; '.join('%s %.1f%s' % (k.split('_')[0], v['score_units'], '' if v['ok'] else ' FAIL')
                                         for k, v in res[form].items()))
    print('smallest lead (score units, 200 needed): kit %.1f, lemma %.1f; all ok (kit, sizes): %s' % (
        summary['smallest_lead_score_units_kit'], summary['smallest_lead_score_units_lemma'], summary['all_ok_kit']))


if __name__ == '__main__':
    main()
