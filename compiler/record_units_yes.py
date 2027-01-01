"""The record units of layer LC at the fixed verdict row (YES = GIVEN = the public row of ` ※` with the reserved columns at 0),
designed and checked exactly: every case where the token before is a MARK (exact copies), and bounds for every other case.

Inputs of a unit at a position r (normalised at r):
  m   the copy of column 17 of the token before (16 at a MARK; 0 at YES/GIVEN, a reserved column; at most 5.42 in size at an
      ordinary token or NO, column maxima)
  f   the copy of DF, b the copy of a name bit, d the copy of a digit bit (the parse writes them at 2^-6 at a MARK, so 1/4 after
      the MARK's norm; at YES/GIVEN and ordinary tokens they hold that row's own entries)
  c10 the row's own column 10 (pinned): the constants come from it (197/64 at YES/GIVEN; 16 at a MARK)
Units (each a gate W_m m + W_c (code terms) + w c10, with the sparse veto v40, which is 0 at YES/GIVEN and at a MARK):
  F    (found flag)   m and f (f read twice, so every kind has the same constant: one bf16 weight on column 10)
  P_b  (bit 1)        m and f and b         writes +code to the name column b (on top of the copy)
  N_b  (bit 0)        m and f and not b     (read as 2 f - b), writes -code
  D_k  (digit bit)    m and f and d_k
The checks: with the token before a MARK, each unit's gate is at least 128 exactly when its conditions hold and at most -128
otherwise (lin_exact24 for the sum; silu_pos / silu_neg); with the token before ordinary, NO or YES/GIVEN, and at a MARK
itself, the gate is at most -128 by bounds (LinVal8 for the inexact sum). The unit outputs and the written codes are exact
(mul_ok and a one-product down sum), P and N mirror exactly, and the resulting record key and values are listed.

  python3 -I record_units_yes.py MODEL_DIR RESERVED_JSON COLUMN_MAXIMA_JSON OUT_JSON
"""
import json
import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lookup_leads as LLD                 # noqa: E402
from verdict_rows import YesRow             # noqa: E402

TWO = Fr(2)
OC = -47                                    # copy scale of the distance-1 head's o rows (the block clause allows -47..-45 on the 60 copy columns)
PAY = TWO ** -6                             # the parse writes the record payload (DF, name bits, digit bits) at 2^-6
D = 2560


def v2(q):
    n, d = abs(q.numerator), q.denominator
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v - (d.bit_length() - 1)


def lin_exact(prods):
    nz = [p for p in prods if p != 0]
    if not nz:
        return Fr(0)
    e = min(v2(p) for p in nz)
    assert e >= -126 and sum(abs(p) for p in nz) <= TWO ** 24 * TWO ** e, 'outside lin_exact24'
    return LLD.round_exact(sum(nz))


def bf16_parts(x, step):
    """x (a multiple of step) as a sum of at most three bf16 numbers, each a multiple of step"""
    parts = []
    r = x
    for _ in range(3):
        if r == 0:
            break
        a = abs(r)
        e = LLD.floor_log2(a)
        unit = max(TWO ** (e - 7), step)
        p = (a // unit) * unit
        parts.append(p if r > 0 else -p)
        r -= parts[-1]
    assert r == 0, 'constant not representable in three parts'
    for p in parts:
        assert LLD.is_bf16(p)
    return parts


def design(model_dir, res_json, cm_json):
    """design and check the units; returns the result dict (raises on any failed check)"""
    y = YesRow(model_dir, res_json)
    g = y.groups
    cm = json.load(open(cm_json))['max_abs_normalised']
    found, df_c = g['copy_found'][0], g['copy_df'][0]
    names, digits = g['copy_name'], g['copy_value']
    copy_cols = [found, df_c] + names + digits
    G2 = 60 * (TWO ** OC * 16) ** 2
    # exact copies at YES when the token before is a MARK: column 17 (16), payload codes (1/4 after the MARK's norm)
    wr = {found: TWO ** OC * 16, df_c: TWO ** OC * PAY * 16}
    nv = y.norm_values(wr, [10, found, df_c], extra_max=G2)
    c10, m_on, c_on = nv[10], nv[found], nv[df_c]
    # bounds on copies when the token before is ordinary or NO (column maxima), or YES/GIVEN (its own row entries)
    rho_lo, rho_hi = y.rho_bounds({}, G2)
    Mo = max(cm[c] for c in range(D)) * (1 + 2.0 ** -7)
    yes_max = max(abs(float(x)) for x in y.row) / rho_lo * (1 + 2.0 ** -7)
    m_ord = float(TWO ** OC) * cm[17] * (1 + 2.0 ** -7) / rho_lo
    c_ord = float(TWO ** OC) * max(Mo, yes_max) / rho_lo
    # weights: m on-value 816 * 2^9 when m_on = 816 * 2^OC; code on-value about 2^10
    W_m = TWO ** (9 - OC)
    W_c = TWO ** (6 - OC)
    Mon, Con = W_m * m_on, W_c * c_on
    assert LLD.is_bf16(W_m) and LLD.is_bf16(W_c)
    step = TWO ** 6                                       # constant weights are multiples of 2^6: products multiples of 197
    target = Fr(192)                                       # aim the "on" gate below 256, where every integer is a bf16
                                                           # number (no tie); the constants move it in steps of 197
    design_ = {}
    # F reads DF twice (coefficient 2), so all four kinds share one constant: a single bf16 weight on column 10
    for kind, n_on, coeffs in (('F', 2, [2]), ('P', 2, [1, 1]), ('N', 2, [2, -1]), ('D', 2, [1, 1])):
        want = target - Mon - n_on * Con
        wsum = (want / c10 / step).__round__() * step
        parts = bf16_parts(wsum, step)
        assert len(parts) == 1, (kind, wsum, parts)
        consts = [p * c10 for p in parts]
        on_val = lin_exact([Mon] + [Con] * n_on + consts)
        assert 128 <= on_val <= Con - 128, (kind, float(on_val))
        design_[kind] = {'w_const': parts, 'on_gate': on_val, 'coeffs': coeffs}
    # by cases, token before a MARK: f in {0, 1} (DF), b in {0, 1} (a relation line has DF = 0 but its name and value bits stand)
    cases = 0
    for kind, dsg in design_.items():
        consts = [p * c10 for p in dsg['w_const']]
        for f in (0, 1):
            for b in (0, 1):
                if kind == 'F' and b:
                    continue
                if kind == 'F':
                    prods = [Mon, 2 * Con * f] + consts
                    want = f == 1
                elif kind == 'N':
                    prods = [Mon, 2 * Con * f, -Con * b] + consts
                    want = f == 1 and b == 0
                else:
                    prods = [Mon, Con * f, Con * b] + consts
                    want = f == 1 and b == 1
                gv = lin_exact(prods)
                assert (gv >= 128) if want else (gv <= -128), (kind, f, b, float(gv))
                if want:
                    assert gv == dsg['on_gate']
                cases += 1
    # bounds: token before ordinary / NO / YES/GIVEN at a YES position, and a MARK position itself
    worst = {}
    for kind, dsg in design_.items():
        csum = float(sum(dsg['w_const'])) * float(c10)
        ncoef = sum(abs(c) for c in dsg['coeffs'])
        hi = float(W_m) * m_ord + float(W_c) * c_ord * ncoef + csum
        size = float(W_m) * m_ord + float(W_c) * c_ord * ncoef + abs(csum)
        hi_yes = hi + size / 256 + 1e-30
        # at a MARK: c10 = 16; copies of the token before the MARK normalised by the MARK's 1/rho = 16
        m_mk = float(TWO ** OC) * cm[17] * (1 + 2.0 ** -7) * 16
        c_mk = float(TWO ** OC) * Mo * 16
        csum_mk = float(sum(dsg['w_const'])) * 16
        hi_mk = float(W_m) * m_mk + float(W_c) * c_mk * ncoef + csum_mk
        size_mk = float(W_m) * m_mk + float(W_c) * c_mk * ncoef + abs(csum_mk)
        hi_mk += size_mk / 256
        assert hi_yes <= -128 and hi_mk <= -128, (kind, hi_yes, hi_mk)
        worst[kind] = {'after_ordinary_or_verdict': hi_yes, 'at_a_mark': hi_mk}
    # outputs: SiLU(on) = on; up = w_u * c10 (one product, rounded); a = on * up (rounded); down * a (one product, rounded)
    w_u = TWO ** -10
    up = LLD.round_exact(w_u * c10)
    codes = {}
    # down weights keep every record write near 2^-10, small next to the row's own entries (rms about 0.02), so the host
    # layers see a YES/GIVEN position almost as they see ` ※`
    for kind, dn in (('F', TWO ** -9), ('P', TWO ** -9), ('N', -TWO ** -9), ('D', TWO ** -9)):
        on = design_[kind]['on_gate']
        a = LLD.round_exact(on * up)
        codes[kind] = LLD.round_exact(dn * a)
    assert codes['P'] == -codes['N'], 'P and N do not mirror'
    # the record at LL: name columns +-codes['P'], found codes['F'], digit bits codes['D'] (any number of them)
    wr = {c: codes['P'] for c in names}
    wr[found] = codes['F']
    extra = 36 * codes['D'] ** 2 + G2
    nv = y.norm_values(wr, [10, names[0], found], extra_max=extra)
    dg = y.norm_values({**wr, digits[0]: codes['D']}, [digits[0]], extra_max=extra)
    U = Fr(16)
    krec = LLD.round_exact(U * nv[names[0]])
    res = {'c10_at_yes': str(c10), 'm_on': str(m_on), 'code_on': str(c_on), 'W_m': str(W_m), 'W_c': str(W_c),
           'm_term_on': str(Mon), 'code_term_on': str(Con),
           'units': {k: {'w_const': [str(p) for p in v['w_const']], 'on_gate': str(v['on_gate'])} for k, v in design_.items()},
           'cases_checked': cases, 'bounds': worst, 'up': str(up),
           'codes': {k: str(v) for k, v in codes.items()},
           'record_ll': {'xhat_name': str(nv[names[0]]), 'xhat_found': str(nv[found]), 'xhat_digit': str(dg[digits[0]]),
                         'xhat_c10': str(nv[10]), 'key_content_raw': str(krec)},
           'garbage': {'m_after_ordinary_over_m_on': m_ord / float(m_on), 'code_after_other_over_code_on': c_ord / float(c_on)}}
    res['_exact'] = {'design': design_, 'codes': codes, 'nv': nv, 'dg': dg, 'krec': krec}
    return res


def main():
    model_dir, res_json, cm_json, out = sys.argv[1:5]
    res = design(model_dir, res_json, cm_json)
    ex = res.pop('_exact')
    design_, codes, nv, dg, krec = ex['design'], ex['codes'], ex['nv'], ex['dg'], ex['krec']
    y = YesRow(model_dir, res_json)
    g = y.groups
    names, found, digits = g['copy_name'], g['copy_found'][0], g['copy_value']
    c10 = Fr(res['c10_at_yes'])
    m_on, c_on = Fr(res['m_on']), Fr(res['code_on'])
    Mon, Con = Fr(res['m_term_on']), Fr(res['code_term_on'])
    worst = res['bounds']
    cases = res['cases_checked']
    json.dump(res, open(out, 'w'), indent=1)
    print('at YES: c10 = %s, m on = %s 2^%d, code on = %s 2^%d; m term %s, code term %s' % (
        c10, m_on / TWO ** OC, OC, c_on / TWO ** OC, OC, Mon, Con))
    print('garbage ratios: m %.3f of its on value; a code copy up to %.1f times its on value' % (
        res['garbage']['m_after_ordinary_over_m_on'], res['garbage']['code_after_other_over_code_on']))
    for k, v in design_.items():
        print('unit %s: constant parts %s (times c10), on gate %s; bounds after ordinary/verdict %.0f, at a MARK %.0f' % (
            k, [str(p) for p in v['w_const']], v['on_gate'], worst[k]['after_ordinary_or_verdict'], worst[k]['at_a_mark']))
    print('%d exact cases checked; codes: name +-%s, found %s, digit %s' % (cases, codes['P'], codes['F'], codes['D']))
    print('record at LL: xhat name %s, found %s, digit %s, c10 %s; key content raw U*xhat = %s' % (
        nv[names[0]], nv[found], dg[digits[0]], nv[10], krec))


if __name__ == '__main__':
    main()
