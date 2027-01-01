#!/usr/bin/env python3
"""margins_cert.py EMBED.bin FNORM.bin VERDICT_ROWS.json MARK_VECTORS.json OUT.json [--mark-row BITS.npy] [--ymax-log2 35]
The certified gap at a mark, for each verdict v, against EVERY other output row of the new head.

Head of the new file: the public rows (the untied copy of the input table), rows 151670..151672 = the verdict rows, row 151669 = the
mark's output row (default: 1.02 times the public row of token 83399, rounded to bf16; or the bits given with --mark-row).

The bound (final_logits2 of NetSem2/Answer2.lean, its inner bound `key`, plus Held):
  |logit_t - sigma L_t| <= sigma D_t / 50 + (103/100) sigma kappa W_t + 2^-60   for every row t,
  L_t = sum_c head_t[c] g_c u_c,  D_t = sum_c |head_t[c] g_c u_c|,  W_t = sum_c |head_t[c] g_c|,  sigma = 2^eZ / rho,
  rho = sqrt(sum_c x_c^2 / d + eps), 0 < eps <= 1, and Held: x_c = u_c 2^eZ on the support of u, |x_c| <= kappa 2^eZ off it, so
  sigma >= 1 / Q with Q^2 = (sum_c u_c^2 + (d - nnz) kappa^2) / d + 2^-98   (2^eZ = 2^49, eps / 2^98 <= 2^-98).
  Hence  logit_v - logit_t >= G_t := (L_v - L_t - (D_v + D_t)/50 - (103/100) kappa (W_v + W_t)) / Q - 2^-59.
kappa: survive_range4 with eZlo = eZhi = 49: kappa = 4/3 (Ymax + 72 (Bmax + 1)) / 2^49, Bmax = 9950623 (the chain's layer bound).

Two passes.  (1) All 151,936 rows in float64; every product of two bf16 values and u is exact in float64, a sum of 2,560 terms is
off by at most gamma * sum |terms|, gamma = 2560 u / (1 - 2560 u), u = 2^-53; that error is subtracted (rigorous lower bound).
(2) For the 40 closest rows of each verdict, the three verdict rows and the mark row: L, D, W again in exact whole numbers (units
2^-266, as the joint paper's check_mark_row.py), and G_t as an exact rational lower bound with a rational Q+ >= Q.
Also: the joint paper's AnsSpec2 margin mu_v = min_t (L_v - L_t) - (D_v + D_t)/32 and its off condition kappa W_t <= mu_v / 8."""
import argparse, json, math, sys
from fractions import Fraction as Fr
import numpy as np

ap = argparse.ArgumentParser()
ap.add_argument('embed'); ap.add_argument('fnorm'); ap.add_argument('rows'); ap.add_argument('marks'); ap.add_argument('out')
ap.add_argument('--mark-row', default=None); ap.add_argument('--ymax-log2', type=int, default=35)
ap.add_argument('--need', type=float, default=260.0, help='hard bound: the Lean statement needs 128 T0 + 4 = 260 at T0 = 2')
args = ap.parse_args()
V, d, EZ, BMAX, NAMES = 151936, 2560, 49, 9950623, ('YES', 'NO', 'GIVEN')
IDS = {'YES': 151670, 'NO': 151671, 'GIVEN': 151672}
f64 = lambda b: (np.asarray(b).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
GAMMA = 2560 * 2.0 ** -53 / (1 - 2560 * 2.0 ** -53)
R = json.load(open(args.rows))['rows']; MV = json.load(open(args.marks))['vectors']
HB = {n: np.array(R[n]['bf16_bits'], dtype=np.uint16) for n in NAMES}
U = {n: np.array(MV[n]['u'], dtype=np.int64) for n in NAMES}
gb = np.fromfile(args.fnorm, dtype='<u2'); g = f64(gb)
for n in NAMES:
    assert MV[n]['k'] == EZ
    assert np.array_equal(U[n], (63 * np.sign(f64(HB[n]) * g)).astype(np.int64)), n      # u = 63 sign(h g)


def bf16_bits(x):
    f = np.asarray(x, dtype=np.float64).astype(np.float32)
    u = f.view(np.uint32).astype(np.uint64)
    return ((u + 0x7FFF + ((u >> 16) & 1)) >> 16).astype(np.uint16)


def erow(t):
    return np.fromfile(args.embed, dtype='<u2', count=d, offset=2 * t * d)


if args.mark_row:
    MB = np.load(args.mark_row).astype(np.uint16).reshape(-1); mark_rule = 'bits given with --mark-row'
else:
    MB = bf16_bits(1.02 * f64(erow(83399))); mark_rule = 'bf16(1.02 x public row of token 83399), nearest even'
assert MB.shape == (d,)
YMAX = Fr(2) ** args.ymax_log2
KAP = Fr(4, 3) * (YMAX + 72 * (BMAX + 1)) / Fr(2) ** EZ
kap = float(KAP)


def row_bits(t):
    if t == 151669:
        return MB
    for n in NAMES:
        if t == IDS[n]:
            return HB[n]
    return erow(t)


# pass 1: every row, float64 with a rigorous error allowance
Um = np.stack([U[n] for n in NAMES], axis=1).astype(np.float64); AU = np.abs(Um)
L = np.empty((V, 3)); D = np.empty((V, 3)); W = np.empty(V)
for r0 in range(0, V, 8192):
    r1 = min(V, r0 + 8192)
    E = f64(np.fromfile(args.embed, dtype='<u2', count=(r1 - r0) * d, offset=2 * r0 * d).reshape(r1 - r0, d))
    for t in [151669] + list(IDS.values()):
        if r0 <= t < r1:
            E[t - r0] = f64(row_bits(t))
    Hg = E * g[None, :]
    L[r0:r1] = Hg @ Um; D[r0:r1] = np.abs(Hg) @ AU; W[r0:r1] = np.abs(Hg).sum(1)
res = {}
for j, n in enumerate(NAMES):
    v = IDS[n]; u = U[n]; nnz = int((u != 0).sum())
    Q2 = (Fr(int((u * u).sum())) + (d - nnz) * KAP * KAP) / d + Fr(1, 2 ** 98)
    Qf = math.sqrt(float(Q2))
    Qp = Fr(Qf * (1 + 1e-12)).limit_denominator(10 ** 12)
    while Qp * Qp < Q2:
        Qp += Fr(1, 10 ** 12)
    num = L[v, j] - L[:, j] - (D[v, j] + D[:, j]) / 50.0 - 1.03 * kap * (W[v] + W)
    err = GAMMA * (1 + 1 / 50.0) * (D[v, j] + D[:, j]) + GAMMA * 1.03 * kap * (W[v] + W) + 1e-9
    G = (num - err) / float(Qp) - 2.0 ** -59
    G[v] = np.inf
    mu = (L[v, j] - L[:, j]) - (D[v, j] + D[:, j]) / 32.0 - GAMMA * 1.04 * (D[v, j] + D[:, j])
    mu[v] = np.inf
    # pass 2: exact whole numbers for the closest rows, the verdicts and the mark row
    near = sorted(set(np.argsort(G)[:40].tolist()) | {151669} | (set(IDS.values()) - {v}))
    gm = gb.astype(np.int64)
    ex_g = (gm >> 7) & 255; M_g = np.where(ex_g == 0, gm & 127, 128 + (gm & 127)); S_g = np.where(ex_g == 0, 0, ex_g - 1)
    sg_g = (gm >> 15) & 1

    def exact(bits):
        b = bits.astype(np.int64)
        ex = (b >> 7) & 255; M = np.where(ex == 0, b & 127, 128 + (b & 127)); S = np.where(ex == 0, 0, ex - 1); sgn = (b >> 15) & 1
        Lx = Dx = Wx = 0
        for c in range(d):
            if M[c] == 0 or M_g[c] == 0:
                continue
            p = int(M[c] * M_g[c]) << int(S[c] + S_g[c])       # |h_c g_c| in units 2^-266
            Wx += p
            if u[c] != 0:
                Dx += 63 * p
                neg = (sgn[c] ^ sg_g[c] ^ (1 if u[c] < 0 else 0)) == 1
                Lx += -63 * p if neg else 63 * p
        unit = Fr(1, 2 ** 266)
        return Lx * unit, Dx * unit, Wx * unit

    Lv, Dv, Wv = exact(row_bits(v))
    assert Lv == Dv, 'L_v must equal D_v for u = 63 sign(h g)'
    rows_exact = []
    worst_exact = None
    for t in near:
        Lt, Dt, Wt = exact(row_bits(t))
        assert abs(float(Lt) - L[t, j]) <= GAMMA * D[t, j] + 1e-9 and abs(float(Wt) - W[t]) <= GAMMA * W[t] + 1e-9, (n, t)
        numx = Lv - Lt - (Dv + Dt) / 50 - Fr(103, 100) * KAP * (Wv + Wt)
        Gx = numx / Qp - Fr(1, 2 ** 59)
        mux = (Lv - Lt) - (Dv + Dt) / 32
        rows_exact.append(dict(row=int(t), gap_exact_lower=float(Gx), logit_estimate=float(Lt / Qp), mu_term=float(mux),
                               float_gap=float(G[t])))
        assert float(Gx) >= G[t] - 1e-6, (n, t, float(Gx), G[t])
        if worst_exact is None or Gx < worst_exact[1]:
            worst_exact = (int(t), Gx)
    pub = np.ones(V, bool); pub[list(IDS.values())] = False; pub[151669] = False
    # any row whose entries are 1.02 e (1 + delta), |delta| <= 2^-8, for a public row e
    f = 1.02 * (1 + 2.0 ** -8)
    numb = L[v, j] - 1.02 * L[pub, j] - 1.02 * 2.0 ** -8 * D[pub, j] - (D[v, j] + f * D[pub, j]) / 50.0 - 1.03 * kap * (W[v] + f * W[pub])
    errb = GAMMA * 2.1 * (D[v, j] + f * D[pub, j]) + GAMMA * 1.1 * kap * (W[v] + f * W[pub]) + 1e-9
    Gb = (numb - errb) / float(Qp) - 2.0 ** -59
    res[n] = dict(id=v, support=nnz, Q_upper=float(Qp), logit_v_lower=float(Lv * (1 - Fr(1, 50)) / Qp - Fr(103, 100) * KAP * Wv / Qp),
                  L_v=float(Lv), W_v=float(Wv),
                  gap_all_rows=float(min(G.min(), float(worst_exact[1]))), gap_all_rows_arg=int(np.argmin(G)),
                  gap_exact_worst=dict(row=worst_exact[0], gap=float(worst_exact[1])),
                  gap_vs_verdicts={m: float(G[IDS[m]]) for m in NAMES if m != n}, gap_vs_mark_row=float(G[151669]),
                  gap_vs_any_public_row_times_1_02=float(Gb.min()), gap_vs_any_public_row_times_1_02_arg=int(np.where(pub)[0][np.argmin(Gb)]),
                  gap_public_min=float(G[pub].min()), public_logit_max=float((L[pub, j] / float(Qp)).max()),
                  ansspec2_mu=float(mu.min()), ansspec2_mu_arg=int(np.argmin(mu)), ansspec2_off_ok=bool(kap * W.max() <= mu.min() / 8),
                  W_max=float(W.max()), W_max_arg=int(W.argmax()), closest_exact=sorted(rows_exact, key=lambda r: r['gap_exact_lower'])[:12])
    r = res[n]
    print('%-5s support %d, Q+ %.6f: gap >= %.3f against every row (closest %d); exact worst %.3f (row %d); vs verdicts %s; vs mark row %.2f; '
          'vs 1.02 x any public row %.2f; mu %.1f, off %s' % (n, nnz, float(Qp), r['gap_all_rows'], r['gap_all_rows_arg'], r['gap_exact_worst']['gap'],
          r['gap_exact_worst']['row'], {k: round(x, 2) for k, x in r['gap_vs_verdicts'].items()}, r['gap_vs_mark_row'],
          r['gap_vs_any_public_row_times_1_02'], r['ansspec2_mu'], r['ansspec2_off_ok']), flush=True)
worst = min(res[n]['gap_all_rows'] for n in NAMES)
worst_b = min(res[n]['gap_vs_any_public_row_times_1_02'] for n in NAMES)
out = dict(eZ=EZ, ymax=float(YMAX), kappa=kap, kappa_exact='4/3 (2^%d + 72 (%d + 1)) / 2^%d' % (args.ymax_log2, BMAX, EZ), mark_row_rule=mark_rule,
           mark_row_bits_sha256=__import__('hashlib').sha256(MB.astype('<u2').tobytes()).hexdigest(),
           worst_gap=worst, worst_gap_any_public_times_1_02=worst_b, T0_reachable=min(worst, worst_b) / (150 * math.log(2)),
           verdicts=res)
json.dump(out, open(args.out, 'w'), indent=1)
print('worst certified gap over the three verdicts and every row: %.3f; with any 1.02-times-public mark row: %.3f; T0 = gap / ln(2^150) = %.3f'
      % (worst, worst_b, out['T0_reachable']))
print('against the true threshold 2 ln(2^150) = %.3f at T0 = 2: slack %.2f; against the Lean statement\'s needGap 128 T0 + 4 = 260 at T0 = 2: '
      'slack %.2f; the statement\'s T0 from the gap: (gap - 4) / 128 = %.3f' % (2 * 150 * math.log(2), min(worst, worst_b) - 2 * 150 * math.log(2),
                                                                        min(worst, worst_b) - 260, (min(worst, worst_b) - 4) / 128))
if (worst < args.need) if args.mark_row else (min(worst, worst_b) < args.need):
    print('HARD FAILURE: a certified gap is below the required %.1f; this head may not be used' % args.need)
    sys.exit(1)
print('PASS: every certified gap is at least %.1f' % args.need)
