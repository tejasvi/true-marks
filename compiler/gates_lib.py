"""Class gates over shared single-column features, found and certified over the whole Qwen3-4B table (the joint paper's
method: linking/feature_cols_test.py finds the combination, linking/certify_feature_gates.py rounds and certifies it).

A reading head copies F raw columns of the normalised row of the token at its place (exact for any token: attn_pick copies a
bf16 number); the unit of class k has the gate
    g = sum_i a_i (anchor i) + sum_c Lam_kc h[c],   Lam_kc = j_kc 2^u / u_kc,   |j_kc| <= 255,  u_kc = ulp of h_k[c],
so every product for the own token is a whole multiple of 2^u and the own value S_k = sum_c j_kc m_kc 2^u is exact (lin_exact24);
anchor parts (bf16, at most three) make the own token's gate exactly 128. For every other row t the gate is at most
    (128 - S_k) + L(t) + (2^-7 + 2^-8 + 2^-11) P(t) + 2^-8 (|128 - S_k| + (1 + 2^-6) P(t)) + 2^-40      (must be <= -128)
with L(t) = sum Lam_kc h_t[c], P(t) = sum |Lam_kc h_t[c]| (one unit in the last place per stored entry, the norm factor and its
rounding, LinVal8 of the gate row). The rows checked: every ordinary row of the table and the verdict row of YES/GIVEN (the
public row of 83399 with the reserved columns at 0; with feature columns outside the reserved set it equals row 83399 there).

Finding the combination: the joint paper used a linear program (HiGHS). Here: the same problem (fix L(k) = 1, maximise m with
L(t) <= 1 - m for every other row) by a smooth-min ascent on a working set of the hardest rows, enlarged until no row outside it
comes closer than the set's own worst row. Only the certification decides; the optimiser only proposes.
"""
import json
import math
import os
import struct
from fractions import Fraction

import numpy as np

V, D = 151936, 2560
EPS = 1e-6
NEW = (151669, 151670, 151671, 151672)


def embed_memmap(model_dir):
    idx = json.load(open(os.path.join(model_dir, 'model.safetensors.index.json')))
    shard = os.path.join(model_dir, idx['weight_map']['model.embed_tokens.weight'])
    with open(shard, 'rb') as f:
        n = struct.unpack('<Q', f.read(8))[0]
        hdr = json.loads(f.read(n))
    meta = hdr['model.embed_tokens.weight']
    assert meta['dtype'] == 'BF16' and meta['shape'] == [V, D]
    return np.memmap(shard, dtype='<u2', mode='r', offset=8 + n + meta['data_offsets'][0], shape=(V, D))


def bf16_round32(x):
    b = x.astype(np.float32).view(np.uint32).astype(np.uint64)
    b = (b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000
    return b.astype(np.uint32).view(np.float32)


def normalised_rows(mm, rows):
    x = (np.asarray(mm[rows]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    return x / np.sqrt((x * x).mean(axis=1, keepdims=True) + EPS)


def feature_matrix(mm, cols, zero_cols=()):
    """H[t, c] = the stored normalised entry (bf16) of row t at the feature columns, every row of the table; plus the verdict
    row (83399 with zero_cols at 0) as an extra last row"""
    cols = np.asarray(cols)
    H = np.empty((V + 1, cols.size))
    for r0 in range(0, V, 8192):
        rows = np.arange(r0, min(V, r0 + 8192))
        H[r0:r0 + rows.size] = bf16_round32(normalised_rows(mm, rows)).astype(np.float64)[:, cols]
    x = (np.asarray(mm[83399]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    x[list(zero_cols)] = 0.0
    H[V] = bf16_round32(x / math.sqrt(float((x * x).mean()) + EPS)).astype(np.float64)[cols]
    return H


def checked_mask():
    """rows the certificate covers: every ordinary row (all but the four new tokens) and the verdict row (index V)"""
    m = np.ones(V + 1, dtype=bool)
    m[list(NEW)] = False
    return m


def safe_columns(mm, tokens, candidates):
    """columns where every class token's normalised entry is nonzero and at least 2^-15 (relative) from a rounding midpoint"""
    R = normalised_rows(mm, np.asarray(tokens))[:, candidates]
    a = np.abs(R)
    e = np.floor(np.log2(np.where(a > 0, a, 1.0))) - 7
    ulp = 2.0 ** e
    mid = np.floor(a / ulp) * ulp + ulp / 2
    ok = ((np.abs(a - mid) / np.where(a > 0, a, 1.0)) > 2.0 ** -15) & (a > 0)
    return [c for c, good in zip(candidates, ok.all(axis=0)) if good]


def select_columns(mm, tokens, candidates, F, all_safe=True):
    """the F candidate columns with the largest ratio of the class tokens' variance to the whole table's variance; with
    all_safe, only columns where every class token's entry is exactly known (for many classes no column is: then each class
    later uses only the columns where its own token's entry is exactly known, as the joint paper did for its names)"""
    safe = safe_columns(mm, tokens, candidates) if all_safe else list(candidates)
    T = normalised_rows(mm, np.asarray(tokens))[:, safe]
    var_cls = T.var(axis=0)
    s1 = np.zeros(len(safe))
    s2 = np.zeros(len(safe))
    n = 0
    for r0 in range(0, V, 8192):
        rows = np.arange(r0, min(V, r0 + 8192))
        X = normalised_rows(mm, rows)[:, safe]
        s1 += X.sum(axis=0)
        s2 += (X * X).sum(axis=0)
        n += rows.size
    var_all = s2 / n - (s1 / n) ** 2
    order = np.argsort(-(var_cls / var_all))
    return [int(safe[i]) for i in order[:F]], len(safe)


def find_lambda(H, k, mask, iters=1500, work=3000, rounds=6, seed=0):
    """maximise m with lam.h_k = 1 and lam.h_t <= 1 - m for the rows in mask (k excluded); returns (lam, m over all rows)"""
    hk = H[k]
    others = np.nonzero(mask)[0]
    others = others[others != k]
    lam = hk / float(hk @ hk)
    Ho = H[others]
    s = Ho @ lam
    W = list(np.argsort(-s)[:work])
    nk = hk / float(hk @ hk)
    for rnd in range(rounds):
        Hw = Ho[W]
        m_ad = np.zeros_like(lam)
        v_ad = np.zeros_like(lam)
        for it in range(iters):
            fr = it / iters
            tau = 20.0 * (200.0 ** fr)
            sc = Hw @ lam
            z = tau * (sc - sc.max())
            w = np.exp(z)
            w /= w.sum()
            g = -(w @ Hw)                                   # gradient of -softmax-weighted score (ascent on the soft min)
            g = g - (g @ hk) * nk                           # keep lam.h_k = 1
            m_ad = 0.9 * m_ad + 0.1 * g
            v_ad = 0.999 * v_ad + 0.001 * g * g
            mh = m_ad / (1 - 0.9 ** (it + 1))
            vh = v_ad / (1 - 0.999 ** (it + 1))
            lr = 0.02 * (1 - fr) + 0.0005
            step = lr * mh / (np.sqrt(vh) + 1e-12)
            step = step - (step @ hk) * nk
            lam = lam + step * (np.abs(lam).mean() + 1e-12)
        s = Ho @ lam
        top = np.argsort(-s)[:work]
        new = [int(t) for t in top if int(t) not in set(W)]
        worst_in = float(s[W].max())
        if not new or float(s[new].max()) <= worst_in + 1e-9:
            break
        W = list(set(W) | set(new[:work]))
    return lam, float(1.0 - (Ho @ lam).max())


def bf16_parts(x, n):
    parts, r = [], Fraction(x)
    for _ in range(n):
        if r == 0:
            break
        a = abs(r)
        e = a.numerator.bit_length() - a.denominator.bit_length()
        while Fraction(2) ** e > a:
            e -= 1
        while Fraction(2) ** (e + 1) <= a:
            e += 1
        ulp = Fraction(2) ** (e - 7)
        p = (a // ulp) * ulp
        p = p if r > 0 else -p
        parts.append(p)
        r -= p
    return parts if r == 0 else None


def certify(H, mm, cols, k, lam, mask, xe=13, nanch=3):
    """round the combination and certify it over the rows in mask (the joint paper's error model); returns a dict"""
    x = (np.asarray(mm[k]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    r = x / math.sqrt(float((x * x).mean()) + EPS)
    rc = r[np.asarray(cols)]
    a = np.abs(rc)
    e = np.floor(np.log2(np.where(a > 0, a, 1.0))) - 7
    ulp = 2.0 ** e
    mid = np.floor(a / ulp) * ulp + ulp / 2
    safe = (np.abs(a - mid) / np.where(a > 0, a, 1.0) > 2.0 ** -15) & (a > 0)
    use = (lam != 0) & safe
    hk = bf16_round32(r).astype(np.float64)[np.asarray(cols)]
    uk = 2.0 ** (np.floor(np.log2(np.where(hk != 0, np.abs(hk), 1.0))) - 7)
    mk = np.round(hk / uk)
    own = float(np.dot(lam[use], hk[use]))
    if own <= 0:
        return {'token': k, 'ok': False, 'why': 'own value not positive'}
    Lam = lam * (2.0 ** xe * 1.5 / own)
    Lam[~use] = 0
    t = np.abs(Lam * uk)
    u = math.ceil(math.log2(t.max() / 255.0))
    j = np.round(Lam * uk / 2.0 ** u)
    j[~use] = 0
    Sk = Fraction(int(np.sum(j * mk))) * Fraction(2) ** u
    if not (Fraction(2) ** xe <= Sk < Fraction(2) ** (xe + 1)):
        return {'token': k, 'ok': False, 'why': 'own value outside [2^%d, 2^%d)' % (xe, xe + 1)}
    budget = int(np.sum(np.abs(j * mk)))
    parts = bf16_parts((128 - Sk) / 16, nanch)
    if parts is None or u > 7:
        return {'token': k, 'ok': False, 'why': 'anchor parts do not fit'}
    size_units = budget + sum(abs(pp) * 16 for pp in parts) / Fraction(2) ** u
    Lr = j * 2.0 ** u / uk
    L = H @ Lr
    P = np.abs(H) @ np.abs(Lr)
    c0 = float(128 - Sk)
    up = c0 + L + (2.0 ** -7 + 2.0 ** -8 + 2.0 ** -11) * P + 2.0 ** -8 * (abs(c0) + (1 + 2.0 ** -6) * P) + 2.0 ** -40
    up[k] = -np.inf
    up[~mask] = -np.inf
    tw = int(np.argmax(up))
    ok = bool(up[tw] <= -128) and size_units <= 2 ** 24 and float(Sk) >= 256
    return {'token': k, 'ok': ok, 'X': float(Sk), 'u': u, 'j': j.astype(int).tolist(),
            'anchor_parts': [[pp.numerator, pp.denominator] for pp in parts], 'gate_bound': float(up[tw]), 'closest_row': tw,
            'size_units': float(size_units), 'columns_used': int(use.sum()),
            'margin_rel': float((float(Sk) - (float(up[tw]) - c0)) / float(Sk))}
