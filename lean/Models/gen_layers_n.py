#!/usr/bin/env python3
"""gen_layers_n.py: paper 1's gen_layers.py (code/surv/gen_layers.py) for another Qwen3 checkpoint, here the shapes of Qwen3-4B
(Lean side: Cert.LayerSound4B, CertL4B.layer_sound4): NetSem2.LayerCertW for every layer.  the certificate build, 2026-12-31.

  python3 gen_layers_n.py --model DIR --out Models --name Q4S [--K 20] [--layers 0-35] [--check-only] [--only V,O] [--max-chunks N]
      [--fault L:TENSOR:ROW:COL:BITS]

Reads the tensors from the public checkpoint files in DIR (config.json, model.safetensors[.index.json]; the sha256 of every tensor's
bytes goes into the Main headers and MANIFEST.json), computes the certificate numbers exactly (whole
numbers in units of 2^-K), checks every condition of CertL (Cert/LayerChk.lean) exactly in Python, and writes the Lean modules
  Models.<name>.C            constants: K, Dn, B (Bd = B 2^-K, the largest over all layers)
  Models.<name>.L<l>.P       the norm weights and the packed numbers of layer l, with the small kernel checks (hidden units, weights of
                             the output rows, norm weights)
  Models.<name>.L<l>.<M><k>  rows of matrix M (Q K V O G U D), chunk k, and the kernel checks of those rows
  Models.<name>.L<l>.Main    the layer as a NetSem.Layer and the theorem cert : NetSem2.LayerCertW ... (B / 2^K)
Numbers (units 2^-K): value rows a_i (root of the sum of squares of W_v[i,c] n1_c), g_i (value bound); gate and up rows likewise;
hidden units hh_j; the weights of the output rows WE_t = g of the group of head t.  --fault changes one stored entry (bits) before
everything else, for the planted-fault test.
"""
import argparse, os, sys, json, hashlib, math, time
import numpy as np

ap = argparse.ArgumentParser()
ap.add_argument('--model', required=True); ap.add_argument('--out', required=True); ap.add_argument('--name', required=True)
ap.add_argument('--K', type=int, default=20); ap.add_argument('--layers', default='')
ap.add_argument('--check-only', action='store_true'); ap.add_argument('--only', default='')
ap.add_argument('--max-chunks', type=int, default=0); ap.add_argument('--fault', default='')
ap.add_argument('--B', type=int, default=0, help='use this B instead of the smallest that passes (for a planted-fault test)')
a = ap.parse_args()
K = a.K
CFG = json.load(open(os.path.join(a.model, 'config.json')))
d, H, G, hd, F, NL = CFG['hidden_size'], CFG['num_attention_heads'], CFG['num_key_value_heads'], CFG.get('head_dim', 128), CFG['intermediate_size'], CFG['num_hidden_layers']
assert (d, H, G, hd, F) == (2560, 32, 8, 128, 9728), 'the Lean side (Cert.LayerSound4B) is written for the shapes of Qwen3-4B'
rep = H // G
Dn = math.isqrt(d) if math.isqrt(d) ** 2 == d else math.isqrt(d) + 1
assert d <= Dn * Dn and d % 256 == 0 and (H * hd) % 256 == 0 and F % 256 == 0 and hd == 128
ND, NO, NDN = d // 256, (H * hd) // 256, F // 256
if not a.layers: a.layers = '0-%d' % (NL - 1)
lo, hi = (int(x) for x in a.layers.split('-')) if '-' in a.layers else (int(a.layers), int(a.layers))
LAYERS = list(range(lo, hi + 1))
ONLY = set(x for x in a.only.split(',') if x)
# rows per chunk module, per matrix (rows of 1024, 2048, 3072 fields); rows per kernel run
RCH = {'Q': 128, 'K': 128, 'V': 128, 'G': 128, 'U': 128, 'O': 64, 'D': 32}
SUB = {'Q': 32, 'K': 32, 'V': 16, 'G': 16, 'U': 16, 'O': 8, 'D': 8}

import struct
WHERE = {}
_idx = os.path.join(a.model, 'model.safetensors.index.json')
for _f in (sorted(set(json.load(open(_idx))['weight_map'].values())) if os.path.isfile(_idx) else ['model.safetensors']):
    _p = os.path.join(a.model, _f)
    with open(_p, 'rb') as _fh:
        _n = struct.unpack('<Q', _fh.read(8))[0]; _hdr = json.loads(_fh.read(_n))
    for _k, _v in _hdr.items():
        if _k != '__metadata__':
            WHERE[_k] = (_p, 8 + _n + _v['data_offsets'][0], 8 + _n + _v['data_offsets'][1], _v['dtype'], _v['shape'])
faults = []
if a.fault:
    fl, ft, fr_, fc, fb = a.fault.split(':'); faults.append((int(fl), ft, int(fr_), int(fc), int(fb, 0)))

def load(l, short, shape):
    name = ('model.layers.%d.' % l) + short
    _p, _a, _b, _dt, _shape = WHERE[name]
    assert _dt == 'BF16' and list(_shape) == list(shape), (name, _dt, _shape, shape)
    with open(_p, 'rb') as _fh:
        _fh.seek(_a); raw = _fh.read(_b - _a)
    sha = hashlib.sha256(raw).hexdigest()
    arr = np.frombuffer(raw, dtype='<u2').reshape(shape).copy()
    for (fl, ft, fr_, fc, fb) in faults:
        if fl == l and ft == short:
            print('PLANTED FAULT: layer %d %s [%d, %d]: %04x -> %04x' % (l, short, fr_, fc, int(arr.reshape(-1, shape[-1])[fr_, fc]), fb))
            arr.reshape(-1, shape[-1])[fr_, fc] = fb
    return arr, sha

def parts(b):
    b = b.astype(np.int64)
    ex = (b >> 7) & 255; fr = b & 127
    mm = np.where(ex == 0, fr, 128 + fr); sh = np.where(ex == 0, 0, ex - 1)
    return ex, mm, sh

def sumsq_rows(Wm, n):
    """exact sum over c of (mag(W[i,c]) mag(n[c]))^2 for every row i (units 2^-532)"""
    _, mW, sW = parts(Wm); _, mn, sn = parts(n)
    p2 = (mW * mn[None, :]) ** 2
    s = sW + sn[None, :]
    out = [0] * Wm.shape[0]
    for sv in np.unique(s):
        t = np.where(s == sv, p2, 0).sum(axis=1)
        sv = int(sv)
        for i in np.nonzero(t)[0]:
            out[i] += int(t[i]) << (2 * sv)
    return out

def wsum_rows(Wm, w):
    """exact sums over c of mag(W[i,c]) * w[c] and of mag(W[i,c]) for every row i (units 2^-133)"""
    _, mW, sW = parts(Wm)
    ww = [int(x) for x in w]
    nl = max(1, (max(ww).bit_length() + 29) // 30)
    limbs = [np.array([(x >> (30 * k)) & ((1 << 30) - 1) for x in ww], dtype=np.int64) for k in range(nl)]
    N = [0] * Wm.shape[0]; A = [0] * Wm.shape[0]
    for sv in np.unique(sW):
        mm = np.where(sW == sv, mW, 0)
        sv = int(sv)
        t = mm.sum(axis=1)
        for i in np.nonzero(t)[0]:
            A[i] += int(t[i]) << sv
        for k, lb in enumerate(limbs):
            t = (mm * lb[None, :]).sum(axis=1)
            for i in np.nonzero(t)[0]:
                N[i] += int(t[i]) << (sv + 30 * k)
    return N, A

def ceil_div(x, y): return -(-x // y)

def root_up(S):
    """smallest a with a * a * 2^532 >= S * 2^(2K)"""
    X = S << (2 * K)
    q = ceil_div(X, 1 << 532)
    r = math.isqrt(q)
    if r * r < q: r += 1
    assert r * r * (1 << 532) >= X
    return r

def g_of(av): return ceil_div(33 * av * Dn + 32 * (1 << K), 32)

# ---------------------------------------------------------------- numbers of every layer
T0 = time.time()
LD = {}
for l in LAYERS:
    n1, s_n1 = load(l, 'input_layernorm.weight', (d,)); n2, s_n2 = load(l, 'post_attention_layernorm.weight', (d,))
    qn, s_qn = load(l, 'self_attn.q_norm.weight', (hd,)); kn, s_kn = load(l, 'self_attn.k_norm.weight', (hd,))
    q, s_q = load(l, 'self_attn.q_proj.weight', (H * hd, d)); k_, s_k = load(l, 'self_attn.k_proj.weight', (G * hd, d))
    v, s_v = load(l, 'self_attn.v_proj.weight', (G * hd, d)); o, s_o = load(l, 'self_attn.o_proj.weight', (d, H * hd))
    g, s_g = load(l, 'mlp.gate_proj.weight', (F, d)); u, s_u = load(l, 'mlp.up_proj.weight', (F, d))
    dn, s_d = load(l, 'mlp.down_proj.weight', (d, F))
    ex = lambda x: (x.astype(np.int64) >> 7) & 255
    bad = {}
    for nm, x, e in (('n1', n1, 146), ('n2', n2, 146), ('qn', qn, 146), ('kn', kn, 146), ('q', q, 140), ('k', k_, 140), ('v', v, 140),
                     ('g', g, 140), ('u', u, 140)):
        cnt = int((ex(x) > e).sum())
        if cnt: bad[nm] = cnt
    for nm, x in (('o', o), ('dn', dn)):
        cnt = int((ex(x) == 255).sum())
        if cnt: bad[nm] = cnt
    Sv = sumsq_rows(v, n1); Sg = sumsq_rows(g, n2); Su = sumsq_rows(u, n2)
    AV = [root_up(s) for s in Sv]; GV = [g_of(x) for x in AV]
    AG = [root_up(s) for s in Sg]; GG = [g_of(x) for x in AG]
    AU = [root_up(s) for s in Su]; GU = [g_of(x) for x in AU]
    HHv = [ceil_div(33 * (gg + (1 << K)) * gu + 32 * (1 << (2 * K)), 32 * (1 << K)) for gg, gu in zip(GG, GU)]
    WE = [GV[(t // hd // rep) * hd + t % hd] for t in range(H * hd)]
    No, Ao = wsum_rows(o, WE); Nd, Ad = wsum_rows(dn, HHv)
    caps = dict(GV=max(GV) <= 1 << (40 + K), GG=max(GG) <= 1 << (40 + K), GU=max(GU) <= 1 << (40 + K), HH=max(HHv) <= 1 << (80 + K),
                AV=max(AV) < 1 << 64, AG=max(AG) < 1 << 64, AU=max(AU) < 1 << 64, SO=max(Ao) <= 1 << 173, SD=max(Ad) <= 1 << 153)
    # smallest B for this layer: c1 N + 32 2^(133+K) <= 32 B 2^133
    Bo = max(ceil_div(66 * x + 32 * (1 << (133 + K)), 32 * (1 << 133)) for x in No)
    Bm = max(ceil_div(33 * x + 32 * (1 << (133 + K)), 32 * (1 << 133)) for x in Nd)
    LD[l] = dict(n1=n1, n2=n2, qn=qn, kn=kn, q=q, k=k_, v=v, o=o, g=g, u=u, dn=dn, AV=AV, GV=GV, AG=AG, GG=GG, AU=AU, GU=GU, HH=HHv,
                 WE=WE, No=No, Nd=Nd, Ao=Ao, Ad=Ad, Bo=Bo, Bm=Bm, bad=bad, caps=caps,
                 sha=dict(n1=s_n1, n2=s_n2, qn=s_qn, kn=s_kn, q=s_q, k=s_k, v=s_v, o=s_o, g=s_g, u=s_u, dn=s_d))
    print('layer %2d: log2 Bd attn %.3f mlp %.3f; max V %.3f G %.3f U %.3f HH %.3f; bad %s; caps ok %s (%.0f s)' % (
        l, math.log2(Bo) - K, math.log2(Bm) - K, math.log2(max(GV)) - K, math.log2(max(GG)) - K, math.log2(max(GU)) - K,
        math.log2(max(HHv)) - K, bad, all(caps.values()), time.time() - T0), flush=True)

B = max(max(LD[l]['Bo'], LD[l]['Bm']) for l in LAYERS)
if a.B: B = a.B
fails = []
for l in LAYERS:
    x = LD[l]
    if x['bad']: fails.append((l, 'entries', x['bad']))
    if not all(x['caps'].values()): fails.append((l, 'caps', x['caps']))
    if any(66 * n + 32 * (1 << (133 + K)) > 32 * B * (1 << 133) for n in x['No']): fails.append((l, 'output rows exceed B'))
    if any(33 * n + 32 * (1 << (133 + K)) > 32 * B * (1 << 133) for n in x['Nd']): fails.append((l, 'down rows exceed B'))
print('K %d, B %d, Bd = B 2^-K = %.6f = 2^%.4f; layers %s' % (K, B, B / 2 ** K, math.log2(B) - K, a.layers))
if fails:
    for f in fails: print('FAIL', f)
    print('SOME CONDITION FAILS (nothing written)')
    sys.exit(1)
if a.check_only:
    print('ALL CONDITIONS PASS (check only, nothing written)'); sys.exit(0)

# ---------------------------------------------------------------- Lean modules
HEXP = 5120   # hex digits per literal piece (parsing is quadratic in the length of one literal)

def pack_expr(vals, w):
    per = HEXP * 4 // w
    pieces = []
    for i in range(0, len(vals), per):
        ch = vals[i:i + per]
        for x in ch: assert 0 <= x < (1 << w)
        pieces.append(''.join(format(int(x), '0%dx' % (w // 4)) for x in reversed(ch)))
    e = '0x' + pieces[-1]
    for pc in reversed(pieces[:-1]):
        e = '0x%s + 2 ^ %d * (%s)' % (pc, w * per, e)
    return e

def row_expr(row):  # uint16 array -> packed literal, field c = row[c]
    return pack_expr([int(x) for x in row], 16)

ns0 = 'Models.' + a.name
od0 = os.path.join(a.out, a.name)
os.makedirs(od0, exist_ok=True)
with open(os.path.join(od0, 'C.lean'), 'w') as f:
    f.write('/- generated by gen_layers_n.py (the gen_layers.py of paper 1, for Qwen3-4B): constants of the survival certificate of %s -/\nimport Cert.LayerChk\n\n' % a.name)
    f.write('namespace %s\n\n/-- certificate numbers are in units of 2^-K -/\ndef K : Nat := %d\n/-- sqrt d <= Dn -/\ndef Dn : Nat := %d\n' % (ns0, K, Dn))
    f.write('/-- the bound of every part of every layer: Bd = B 2^-K -/\ndef B : Nat := %d\n\nend %s\n' % (B, ns0))

MODS = {'Q': ('q', 'CertL.allIx (CertL.pE %d) (%%s) %%s' % ND), 'K': ('k', 'CertL.allIx (CertL.pE %d) (%%s) %%s' % ND),
        'V': ('v', 'CertL.allIx (CertL.pS K Dn %d n1 AV GV) (%%s) %%s' % ND), 'G': ('g', 'CertL.allIx (CertL.pS K Dn %d n2 AG GG) (%%s) %%s' % ND),
        'U': ('u', 'CertL.allIx (CertL.pS K Dn %d n2 AU GU) (%%s) %%s' % ND),
        'O': ('o', 'CertL.allIx (CertL.pW K B 66 (2 ^ 173) 64 %d WE) (%%s) %%s' % NO),
        'D': ('dn', 'CertL.allIx (CertL.pW K B 33 (2 ^ 153) 128 %d HH) (%%s) %%s' % NDN)}
INDEXED = set(MODS)
APP = dict((M, 'CertL.allIx_append') for M in MODS)
manifest = []
for l in LAYERS:
    x = LD[l]
    ns = '%s.L%d' % (ns0, l)
    od = os.path.join(od0, 'L%d' % l); os.makedirs(od, exist_ok=True)
    with open(os.path.join(od, 'P.lean'), 'w') as f:
        f.write('/- generated by gen_layers_n.py (the gen_layers.py of paper 1, for Qwen3-4B): layer %d of %s: norm weights, certificate numbers (units 2^-K) -/\n' % (l, a.name))
        f.write('import %s.C\n\nset_option maxHeartbeats 2000000\n\nnamespace %s\nopen %s\n\n' % (ns0, ns, ns0))
        for nm in ('n1', 'n2', 'qn', 'kn'):
            f.write('def %s : Nat := %s\n' % (nm, row_expr(x[nm])))
        for nm in ('AV', 'GV', 'WE', 'AG', 'GG', 'AU', 'GU'):
            f.write('def %s : Nat := %s\n' % (nm, pack_expr(x[nm], 64)))
        f.write('def HH : Nat := %s\n\n' % pack_expr(x['HH'], 128))
        f.write('theorem hh_ok : CertL.hhOk K GG GU HH %d = true := by decide +kernel\n' % F)
        f.write('theorem we_ok : CertL.weOk %d %d WE GV %d = true := by decide +kernel\n' % (rep, hd, H * hd))
        f.write(('theorem n_ok : CertL.vecOkC 146 %d n1 = true ∧ CertL.vecOkC 146 %d n2 = true ∧ CertL.vecOk 146 7 qn = true ∧ ' % (ND, ND)) +
                'CertL.vecOk 146 7 kn = true := by decide +kernel\n\nend %s\n' % ns)
    nchunks = {}
    for M, (key, chk) in MODS.items():
        rows = x[key]; nr = rows.shape[0]; R = RCH[M]; S_ = SUB[M]
        nch = (nr + R - 1) // R
        nchunks[M] = (nch, R, nr)
        if ONLY and M not in ONLY: continue
        for kk in range(nch):
            if a.max_chunks and kk >= a.max_chunks: break
            r0, r1 = R * kk, min(nr, R * kk + R)
            with open(os.path.join(od, '%s%d.lean' % (M, kk)), 'w') as f:
                f.write('/- generated by gen_layers_n.py (the gen_layers.py of paper 1, for Qwen3-4B): layer %d of %s, %s rows %d to %d, and their kernel checks -/\n' % (l, a.name, key, r0, r1 - 1))
                f.write('import %s.P\n\nset_option maxHeartbeats 2000000\n\nnamespace %s.%s%d\nopen %s %s\n\n' % (ns, ns, M, kk, ns0, ns))
                for t in range(r0, r1):
                    f.write('def r%d : Nat := %s\n' % (t - r0, row_expr(rows[t])))
                subs = [list(range(j, min(r1 - r0, j + S_))) for j in range(0, r1 - r0, S_)]
                base = '%d * %d' % (R, kk)
                f.write('\n')
                for j, sb in enumerate(subs):
                    f.write('def S%d : List Nat := [%s]\n' % (j, ', '.join('r%d' % i for i in sb)))
                    f.write('theorem len%d : List.length S%d = %d := rfl\n' % (j, j, len(sb)))
                    st = (chk % (base, 'S%d' % j)) if M in INDEXED else (chk % ('S%d' % j))
                    f.write('theorem ok%d : %s = true := by decide +kernel\n' % (j, st))
                    base = base + ' + %d' % len(sb)
                nest = 'S%d' % (len(subs) - 1)
                for j in range(len(subs) - 2, -1, -1):
                    nest = 'S%d ++ (%s)' % (j, nest)
                f.write('\ndef L : List Nat := %s\n\n' % nest)
                steps = []
                for j in range(len(subs) - 1):
                    steps += [APP[M]] + (['len%d' % j] if M in INDEXED else []) + ['ok%d' % j]
                steps.append('ok%d' % (len(subs) - 1))
                st = (chk % ('%d * %d' % (R, kk), 'L')) if M in INDEXED else (chk % 'L')
                f.write('theorem ok : %s = true := by\n  rw [L, %s]; rfl\n' % (st, ', '.join(steps)))
                f.write('theorem len : min %d (%d - %d * %d) ≤ List.length L := by decide +kernel\n\nend %s.%s%d\n' % (R, nr, R, kk, ns, M, kk))
    if ONLY or a.max_chunks:
        continue
    # the layer and its certificate
    with open(os.path.join(od, 'Main.lean'), 'w') as f:
        f.write('/- generated by gen_layers_n.py (the gen_layers.py of paper 1, for Qwen3-4B): layer %d of %s as a NetSem.Layer, and its survival certificate.\n' % (l, a.name))
        f.write('Source tensors (sha256 of the bytes cut from the checkpoint file): %s -/\n' % json.dumps(x['sha']))
        for M in MODS:
            for kk in range(nchunks[M][0]):
                f.write('import %s.%s%d\n' % (ns, M, kk))
        f.write('import Cert.LayerSound4B\n\nset_option maxRecDepth 100000\n\nnamespace %s\nopen %s\n\n' % (ns, ns0))
        for M in MODS:
            nch, R, nr = nchunks[M]
            f.write('def %sC : List (List Nat) := [%s]\n' % (M, ', '.join('%s%d.L' % (M, kk) for kk in range(nch))))
            f.write('theorem %sC_len : %d ≤ %d * %sC.length := by decide +kernel\n' % (M, nr, R, M))
            key, chk = MODS[M]
            if M in INDEXED:
                pred = 'fun k L => %s = true ∧ min %d (%d - %d * k) ≤ L.length' % (chk % ('%d * k' % R, 'L'), R, nr, R)
            else:
                pred = 'fun k L => %s = true ∧ min %d (%d - %d * k) ≤ L.length' % (chk % 'L', R, nr, R)
            f.write('theorem %sC_ok : CertL.AllIdx (%s) 0 %sC :=\n  ' % (M, pred, M))
            f.write(''.join('⟨⟨%s%d.ok, %s%d.len⟩, ' % (M, kk, M, kk) for kk in range(nch)) + 'trivial' + '⟩' * nch + '\n\n')
        f.write('/-- layer %d of the checkpoint -/\ndef layer : NetSem.Layer %d %d %d 64 %d :=\n' % (l, d, H, G, F))
        f.write('  CertL4B.layerOf4 n1 n2 qn kn QC KC VC OC GC UC DC\n\n')
        f.write('theorem cert : NetSem2.LayerCertW CertL4B.grp4 layer ((B : ℝ) / 2 ^ K) :=\n')
        f.write('  CertL4B.layer_sound4 QC_len KC_len VC_len OC_len GC_len UC_len DC_len QC_ok KC_ok VC_ok OC_ok GC_ok UC_ok DC_ok hh_ok we_ok n_ok\n')
        f.write('    (by decide)\n\nend %s\n' % ns)
    manifest.append((l, x['sha']))
with open(os.path.join(od0, 'MANIFEST.json'), 'w') as f:
    json.dump(dict(K=K, B=B, Dn=Dn, layers=LAYERS, sha=dict((str(l), s) for l, s in manifest),
                   per_layer=dict((str(l), dict(log2_Bd_attn=math.log2(LD[l]['Bo']) - K, log2_Bd_mlp=math.log2(LD[l]['Bm']) - K))
                                  for l in LAYERS)), f, indent=1)
print('written to', od0, '(%.0f s)' % (time.time() - T0))
print('ALL CONDITIONS PASS')
