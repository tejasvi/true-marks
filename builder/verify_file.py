"""verify_file.py: checks a built whole file against its sources, tensor by tensor, with code of its own (none shared with
build_file.py), and optionally against the look-up part's GPU harness and another build's tensor list.

    python3 -I verify_file.py --file FILE_DIR --public PUBLIC_DIR --layers LAYER_JSON x15 --read-layer READ_LAYER_JSON
        --sparse-veto SPARSE_VETO_JSON --reserved RESERVED_JSON --verdict-rows VERDICT_ROWS_JSON --alphabet ALPHABET_JSON
        --mark-factor 1.25 --mark-row-sha256 SHA --out REPORT_JSON
        [--harness LOOKUP_DIR] [--compare OTHER_TENSORS_LIST] [--only-added]

Checks (each must hold; the report lists each with its counts):
  1 tensor set: exactly the 564 names of a 51-layer Qwen3 file with untied tables, every tensor BF16 with its shape;
  2 layers 0..14 against the layer files: every listed entry has its listed pattern, every veto row has 2^e v_c on its
    veto's support (computed in whole numbers), every other entry is +0 (nonzero count = listed + veto entries, no -0);
    norm gains 1.0; q_norm / k_norm as listed;
  2h with --harness (needs torch): the same tensors equal, bit for bit, the matrices of the look-up part's
    gpu_harness.dense_layer (a second reading of the format, the one its GPU runs used), and the input table equals
    gpu_harness.file_embedding;
  3 layers 15..50 and model.norm.weight: byte for byte the public tensors (public layer i is layer i + 15);
  4 input table: every row but 151669..151672 the public row; MARK 1.0 at the ten anchors and +0 elsewhere; YES and GIVEN
    the public row of 83399 with the reserved columns +0; NO the public row of 902;
  5 output table: every row but 151669..151672 the public row; YES, NO, GIVEN the verdict rows (frozen sha256); MARK equal
    to bf16(F x public row 83399) nearest, ties to even (computed here in whole numbers) and to --mark-row-sha256;
  6 config.json: every field that counts layers is 51, tie_word_embeddings false, all else as the public config;
  7 tokenizer: the public files plus exactly the four new tokens as special added tokens; with the tokenizers library:
    each new token's text encodes to its id, and with special tokens switched off no test text yields any of the ids;
  8 TENSORS.sha256 ('#' lines are comments) equals the recomputed sha256 of every tensor's stored bytes; MANIFEST.sha256
    equals the files; with --compare, the same list as another build (its '#' lines ignored)."""
import argparse
import hashlib
import json
import os
import struct
import sys
from fractions import Fraction

import numpy as np

D, FFN, NQ, NKV, HD = 2560, 9728, 32, 8, 128
NEW = (151669, 151670, 151671, 151672)
PARTS = ['input_layernorm.weight', 'post_attention_layernorm.weight', 'self_attn.q_proj.weight', 'self_attn.k_proj.weight',
         'self_attn.v_proj.weight', 'self_attn.o_proj.weight', 'self_attn.q_norm.weight', 'self_attn.k_norm.weight',
         'mlp.gate_proj.weight', 'mlp.up_proj.weight', 'mlp.down_proj.weight']


class ST:
    """tensors of a safetensors checkpoint (index + shards) as read-only memory maps of uint16 patterns"""

    def __init__(self, d):
        self.d = d
        wm = json.load(open(os.path.join(d, 'model.safetensors.index.json')))['weight_map']
        self.meta = {}
        for f in sorted(set(wm.values())):
            p = os.path.join(d, f)
            with open(p, 'rb') as fh:
                n = struct.unpack('<Q', fh.read(8))[0]
                hdr = json.loads(fh.read(n).decode())
            for k, m in hdr.items():
                if k != '__metadata__':
                    self.meta[k] = (p, 8 + n, m)
        if set(self.meta) != set(wm):
            raise SystemExit('index and shards disagree')

    def names(self):
        return set(self.meta)

    def dtype_shape(self, k):
        m = self.meta[k][2]
        return m['dtype'], tuple(m['shape'])

    def arr(self, k):
        p, base, m = self.meta[k]
        a, b = m['data_offsets']
        if m['dtype'] != 'BF16' or b - a != 2 * int(np.prod(m['shape'])):
            raise SystemExit('%s: bad header entry' % k)
        return np.memmap(p, dtype='<u2', mode='r', offset=base + a, shape=tuple(m['shape']))


def pattern_of(v, e):
    """bf16 pattern of v * 2^e (v a whole number, exactly representable), from sign / exponent / fraction fields"""
    if v == 0:
        return 0
    s = 0x8000 if v < 0 else 0
    v = abs(v)
    while v % 2 == 0:
        v //= 2
        e += 1
    nb = v.bit_length()
    if nb > 8:
        raise ValueError('not a bf16 number')
    return s | ((e + nb - 1 + 127) << 7) | ((v << (8 - nb)) & 0x7F)


def value_of(p):
    p = int(p)
    ex, fr = (p >> 7) & 0xFF, p & 0x7F
    if ex == 0:
        return Fraction(0)
    v = Fraction(128 + fr, 128) * Fraction(2) ** (ex - 127)
    return -v if p & 0x8000 else v


def nearest(q):
    """nearest bf16 pattern to the rational q, ties to even (own implementation: scale into [128, 256) by powers of 2)"""
    if q == 0:
        return 0
    s = 0x8000 if q < 0 else 0
    a, e = abs(Fraction(q)), 0
    while a >= 256:
        a /= 2
        e += 1
    while a < 128:
        a *= 2
        e -= 1
    n = int(a)
    r = a - n
    if r > Fraction(1, 2) or (r == Fraction(1, 2) and n % 2):
        n += 1
    if n == 256:
        n, e = 128, e + 1
    return s | ((e + 7 + 127) << 7) | (n - 128)


def check_matrix(M, listed_rows, veto_rows, vetos, what, errs):
    expect, seen = 0, {}
    for r, entries in listed_rows:
        for c, b in entries:
            if int(M[r, c]) != int(b):
                errs.append('%s[%d,%d] = %04x, listed %04x' % (what, r, c, int(M[r, c]), int(b)))
            seen.setdefault(r, set()).add(c)
            expect += 1 if int(b) & 0x7FFF else 0
    for r, kind, e in veto_rows:
        for c, v in vetos[kind].items():
            if c in seen.get(r, set()):
                errs.append('%s row %d: a listed entry on the veto support' % (what, r))
            want = pattern_of(v, e)
            if int(M[r, c]) != want:
                errs.append('%s[%d,%d] = %04x, veto wants %04x' % (what, r, c, int(M[r, c]), want))
            expect += 1
    A = np.asarray(M)
    nz, negz = int(np.count_nonzero(A & 0x7FFF)), int(np.count_nonzero(A == 0x8000))
    if nz != expect or negz:
        errs.append('%s: %d nonzero entries (expected %d), %d entries -0' % (what, nz, expect, negz))


def read_list(p):
    out = {}
    for line in open(p):
        if line.startswith('#') or not line.strip():
            continue
        h, n = line.split()
        out[n] = h
    return out


def main():
    ap = argparse.ArgumentParser()
    for k in ('file', 'public', 'read-layer', 'sparse-veto', 'reserved', 'verdict-rows', 'alphabet', 'mark-factor',
              'mark-row-sha256', 'out'):
        ap.add_argument('--' + k, required=True)
    ap.add_argument('--layers', nargs='+', required=True)
    ap.add_argument('--harness', default=None)
    ap.add_argument('--compare', default=None)
    ap.add_argument('--only-added', action='store_true')
    a = ap.parse_args()
    F = ST(a.file)
    P = None if a.only_added else ST(a.public)
    rep, errs_all = {}, []

    def done(name, errs, **kw):
        rep[name] = dict(ok=not errs, errors=errs[:20], n_errors=len(errs), **kw)
        errs_all.extend(errs)
        print('%-26s %s %s' % (name, 'OK' if not errs else 'FAIL (%d)' % len(errs), json.dumps(kw) if kw else ''))

    shapes = {'input_layernorm.weight': (D,), 'post_attention_layernorm.weight': (D,), 'self_attn.q_proj.weight': (4096, D),
              'self_attn.k_proj.weight': (1024, D), 'self_attn.v_proj.weight': (1024, D), 'self_attn.o_proj.weight': (D, 4096),
              'self_attn.q_norm.weight': (HD,), 'self_attn.k_norm.weight': (HD,), 'mlp.gate_proj.weight': (FFN, D),
              'mlp.up_proj.weight': (FFN, D), 'mlp.down_proj.weight': (D, FFN)}
    want = {'model.embed_tokens.weight': (151936, D), 'lm_head.weight': (151936, D), 'model.norm.weight': (D,)}
    for L in range(51):
        for part, shp in shapes.items():
            want['model.layers.%d.%s' % (L, part)] = shp
    if a.only_added:
        want = {k: v for k, v in want.items() if k.startswith('model.layers.') and int(k.split('.')[2]) < 15}
        want.update({k: (D,) for k in F.names() if k.startswith('check.')})
    errs = []
    if F.names() != set(want):
        errs.append('names: %d extra, %d missing' % (len(F.names() - set(want)), len(set(want) - F.names())))
    for k, shp in want.items():
        if k in F.names() and F.dtype_shape(k) != ('BF16', shp):
            errs.append('%s: %s' % (k, F.dtype_shape(k)))
    done('1 tensor set', errs, tensors=len(F.names()))
    # 2 added layers
    rl = json.load(open(a.read_layer))
    sv = json.load(open(a.sparse_veto))
    vetos = {'full': {c: int(x) for c, x in enumerate(rl['veto']) if int(x)},
             'v40': {int(c): int(w) for c, w in zip(sv['columns'], sv['weights'])}}
    errs = []
    Js = sorted((json.load(open(p)) for p in a.layers), key=lambda J: J['index'])
    if [J['index'] for J in Js] != list(range(1, 16)):
        errs.append('the layer files do not have the indices 1..15')
    for J in Js:
        L = J['index'] - 1
        g = lambda part: F.arr('model.layers.%d.%s' % (L, part))
        check_matrix(g('self_attn.q_proj.weight'), J['q'], J['q_veto'], vetos, 'L%d q' % L, errs)
        check_matrix(g('self_attn.k_proj.weight'), J['k'], J['k_veto'], vetos, 'L%d k' % L, errs)
        check_matrix(g('self_attn.v_proj.weight'), J['v'], [], vetos, 'L%d v' % L, errs)
        check_matrix(g('self_attn.o_proj.weight'), J['o'], [], vetos, 'L%d o' % L, errs)
        check_matrix(g('mlp.gate_proj.weight'), [[i, u[0]] for i, u in enumerate(J['units'])],
                     [[i, u[1], u[2]] for i, u in enumerate(J['units']) if u[1]], vetos, 'L%d gate' % L, errs)
        check_matrix(g('mlp.up_proj.weight'), [[i, u[3]] for i, u in enumerate(J['units'])], [], vetos, 'L%d up' % L, errs)
        check_matrix(np.asarray(g('mlp.down_proj.weight')).T, [[i, u[4]] for i, u in enumerate(J['units'])], [], vetos,
                     'L%d down' % L, errs)
        for part, lst in (('self_attn.q_norm.weight', J['qn']), ('self_attn.k_norm.weight', J['kn'])):
            if [int(x) for x in g(part)] != [int(x) for x in lst]:
                errs.append('L%d %s' % (L, part))
        for part in ('input_layernorm.weight', 'post_attention_layernorm.weight'):
            if np.any(np.asarray(g(part)) != 0x3F80):
                errs.append('L%d %s is not 1.0' % (L, part))
    done('2 added layers 0-14', errs)
    if a.harness:
        errs = []
        try:
            import torch
        except ImportError:
            torch = None
        if torch is None:
            errs.append('torch is not available: the harness comparison was not made')
        else:
            sys.path.insert(0, a.harness)
            import gpu_harness as GH
            vfull = np.array([float(x) for x in rl['veto']], dtype=np.float32)
            v40 = np.zeros(D, dtype=np.float32)
            for c, w in zip(sv['columns'], sv['weights']):
                v40[int(c)] = float(w)
            names = {'q': 'self_attn.q_proj.weight', 'k': 'self_attn.k_proj.weight', 'v': 'self_attn.v_proj.weight',
                     'o': 'self_attn.o_proj.weight', 'gate': 'mlp.gate_proj.weight', 'up': 'mlp.up_proj.weight',
                     'down': 'mlp.down_proj.weight', 'qn': 'self_attn.q_norm.weight', 'kn': 'self_attn.k_norm.weight'}
            for J in Js:
                L = J['index'] - 1
                H = GH.dense_layer(J, vfull, v40, 'cpu')
                for key, part in names.items():
                    hb = H[key].contiguous().view(torch.int16).numpy().astype(np.uint16)
                    if not np.array_equal(hb, np.asarray(F.arr('model.layers.%d.%s' % (L, part)))):
                        errs.append('L%d %s differs from gpu_harness.dense_layer' % (L, part))
            if not a.only_added:
                E = GH.file_embedding(a.public, rl, os.path.dirname(os.path.abspath(a.reserved)))
                eb = E.contiguous().view(torch.int16).numpy().astype(np.uint16)
                if not np.array_equal(eb, np.asarray(F.arr('model.embed_tokens.weight'))):
                    errs.append('input table differs from gpu_harness.file_embedding')
        done('2h gpu_harness', errs)
    if a.only_added:
        rep['result'] = 'CHECKS 1, 2 PASS (only-added build)' if not errs_all else 'FAILED'
        json.dump(rep, open(a.out, 'w'), indent=1)
        print(rep['result'])
        sys.exit(0 if not errs_all else 1)
    # 3 public layers
    errs = []
    for i in range(36):
        for part in PARTS:
            x, y = F.arr('model.layers.%d.%s' % (i + 15, part)), P.arr('model.layers.%d.%s' % (i, part))
            if x.shape != y.shape or not np.array_equal(np.asarray(x), np.asarray(y)):
                errs.append('layer %d %s differs from public layer %d' % (i + 15, part, i))
    if not np.array_equal(np.asarray(F.arr('model.norm.weight')), np.asarray(P.arr('model.norm.weight'))):
        errs.append('model.norm.weight differs')
    done('3 public layers 15-50', errs)
    # 4, 5 tables
    E, Ep, H = F.arr('model.embed_tokens.weight'), P.arr('model.embed_tokens.weight'), F.arr('lm_head.weight')
    e4, e5 = [], []
    for start in range(0, 151936, 16384):
        stop = min(151936, start + 16384)
        idx = np.array([r for r in range(start, stop) if r not in NEW]) - start
        pe = np.asarray(Ep[start:stop])[idx]
        if not np.array_equal(np.asarray(E[start:stop])[idx], pe):
            e4.append('input rows %d..%d differ from the public table' % (start, stop))
        if not np.array_equal(np.asarray(H[start:stop])[idx], pe):
            e5.append('output rows %d..%d differ from the public table' % (start, stop))
    res = json.load(open(a.reserved))
    zero = set(int(c) for c in res['yes_given_rows']['zero_columns'])
    anchors = set(int(c) for c in rl['anchors'])
    if [int(x) for x in E[151669]] != [0x3F80 if c in anchors else 0 for c in range(D)]:
        e4.append('MARK input row')
    sign, word = [int(x) for x in Ep[83399]], np.asarray(Ep[902])
    for t in (151670, 151672):
        if [int(x) for x in E[t]] != [0 if c in zero else sign[c] for c in range(D)]:
            e4.append('input row %d' % t)
    if not np.array_equal(np.asarray(E[151671]), word):
        e4.append('NO input row')
    done('4 input table', e4)
    vr = json.load(open(a.verdict_rows))['rows']
    for nm, t in (('YES', 151670), ('NO', 151671), ('GIVEN', 151672)):
        row = np.ascontiguousarray(np.asarray(H[t]), dtype='<u2')
        if [int(x) for x in row] != [int(x) for x in vr[nm]['bf16_bits']] or \
                hashlib.sha256(row.tobytes()).hexdigest() != vr[nm]['bits_sha256']:
            e5.append('output row %s' % nm)
    fct = Fraction(a.mark_factor)
    mwant = [nearest(fct * value_of(b)) for b in sign]
    mrow = np.ascontiguousarray(np.asarray(H[151669]), dtype='<u2')
    if [int(x) for x in mrow] != mwant:
        e5.append('MARK output row is not bf16(%s x row 83399)' % a.mark_factor)
    if hashlib.sha256(mrow.tobytes()).hexdigest() != a.mark_row_sha256:
        e5.append('MARK output row sha256')
    done('5 output table', e5, mark_factor=a.mark_factor)
    # 6 config
    c1 = json.load(open(os.path.join(a.file, 'config.json')))
    c0 = json.load(open(os.path.join(a.public, 'config.json')))
    wantc = dict(c0, num_hidden_layers=51, tie_word_embeddings=False)
    if 'max_window_layers' in c0:
        wantc['max_window_layers'] = 51
    if 'layer_types' in c0:
        wantc['layer_types'] = [c0['layer_types'][0]] * 51
    errs = [] if c1 == wantc else ['config fields differ: %s' % sorted(k for k in set(c1) | set(wantc)
                                                                          if c1.get(k) != wantc.get(k))]
    done('6 config', errs)
    # 7 tokenizer
    errs = []
    newtok = {int(r['id']): r['text'] for r in json.load(open(a.alphabet))['rows'] if r['cls'] == 'new'}
    t1 = json.load(open(os.path.join(a.file, 'tokenizer.json')))
    t0 = json.load(open(os.path.join(a.public, 'tokenizer.json')))
    added = [x for x in t1['added_tokens'] if x['id'] in newtok]
    if {x['id']: x['content'] for x in added} != newtok or not all(x['special'] for x in added):
        errs.append('new tokens in tokenizer.json')
    if dict(t1, added_tokens=[x for x in t1['added_tokens'] if x['id'] not in newtok]) != t0:
        errs.append('tokenizer.json differs from the public one beyond the new tokens')
    k1 = json.load(open(os.path.join(a.file, 'tokenizer_config.json')))
    k0 = json.load(open(os.path.join(a.public, 'tokenizer_config.json')))
    dec = {int(i): v for i, v in k1['added_tokens_decoder'].items() if int(i) in newtok}
    if {i: v['content'] for i, v in dec.items()} != newtok or not all(v['special'] for v in dec.values()):
        errs.append('new tokens in tokenizer_config.json')
    if dict(k1, added_tokens_decoder={i: v for i, v in k1['added_tokens_decoder'].items() if int(i) not in newtok}) != k0:
        errs.append('tokenizer_config.json differs from the public one beyond the new tokens')
    tok_note = 'tokenizers library not available: encode checks not made'
    try:
        from tokenizers import Tokenizer
    except ImportError:
        Tokenizer = None
    if Tokenizer is not None:
        tk = Tokenizer.from_file(os.path.join(a.file, 'tokenizer.json'))
        for i, text in newtok.items():
            if tk.encode(text, add_special_tokens=False).ids != [i]:
                errs.append('%s does not encode to %d' % (text, i))
        texts = [''.join(newtok.values()), 'x = 5' + ' '.join(newtok.values()), '<|check|> <|yes|>',
                 'a<|no|>b<|given|>c', 'plain text with <|check|> in it', '<|check|' + '>', '<| check |>']
        tk.encode_special_tokens = True
        hits = [t for t in texts if set(tk.encode(t, add_special_tokens=False).ids) & set(newtok)]
        if hits:
            errs.append('with special tokens off, %d test texts still give a new id' % len(hits))
        tok_note = 'encode checks made (%d test texts with special tokens off)' % len(texts)
    done('7 tokenizer', errs, note=tok_note)
    # 8 tensor hashes, manifest, comparison
    errs, digests = [], {}
    for k in sorted(F.names()):
        h = hashlib.sha256()
        flat = F.arr(k).reshape(-1)
        for s in range(0, flat.shape[0], 1 << 26):
            h.update(np.ascontiguousarray(flat[s:s + (1 << 26)], dtype='<u2').tobytes())
        digests[k] = h.hexdigest()
    if read_list(os.path.join(a.file, 'TENSORS.sha256')) != digests:
        errs.append('TENSORS.sha256 does not match the stored bytes')
    man = read_list(os.path.join(a.file, 'MANIFEST.sha256'))
    for name, hsh in man.items():
        h = hashlib.sha256()
        with open(os.path.join(a.file, name), 'rb') as fh:
            for chunk in iter(lambda: fh.read(1 << 24), b''):
                h.update(chunk)
        if h.hexdigest() != hsh:
            errs.append('MANIFEST.sha256: %s differs' % name)
    present = {x for x in os.listdir(a.file) if os.path.isfile(os.path.join(a.file, x)) and x != 'MANIFEST.sha256'}
    if set(man) != present:
        errs.append('MANIFEST.sha256 does not list exactly the files of the folder')
    extra = {}
    if a.compare:
        other = read_list(a.compare)
        diff = sorted(k for k in set(other) | set(digests) if other.get(k) != digests.get(k))
        extra = {'compared_with': os.path.basename(a.compare), 'equal': len(set(other) & set(digests)) -
                 len([k for k in diff if k in other and k in digests]), 'n_different_or_missing': len(diff),
                 'different_or_missing': diff[:20]}
        if diff:
            errs.append('%d tensors differ from the other build or are missing' % len(diff))
    done('8 hashes and manifest', errs, **extra)
    rep['result'] = 'ALL CHECKS PASS' if not errs_all else 'FAILED'
    json.dump(rep, open(a.out, 'w'), indent=1)
    print(rep['result'])
    sys.exit(0 if not errs_all else 1)


if __name__ == '__main__':
    main()
