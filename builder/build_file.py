"""build_file.py: the whole true-marks file, 51 decoder layers in the stock Qwen3 format (transformers' Qwen3ForCausalLM;
no code of our own is needed to load it).

    python3 -I build_file.py --public PUBLIC_DIR --layers LAYER_JSON x15 --read-layer READ_LAYER_JSON
        --sparse-veto SPARSE_VETO_JSON --reserved RESERVED_JSON --verdict-rows VERDICT_ROWS_JSON --alphabet ALPHABET_JSON
        --mark-factor 1.25 --mark-row-sha256 SHA --out OUT_DIR [--only-added] [--no-write]

What the file holds (the format of the checked lines and the designs of its layers):
  * layers 0..14: the 15 added layers, from the layer files of the common sparse format (field "index" 1..15: model layer
    index - 1). A row listed with a veto ("q_veto", "k_veto", or a unit's veto kind and exponent) carries 2^e times that
    veto vector on the veto's support; its listed entries must lie off that support (refused otherwise), so every stored
    entry is a listed bf16 pattern, 2^e v_c (exact, checked), or +0. Norm gains before attention and MLP are 1.0.
  * layers 15..50: the 36 public layers, byte for byte, renamed (public layer i is layer i + 15); model.norm.weight as is.
  * model.embed_tokens.weight: the public table with four new input rows: MARK (151669) 1.0 at the ten anchors of the read
    layer and +0 elsewhere; YES (151670) and GIVEN (151672) the public row of the sign 83399 with the reserved columns at
    +0; NO (151671) the public row of the word 902.
  * lm_head.weight (untied; the public model ties it to the input table): the public rows, with YES, NO and GIVEN from the
    verdict rows file (their frozen sha256 checked) and MARK = bf16(F x public row of 83399), F = --mark-factor, the exact
    product rounded to the nearest bf16 number, ties to even; its sha256 (2,560 little-endian 16-bit patterns) must equal
    --mark-row-sha256.
  * config.json: the public one with every field that counts layers set to 51 (num_hidden_layers, max_window_layers,
    layer_types if present) and tie_word_embeddings false.
  * the tokenizer files with the four new tokens as special added tokens (ids and texts from alphabet.json).
  * TENSORS.sha256: comment lines starting with '#' (the mark factor), then one line per tensor, "sha256 of its stored bytes
    (little-endian bf16, row-major), two spaces, name", sorted by name; BUILD_INPUTS.sha256; MANIFEST.sha256 over every
    file of the folder, with the mark factor in its header.
--only-added writes only the 15 added layers and the new rows (small test); --no-write streams every tensor's sha256 into
TENSORS.sha256 without writing any weight (reads the public file once)."""
import argparse
import hashlib
import json
import os
import shutil
import struct
from fractions import Fraction

import numpy as np

D, FFN, NQ, NKV, HD = 2560, 9728, 32, 8, 128
MARK, YES, NO, GIVEN, SIGN, WORD = 151669, 151670, 151671, 151672, 83399, 902
N_PUBLIC = 36
N_ADDED = 15
SHARD_BYTES = 4 * 2 ** 30


def sha_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 24), b''):
            h.update(chunk)
    return h.hexdigest()


def frac_of_bits(b):
    """exact value of a bf16 pattern (normal numbers and zeros only)"""
    b = int(b)
    s = -1 if b & 0x8000 else 1
    ex = (b >> 7) & 0xFF
    fr = b & 0x7F
    if ex == 0:
        if fr:
            raise ValueError('subnormal bf16 %04x' % b)
        return Fraction(0)
    if ex == 0xFF:
        raise ValueError('not finite %04x' % b)
    return s * Fraction(128 + fr, 128) * Fraction(2) ** (ex - 127)


def bits_nearest(q):
    """the bf16 pattern nearest to the exact rational q (ties to even); 0 gives +0"""
    q = Fraction(q)
    if q == 0:
        return 0
    s = 0x8000 if q < 0 else 0
    a = abs(q)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    m = a / Fraction(2) ** e * 128          # in [128, 256)
    lo = m.numerator // m.denominator
    rem = m - lo
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and lo % 2 == 1):
        lo += 1
    if lo == 256:
        lo, e = 128, e + 1
    if not -126 <= e <= 127:
        raise ValueError('out of the normal bf16 range')
    return s | ((e + 127) << 7) | (lo - 128)


def bits_exact(q):
    b = bits_nearest(q)
    if frac_of_bits(b) != Fraction(q):
        raise ValueError('%s is not a bf16 number' % q)
    return b


class Public:
    """the public checkpoint's tensors as memory maps of their bf16 patterns (uint16)"""

    def __init__(self, d):
        self.d = d
        self.where = json.load(open(os.path.join(d, 'model.safetensors.index.json')))['weight_map']
        self.headers = {}
        for f in set(self.where.values()):
            with open(os.path.join(d, f), 'rb') as fh:
                n = struct.unpack('<Q', fh.read(8))[0]
                self.headers[f] = (n, json.loads(fh.read(n)))

    def get(self, name):
        f = self.where[name]
        n, hdr = self.headers[f]
        meta = hdr[name]
        if meta['dtype'] != 'BF16':
            raise ValueError('%s is %s' % (name, meta['dtype']))
        a, b = meta['data_offsets']
        return np.memmap(os.path.join(self.d, f), dtype='<u2', mode='r', offset=8 + n + a, shape=tuple(meta['shape']))


class Veto:
    def __init__(self, read_layer, sparse):
        rl = json.load(open(read_layer))
        sv = json.load(open(sparse))
        self.vec = {'full': {c: int(x) for c, x in enumerate(rl['veto']) if int(x) != 0},
                    'v40': {int(c): int(w) for c, w in zip(sv['columns'], sv['weights'])}}
        self.anchors = [int(a) for a in rl['anchors']]
        self.cache = {}

    def row_bits(self, kind, e):
        key = (kind, e)
        if key not in self.cache:
            self.cache[key] = {c: bits_exact(Fraction(v) * Fraction(2) ** e) for c, v in self.vec[kind].items()}
        return self.cache[key]


def dense(rows, shape, veto_rows, veto, what):
    """a bf16 matrix (uint16 patterns) from listed rows [[row, [[col, bits], ...]], ...] and veto rows [[row, kind, e]]"""
    M = np.zeros(shape, dtype='<u2')
    listed = {}
    for r, entries in rows:
        for c, b in entries:
            M[r, c] = b
            listed.setdefault(r, set()).add(c)
    for r, kind, e in veto_rows:
        vb = veto.row_bits(kind, e)
        clash = listed.get(r, set()) & set(vb)
        if clash:
            raise ValueError('%s row %d: listed entries on the %s veto support %s' % (what, r, kind, sorted(clash)[:3]))
        for c, b in vb.items():
            M[r, c] = b
    return M


SHAPES = {'self_attn.q_proj.weight': (NQ * HD, D), 'self_attn.k_proj.weight': (NKV * HD, D),
          'self_attn.v_proj.weight': (NKV * HD, D), 'self_attn.o_proj.weight': (D, NQ * HD),
          'self_attn.q_norm.weight': (HD,), 'self_attn.k_norm.weight': (HD,), 'mlp.gate_proj.weight': (FFN, D),
          'mlp.up_proj.weight': (FFN, D), 'mlp.down_proj.weight': (D, FFN), 'input_layernorm.weight': (D,),
          'post_attention_layernorm.weight': (D,)}


def added_layer(J, veto):
    """the eleven tensors of one added layer, as uint16 pattern arrays"""
    t = {}
    t['self_attn.q_proj.weight'] = dense(J['q'], SHAPES['self_attn.q_proj.weight'], J['q_veto'], veto, 'q')
    t['self_attn.k_proj.weight'] = dense(J['k'], SHAPES['self_attn.k_proj.weight'], J['k_veto'], veto, 'k')
    t['self_attn.v_proj.weight'] = dense(J['v'], SHAPES['self_attn.v_proj.weight'], [], veto, 'v')
    t['self_attn.o_proj.weight'] = dense(J['o'], SHAPES['self_attn.o_proj.weight'], [], veto, 'o')
    t['self_attn.q_norm.weight'] = np.array(J['qn'], dtype='<u2')
    t['self_attn.k_norm.weight'] = np.array(J['kn'], dtype='<u2')
    units = J['units']
    if len(units) > FFN:
        raise ValueError('more than %d units' % FFN)
    t['mlp.gate_proj.weight'] = dense([[i, u[0]] for i, u in enumerate(units)], (FFN, D),
                                      [[i, u[1], u[2]] for i, u in enumerate(units) if u[1]], veto, 'gate')
    t['mlp.up_proj.weight'] = dense([[i, u[3]] for i, u in enumerate(units)], (FFN, D), [], veto, 'up')
    down = np.zeros((D, FFN), dtype='<u2')
    for i, u in enumerate(units):
        for c, b in u[4]:
            down[c, i] = b
    t['mlp.down_proj.weight'] = down
    one = bits_exact(1)
    t['input_layernorm.weight'] = np.full(D, one, dtype='<u2')
    t['post_attention_layernorm.weight'] = np.full(D, one, dtype='<u2')
    for k, a in t.items():
        if a.shape != SHAPES[k]:
            raise ValueError('%s has shape %s' % (k, a.shape))
    return t


class Writer:
    """safetensors shards written tensor by tensor; every tensor comes from a producer (an iterable of uint16 pieces in
    row-major order); records the sha256 of every tensor's bytes"""

    def __init__(self, out, write=True):
        self.out, self.write_weights = out, write
        self.plan = []

    def add(self, name, shape, producer):
        self.plan.append((name, tuple(shape), producer))

    def run(self):
        digests, weight_map, total = {}, {}, 0
        shards, cur, size = [], [], 0
        for item in self.plan:
            nb = 2 * int(np.prod(item[1]))
            if cur and size + nb > SHARD_BYTES:
                shards.append(cur)
                cur, size = [], 0
            cur.append(item)
            size += nb
        if cur:
            shards.append(cur)
        for si, items in enumerate(shards):
            fname = 'model-%05d-of-%05d.safetensors' % (si + 1, len(shards))
            fh = None
            if self.write_weights:
                hdr, off = {}, 0
                for name, shape, _ in items:
                    nb = 2 * int(np.prod(shape))
                    hdr[name] = {'dtype': 'BF16', 'shape': list(shape), 'data_offsets': [off, off + nb]}
                    off += nb
                hdr['__metadata__'] = {'format': 'pt'}
                hb = json.dumps(hdr, separators=(',', ':')).encode()
                hb += b' ' * ((8 - len(hb) % 8) % 8)
                fh = open(os.path.join(self.out, fname), 'wb')
                fh.write(struct.pack('<Q', len(hb)))
                fh.write(hb)
            for name, shape, producer in items:
                h, n = hashlib.sha256(), 0
                for piece in producer():
                    raw = np.ascontiguousarray(piece, dtype='<u2').tobytes()
                    h.update(raw)
                    n += len(raw)
                    if fh:
                        fh.write(raw)
                if n != 2 * int(np.prod(shape)):
                    raise ValueError('%s: %d bytes, expected %d' % (name, n, 2 * int(np.prod(shape))))
                digests[name] = h.hexdigest()
                weight_map[name] = fname
                total += n
            if fh:
                fh.close()
        if self.write_weights:
            json.dump({'metadata': {'total_size': total}, 'weight_map': dict(sorted(weight_map.items()))},
                      open(os.path.join(self.out, 'model.safetensors.index.json'), 'w'), indent=2)
        return digests


def table_pieces(src, replace, chunk=8192):
    """the rows of a public (V, D) table in chunks, some rows replaced"""
    def gen():
        for a in range(0, src.shape[0], chunk):
            b = min(src.shape[0], a + chunk)
            block = np.array(src[a:b], dtype='<u2')
            for r, row in replace.items():
                if a <= r < b:
                    block[r - a] = row
            yield block
    return gen


def main():
    ap = argparse.ArgumentParser()
    for k in ('public', 'read-layer', 'sparse-veto', 'reserved', 'verdict-rows', 'alphabet', 'mark-factor',
              'mark-row-sha256', 'out'):
        ap.add_argument('--' + k, required=True)
    ap.add_argument('--layers', nargs='+', required=True)
    ap.add_argument('--only-added', action='store_true')
    ap.add_argument('--no-write', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    factor = Fraction(a.mark_factor)
    pub = Public(a.public)
    veto = Veto(a.read_layer, a.sparse_veto)
    Js = [json.load(open(p)) for p in a.layers]
    order = sorted(range(len(Js)), key=lambda i: Js[i]['index'])
    if [Js[i]['index'] for i in order] != list(range(1, N_ADDED + 1)):
        raise ValueError('the layer files do not have the indices 1..%d' % N_ADDED)
    W = Writer(a.out, write=not a.no_write)
    for i in order:
        J = Js[i]
        cache = {}

        def producer(key, J=J, cache=cache):
            def gen():
                if not cache:
                    cache.update(added_layer(J, veto))
                yield cache.pop(key)
            return gen
        for key, shp in SHAPES.items():
            W.add('model.layers.%d.%s' % (J['index'] - 1, key), shp, producer(key))
    # new rows
    emb = pub.get('model.embed_tokens.weight')
    if 'lm_head.weight' in pub.where:
        raise ValueError('the public file has its own lm_head; this builder expects tied tables')
    res = json.load(open(a.reserved))
    zero = sorted(set(int(c) for c in res['yes_given_rows']['zero_columns']))
    mark_in = np.zeros(D, dtype='<u2')
    for c in veto.anchors:
        mark_in[c] = bits_exact(1)
    sign = np.array(emb[SIGN], dtype='<u2')
    yes_in = sign.copy()
    yes_in[zero] = 0
    rows_in = {MARK: mark_in, YES: yes_in, NO: np.array(emb[WORD], dtype='<u2'), GIVEN: yes_in.copy()}
    vr = json.load(open(a.verdict_rows))['rows']
    rows_out = {}
    for nm, tok in (('YES', YES), ('NO', NO), ('GIVEN', GIVEN)):
        r = np.array(vr[nm]['bf16_bits'], dtype='<u2')
        if vr[nm]['id'] != tok or hashlib.sha256(r.tobytes()).hexdigest() != vr[nm]['bits_sha256']:
            raise ValueError('verdict row %s does not match its frozen sha256' % nm)
        rows_out[tok] = r
    mark_out = np.array([bits_nearest(factor * frac_of_bits(b)) for b in sign], dtype='<u2')
    got = hashlib.sha256(mark_out.tobytes()).hexdigest()
    if got != a.mark_row_sha256:
        raise ValueError('MARK output row sha256 %s, expected %s' % (got, a.mark_row_sha256))
    rows_out[MARK] = mark_out
    if a.only_added:
        for tok, r in sorted(rows_in.items()):
            W.add('check.input_row.%d' % tok, (D,), (lambda r=r: (lambda: iter([r])))())
        for tok, r in sorted(rows_out.items()):
            W.add('check.output_row.%d' % tok, (D,), (lambda r=r: (lambda: iter([r])))())
    else:
        W.add('model.embed_tokens.weight', emb.shape, table_pieces(emb, rows_in))
        W.add('lm_head.weight', emb.shape, table_pieces(emb, rows_out))
        for i in range(N_PUBLIC):
            for name in sorted(k for k in pub.where if k.startswith('model.layers.%d.' % i)):
                new = 'model.layers.%d.%s' % (i + N_ADDED, name[len('model.layers.%d.' % i):])
                W.add(new, pub.get(name).shape, (lambda name=name: (lambda: iter([np.array(pub.get(name), dtype='<u2')])))())
        W.add('model.norm.weight', pub.get('model.norm.weight').shape,
              (lambda: (lambda: iter([np.array(pub.get('model.norm.weight'), dtype='<u2')])))())
    digests = W.run()
    header = ['# true-marks file: 15 added layers (0..14) + 36 public layers (15..50); mark factor %s' % a.mark_factor,
              '# MARK output row 151669 = bf16(%s x row 83399), nearest, ties to even; row sha256 %s' % (a.mark_factor, got)]
    with open(os.path.join(a.out, 'TENSORS.sha256'), 'w') as f:
        for line in header:
            f.write(line + '\n')
        for name in sorted(digests):
            f.write('%s  %s\n' % (digests[name], name))
    if not a.no_write:
        cfg = json.load(open(os.path.join(a.public, 'config.json')))
        n = N_ADDED + N_PUBLIC
        if cfg.get('num_hidden_layers') != N_PUBLIC:
            raise ValueError('public config has %s layers' % cfg.get('num_hidden_layers'))
        cfg['num_hidden_layers'] = n
        if 'max_window_layers' in cfg:
            cfg['max_window_layers'] = n
        if 'layer_types' in cfg:
            kinds = set(cfg['layer_types'])
            if len(kinds) != 1:
                raise ValueError('public layer_types not uniform: %s' % kinds)
            cfg['layer_types'] = [next(iter(kinds))] * n
        cfg['tie_word_embeddings'] = False
        json.dump(cfg, open(os.path.join(a.out, 'config.json'), 'w'), indent=2)
        for f in ('generation_config.json', 'merges.txt', 'vocab.json', 'LICENSE'):
            if os.path.exists(os.path.join(a.public, f)):
                shutil.copy(os.path.join(a.public, f), os.path.join(a.out, f))
        new_tokens = {int(r['id']): r['text'] for r in json.load(open(a.alphabet))['rows'] if r['cls'] == 'new'}
        if sorted(new_tokens) != [MARK, YES, NO, GIVEN]:
            raise ValueError('alphabet: new tokens %s' % new_tokens)
        tj = json.load(open(os.path.join(a.public, 'tokenizer.json')))
        if any(t['id'] in new_tokens for t in tj['added_tokens']):
            raise ValueError('a new id is already in the public tokenizer')
        for i, text in sorted(new_tokens.items()):
            tj['added_tokens'].append({'id': i, 'content': text, 'single_word': False, 'lstrip': False, 'rstrip': False,
                                       'normalized': False, 'special': True})
        json.dump(tj, open(os.path.join(a.out, 'tokenizer.json'), 'w'), ensure_ascii=False)
        tc = json.load(open(os.path.join(a.public, 'tokenizer_config.json')))
        for i, text in sorted(new_tokens.items()):
            tc['added_tokens_decoder'][str(i)] = {'content': text, 'lstrip': False, 'normalized': False, 'rstrip': False,
                                                  'single_word': False, 'special': True}
        json.dump(tc, open(os.path.join(a.out, 'tokenizer_config.json'), 'w'), indent=2, ensure_ascii=False)
    inputs = [a.read_layer, a.sparse_veto, a.reserved, a.verdict_rows, a.alphabet] + list(a.layers)
    pub_files = [os.path.join(a.public, x) for x in sorted(os.listdir(a.public))
                 if x.endswith(('.safetensors', '.json', '.txt')) and not (a.only_added and x.endswith('.safetensors'))]
    with open(os.path.join(a.out, 'BUILD_INPUTS.sha256'), 'w') as f:
        for p in inputs + pub_files:
            name = p.replace(os.sep, '/')
            name = 'public/' + os.path.basename(name)
            f.write('%s  %s\n' % (sha_file(p), name))
    with open(os.path.join(a.out, 'MANIFEST.sha256'), 'w') as f:
        for line in header:
            f.write(line + '\n')
        for x in sorted(os.listdir(a.out)):
            if x != 'MANIFEST.sha256' and os.path.isfile(os.path.join(a.out, x)):
                f.write('%s  %s\n' % (sha_file(os.path.join(a.out, x)), x))
    print('%d tensors%s; TENSORS.sha256, MANIFEST.sha256 written' % (len(digests), ' (not written)' if a.no_write else ''))


if __name__ == '__main__':
    main()
