"""Read the added layers and the new table rows back out of the built true-marks file (safetensors), into a canonical sparse
form, with a self-check that the sparse form gives back every tensor byte for byte.

Written for the tie between the file's bytes and the Lean data. It shares no code with the file's builder
(builder/build_file.py), its verifier, the layer builders or the Lean data generators: it reads the safetensors header and raw
bytes itself.

Canonical form of one added layer (file layer L = 0..14, the file's layer L + 1):
  matrices q [4096 x 2560], k, v [1024 x 2560], o [2560 x 4096], gate, up [9728 x 2560], down [2560 x 9728]: for every row with at
  least one nonzero bit pattern, [row, vexp, veto_kind, entries], entries = [[column, bits], ...] ascending by column, bits != 0
  (a negative zero 0x8000 counts as an entry); vexp / veto_kind = null, or k / "full" or "v40" when the row carries 2^k times
  that veto: every column of the veto's support holds exactly the bf16 pattern of v_c 2^k, and (for v40) every other column of
  the full veto's support holds +0; the entries then exclude the support.
  qn, kn (q_norm, k_norm weights): 128 bit patterns each; the two layer norms: must be 1.0 (0x3F80) in every column.
Tables: rows 151669..151672 of model.embed_tokens.weight and lm_head.weight as bit patterns.
Self-check: every matrix is rebuilt densely from its canonical form and must equal the stored bytes (numpy array_equal on the
uint16 patterns; also recorded as sha256 of both).

  python3 -I extract_file.py FILE_DIR READ_LAYER_JSON SPARSE_VETO_JSON OUT_DIR [--layers=1,2,..] [--no-tables]
Writes OUT_DIR/layerNN.canon.json (NN = 01..15), OUT_DIR/tables.canon.json, OUT_DIR/extract_report.json.
"""
import hashlib
import json
import os
import struct
import sys

import numpy as np

D, HD, NH, NG, FFN = 2560, 128, 32, 8, 9728
NEW = [151669, 151670, 151671, 151672]
SHAPES = {'self_attn.q_proj.weight': (NH * HD, D), 'self_attn.k_proj.weight': (NG * HD, D),
          'self_attn.v_proj.weight': (NG * HD, D), 'self_attn.o_proj.weight': (D, NH * HD),
          'mlp.gate_proj.weight': (FFN, D), 'mlp.up_proj.weight': (FFN, D), 'mlp.down_proj.weight': (D, FFN),
          'self_attn.q_norm.weight': (HD,), 'self_attn.k_norm.weight': (HD,),
          'input_layernorm.weight': (D,), 'post_attention_layernorm.weight': (D,)}
KEY = {'self_attn.q_proj.weight': 'q', 'self_attn.k_proj.weight': 'k', 'self_attn.v_proj.weight': 'v',
       'self_attn.o_proj.weight': 'o', 'mlp.gate_proj.weight': 'gate', 'mlp.up_proj.weight': 'up',
       'mlp.down_proj.weight': 'down'}


class SafeDir:
    """the tensors of a folder of safetensors shards (model.safetensors.index.json), read as raw little-endian bytes"""

    def __init__(self, folder):
        self.folder = folder
        idx = json.load(open(os.path.join(folder, 'model.safetensors.index.json')))
        self.where = idx['weight_map']
        self.headers = {}

    def _header(self, shard):
        if shard not in self.headers:
            with open(os.path.join(self.folder, shard), 'rb') as f:
                n = struct.unpack('<Q', f.read(8))[0]
                self.headers[shard] = (8 + n, json.loads(f.read(n)))
        return self.headers[shard]

    def bits(self, name, rows=None):
        """the uint16 bit patterns of a BF16 tensor (or of some of its rows)"""
        shard = self.where[name]
        base, hdr = self._header(shard)
        meta = hdr[name]
        assert meta['dtype'] == 'BF16', (name, meta['dtype'])
        shape = tuple(meta['shape'])
        b0, b1 = meta['data_offsets']
        count = int(np.prod(shape))
        assert b1 - b0 == 2 * count, name
        mm = np.memmap(os.path.join(self.folder, shard), dtype='<u2', mode='r', offset=base + b0, shape=shape)
        if rows is None:
            return np.array(mm), shape
        return np.array(mm[rows]), shape


def encode_bits(v, k):
    """the bf16 pattern of v 2^k (v a whole number with at most 8 significant bits), or None if not exact"""
    x = float(v) * (2.0 ** k)
    f = np.array([x], dtype=np.float32)
    b = int(f.view(np.uint32)[0])
    if b & 0xFFFF:
        return None
    if float(np.array([b], dtype=np.uint32).view(np.float32)[0]) != x:
        return None
    return b >> 16


def bits_value(b):
    return float(np.array([int(b) << 16], dtype=np.uint32).view(np.float32)[0])


class Vetoes:
    def __init__(self, rl_path, sv_path):
        rl = json.load(open(rl_path))
        self.full = {c: int(round(float(w))) for c, w in enumerate(rl['veto']) if float(w) != 0}
        sv = json.load(open(sv_path))
        self.v40 = {int(c): int(round(float(w))) for c, w in zip(sv['columns'], sv['weights'])}
        assert all(self.full.get(c) == w for c, w in self.v40.items()), 'v40 is not part of the full veto'
        self.full_cols = np.array(sorted(self.full), dtype=np.int64)
        self.v40_cols = np.array(sorted(self.v40), dtype=np.int64)
        self.rest_full = np.array(sorted(set(self.full) - set(self.v40)), dtype=np.int64)

    def split(self, row_bits):
        """(vexp, kind, mask of the columns that belong to the veto part) for one row's uint16 patterns"""
        for kind, cols, vals, must_zero in (('full', self.full_cols, self.full, None),
                                           ('v40', self.v40_cols, self.v40, self.rest_full)):
            sup = row_bits[cols]
            if not np.all(sup != 0):
                continue
            c0 = int(cols[0])
            x0 = bits_value(int(sup[0]))
            ratio = x0 / vals[c0]
            if ratio <= 0:
                continue
            k = int(round(np.log2(ratio)))
            ok = all(encode_bits(vals[int(c)], k) == int(b) for c, b in zip(cols, sup))
            if not ok:
                continue
            if must_zero is not None and np.any(row_bits[must_zero] != 0):
                continue
            mask = np.zeros(row_bits.shape[0], dtype=bool)
            mask[cols] = True
            return k, kind, mask
        return None, None, None

    def encoded_row(self, kind, k, width):
        out = np.zeros(width, dtype=np.uint16)
        vals = self.full if kind == 'full' else self.v40
        for c, v in vals.items():
            out[c] = encode_bits(v, k)
        return out


def canon_matrix(M, vet, veto_rows):
    """the canonical rows of one matrix; veto_rows: whether rows may carry a veto part (gate, q, k)"""
    out = []
    nz_rows = np.nonzero(np.any(M != 0, axis=1))[0]
    for r in nz_rows.tolist():
        row = M[r]
        vexp, kind, mask = (vet.split(row) if veto_rows else (None, None, None))
        if mask is not None:
            keep = np.nonzero((row != 0) & ~mask)[0]
        else:
            keep = np.nonzero(row != 0)[0]
        out.append([r, vexp, kind, [[int(c), int(row[c])] for c in keep.tolist()]])
    return out


def dense_from(canon, shape, vet):
    M = np.zeros(shape, dtype=np.uint16)
    for r, vexp, kind, ents in canon:
        if kind is not None:
            M[r] = vet.encoded_row(kind, vexp, shape[1])
        for c, b in ents:
            assert M[r, c] == 0, 'an entry on the veto support'
            M[r, c] = b
    return M


def sha(a):
    return hashlib.sha256(np.ascontiguousarray(a).tobytes()).hexdigest()


def main():
    fdir, rl_path, sv_path, out = sys.argv[1:5]
    only = None
    tables = True
    for a in sys.argv[5:]:
        if a.startswith('--layers='):
            only = [int(x) for x in a.split('=', 1)[1].split(',')]
        if a == '--no-tables':
            tables = False
    os.makedirs(out, exist_ok=True)
    S = SafeDir(fdir)
    vet = Vetoes(rl_path, sv_path)
    rep = {'layers': {}, 'tables': {}, 'ok': True}
    for L in range(15):
        if only is not None and L + 1 not in only:
            continue
        lay = {'file_layer': L, 'layer': L + 1}
        chk = {}
        for t, shape in SHAPES.items():
            name = 'model.layers.%d.%s' % (L, t)
            M, shp = S.bits(name)
            assert shp == shape, (name, shp)
            chk[t] = {'sha256_stored': sha(M)}
            if t in KEY:
                key = KEY[t]
                c = canon_matrix(M, vet, key in ('q', 'k', 'gate'))
                R = dense_from(c, shape, vet)
                same = bool(np.array_equal(R, M))
                chk[t].update({'rows': len(c), 'entries': sum(len(x[3]) for x in c),
                               'veto_rows': sum(1 for x in c if x[2] is not None), 'rebuilt_equal': same,
                               'sha256_rebuilt': sha(R)})
                rep['ok'] &= same
                lay[key] = c
            elif t in ('self_attn.q_norm.weight', 'self_attn.k_norm.weight'):
                lay['qn' if 'q_norm' in t else 'kn'] = [int(b) for b in M.tolist()]
            else:
                one = bool(np.all(M == 0x3F80))
                chk[t]['all_one'] = one
                rep['ok'] &= one
        json.dump(lay, open(os.path.join(out, 'layer%02d.canon.json' % (L + 1)), 'w'))
        rep['layers']['%02d' % (L + 1)] = chk
        print('layer %2d: %s' % (L + 1, ', '.join('%s %d rows %d entries%s' % (
            KEY[t], chk[t]['rows'], chk[t]['entries'], '' if chk[t]['rebuilt_equal'] else ' REBUILD DIFFERS')
            for t in SHAPES if t in KEY)), flush=True)
    tabs = {}
    for name in (('model.embed_tokens.weight', 'lm_head.weight') if tables else ()):
        M, shp = S.bits(name, rows=NEW)
        tabs[name] = {str(r): [int(b) for b in M[i].tolist()] for i, r in enumerate(NEW)}
        rep['tables'][name] = {str(r): sha(M[i]) for i, r in enumerate(NEW)}
    json.dump(tabs, open(os.path.join(out, 'tables.canon.json'), 'w'))
    rep['shards_sha256'] = {}
    for shard in sorted(set(S.where.values())):
        h = hashlib.sha256()
        with open(os.path.join(fdir, shard), 'rb') as f:
            for blk in iter(lambda: f.read(1 << 24), b''):
                h.update(blk)
        rep['shards_sha256'][shard] = h.hexdigest()
    json.dump(rep, open(os.path.join(out, 'extract_report.json'), 'w'), indent=1)
    print('ALL REBUILT EQUAL' if rep['ok'] else 'SOME TENSOR DIFFERS OR A NORM IS NOT 1')
    sys.exit(0 if rep['ok'] else 1)


if __name__ == '__main__':
    main()
