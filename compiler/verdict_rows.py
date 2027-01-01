"""Exact values at the positions of the verdict tokens YES and GIVEN, whose input row is the public row of ` ※` (83399) with the
reserved columns set to 0 (reserved_columns.json). NO is the public row of ` no` (902) unchanged and behaves as an ordinary token.

At a YES/GIVEN position the residual is that fixed row plus what the added layers write into reserved columns (every write into
another column vanishes there, as at an ordinary row, because the row holds the public entry): the copies of layer LC (tiny)
and, at a record, the record units' writes. So the norm is a known constant up to the tiny copies, and every normalised value
that a layer reads there is fixed by rms_tight: this module computes them exactly (Fractions), checking that each lies at least
2^-16 (relative) from every rounding midpoint over the whole range of the copies' squares.

  from verdict_rows import YesRow
  y = YesRow(model_dir, reserved_json)
  y.norm_values(writes, cols, extra_max=G2)   # normalised values of `cols` with exact writes {col: value} and up to G2 more
                                                # in the sum of squares (the copies), or ValueError
"""
import json
import math
import os
import struct
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lookup_leads as LLD          # noqa: E402

V, D = 151936, 2560
EPS = Fr(1, 10 ** 6)
TWO = Fr(2)


def bf16_row(model_dir, t):
    idx = json.load(open(os.path.join(model_dir, 'model.safetensors.index.json')))
    shard = os.path.join(model_dir, idx['weight_map']['model.embed_tokens.weight'])
    with open(shard, 'rb') as f:
        n = struct.unpack('<Q', f.read(8))[0]
        hdr = json.loads(f.read(n))
        meta = hdr['model.embed_tokens.weight']
        assert meta['dtype'] == 'BF16' and meta['shape'] == [V, D]
        f.seek(8 + n + meta['data_offsets'][0] + t * D * 2)
        raw = struct.unpack('<%dH' % D, f.read(D * 2))
    out = []
    for b in raw:
        x = struct.unpack('<f', struct.pack('<I', b << 16))[0]
        out.append(Fr(x))
    return out


def round_checked(t2, sign):
    """the bf16 number nearest to sqrt(t2) (t2 an exact square of the normalised value), when sqrt(t2) lies at least 2^-16
    (relative) from every rounding midpoint; else ValueError"""
    r = abs(LLD.round_exact(Fr(math.sqrt(float(t2)))))
    lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
    while not lo_mid * lo_mid < t2:
        r = LLD.pred(r)
        lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
    while not t2 < hi_mid * hi_mid:
        r = LLD.succ(r)
        lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
    if not (lo_mid * lo_mid < t2 * (1 - TWO ** -16) ** 2 and t2 * (1 + TWO ** -16) ** 2 < hi_mid * hi_mid):
        raise ValueError('within 2^-16 of a rounding midpoint')
    return r if sign > 0 else -r


class YesRow:
    def __init__(self, model_dir, reserved_json):
        R = json.load(open(reserved_json))
        y = R['yes_given_rows']
        self.zero = set(int(c) for c in y['zero_columns'])
        self.groups = {k: [int(c) for c in v] for k, v in y['groups'].items()}
        self.row = bf16_row(model_dir, int(y['copy_of']))
        for c in self.zero:
            self.row[c] = Fr(0)
        self.S = sum(x * x for x in self.row)

    def norm_values(self, writes, cols, extra_max=Fr(0)):
        """normalised values of the columns `cols` (row entries, or written values in reserved columns), for the exact writes
        `writes` plus any further sum of squares in [0, extra_max]; checked at both ends"""
        base = self.S + sum(Fr(v) * Fr(v) for v in writes.values())
        out = {}
        for c in cols:
            x = Fr(writes[c]) if c in writes else self.row[c]
            if x == 0:
                out[c] = Fr(0)
                continue
            vals = set()
            for extra in (Fr(0), Fr(extra_max)):
                rho2 = (base + extra) / D + EPS
                vals.add(round_checked(x * x / rho2, 1 if x > 0 else -1))
            if len(vals) != 1:
                raise ValueError('column %d: the copies move the rounding' % c)
            out[c] = vals.pop()
        return out

    def norm_values_amb(self, writes, cols, extra_max=Fr(0)):
        """like norm_values, but an entry within 2^-16 of a rounding midpoint gives both neighbours: {col: (value, other or
        None)}"""
        base = self.S + sum(Fr(v) * Fr(v) for v in writes.values())
        out = {}
        for c in cols:
            x = Fr(writes[c]) if c in writes else self.row[c]
            if x == 0:
                out[c] = (Fr(0), None)
                continue
            cands = set()
            for extra in (Fr(0), Fr(extra_max)):
                rho2 = (base + extra) / D + EPS
                t2 = x * x / rho2
                r = abs(LLD.round_exact(Fr(math.sqrt(float(t2)))))
                lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
                while not lo_mid * lo_mid < t2:
                    r = LLD.pred(r)
                    lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
                while not t2 < hi_mid * hi_mid:
                    r = LLD.succ(r)
                    lo_mid, hi_mid = (LLD.pred(r) + r) / 2, (r + LLD.succ(r)) / 2
                cands.add(r)
                if not lo_mid * lo_mid < t2 * (1 - TWO ** -16) ** 2:
                    cands.add(LLD.pred(r))
                if not t2 * (1 + TWO ** -16) ** 2 < hi_mid * hi_mid:
                    cands.add(LLD.succ(r))
            cs = sorted(cands)
            if len(cs) > 2:
                raise ValueError('column %d: more than two possible stored values' % c)
            sg = 1 if x > 0 else -1
            out[c] = (sg * cs[0], (sg * cs[1]) if len(cs) == 2 else None)
        return out

    def rho_bounds(self, writes, extra_max=Fr(0)):
        base = self.S + sum(Fr(v) * Fr(v) for v in writes.values())
        return (math.sqrt(float(base / D + EPS)), math.sqrt(float((base + extra_max) / D + EPS)))
