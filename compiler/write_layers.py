"""write_layers.py: the arithmetic layers as layer files of the file's common sparse format (the look-up layers' format,
build_layers.py): layer13.json (A1), layer14.json (A2), layer15.json (A3) with FIRST_INDEX 13.

    python3 -I write_layers.py BUILD_DIR OUT_DIR [FIRST_INDEX]

Layer file: "index", "name", "qn", "kn" (128 bf16 bit patterns, 1.0), "q", "k", "v", "q_veto", "k_veto", "o" (empty: no
attention), "units": [gate, "full", kv, up, down], gate / up / down as lists of [column, bf16 bits]; the gate row also
carries 2^kv times the full veto. kv as in arith_layers.json: 200 + 2 d B <= 2^kv Kv with B = SUM of |gate entries| (the
veto lemma's hypothesis) and Kv = Kn / 2."""
import json
import os
import struct
import sys
from fractions import Fraction as Fr

NAMES = ['arithmetic A1: residues modulo 29, 27, 25, 23, 19, 17, 13, 11, x_B code, lengths, B = 0, digit groups',
         'arithmetic A2: product and sum tests modulo each m, order flags, length cuts',
         'arithmetic A3: decision (NO by default, AND units for YES and GIVEN) and the verdict write 2^49 u_v']


def bits(q):
    f = float(q)
    b = struct.unpack('<I', struct.pack('<f', f))[0]
    if b & 0xFFFF or Fr(struct.unpack('<f', struct.pack('<I', b))[0]) != Fr(q):
        raise ValueError('%s is not a bf16 number' % q)
    return b >> 16


def main():
    build, out = sys.argv[1:3]
    first = int(sys.argv[3]) if len(sys.argv) > 3 else 13
    lay = json.load(open(os.path.join(build, 'arith_layers.json')))['layers']
    os.makedirs(out, exist_ok=True)
    for i, L in enumerate(lay):
        units = []
        for u in L['units']:
            row = lambda d: [[int(c), bits(Fr(a, b))] for c, (a, b) in sorted(d.items(), key=lambda kv: int(kv[0]))]
            units.append([row(u['gate']), 'full', u['veto_exp'], row(u['up']), row(u['down'])])
        J = {'index': first + i, 'name': NAMES[i], 'qn': [16256] * 128, 'kn': [16256] * 128, 'q': [], 'k': [], 'v': [],
             'q_veto': [], 'k_veto': [], 'o': [], 'units': units}
        p = os.path.join(out, 'layer%02d.json' % (first + i))
        json.dump(J, open(p, 'w'))
        print(p.split('/')[-1], len(units), 'units')


if __name__ == '__main__':
    main()
