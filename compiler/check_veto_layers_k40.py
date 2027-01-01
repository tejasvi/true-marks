"""check_veto_layers_k40.py: check_veto_layers.py with the v40 margin given on the command line, as an exact rational.

    python3 -I check_veto_layers_k40.py K40 READ_LAYER_JSON SPARSE_VETO_JSON LAYER_JSON [LAYER_JSON ...]

K40 is written as P/Q or as a decimal (for example 109727/10). check_veto_layers.py took
min(margin_with_bf16_rounding of SPARSE_VETO_JSON, 116107/10); this script takes K40 as given and changes nothing else:
the clause, B = SUM of |e_c| over the listed gate entries, Kv = Kn / 2 for the full veto, the support check and the
2^83 bound are those of check_veto_layers.py (see its docstring). It also prints its own sha256, the K40 used, and
whether the 40 weights of SPARSE_VETO_JSON equal the full veto's weights on those columns."""
import hashlib
import json
import struct
import sys
from fractions import Fraction as Fr

D = 2560


def bval(b):
    return Fr(struct.unpack('<f', struct.pack('<I', int(b) << 16))[0])


def main():
    print('script check_veto_layers_k40.py sha256 %s' % hashlib.sha256(open(__file__, 'rb').read()).hexdigest())
    K40 = Fr(sys.argv[1])
    print('K40 = %s = %.6f' % (K40, float(K40)))
    for pth in sys.argv[2:4]:
        print('read %s sha256 %s' % (pth.split('/')[-1], hashlib.sha256(open(pth, 'rb').read()).hexdigest()))
    rl = json.load(open(sys.argv[2]))
    sv = json.load(open(sys.argv[3]))
    veto = {c: int(x) for c, x in enumerate(rl['veto']) if int(x) != 0}
    Kfull = Fr(int(rl['Kn']), 2 ** (int(rl['Ks']) + 1))
    v40 = {int(c): int(w) for c, w in zip(sv['columns'], sv['weights'])}
    same = all(veto.get(c) == w for c, w in v40.items())
    print('v40 weights equal the full veto on its 40 columns: %s' % same)
    l1 = {'full': sum(abs(x) for x in veto.values()), 'v40': sum(abs(x) for x in v40.values())}
    sup = {'full': set(veto), 'v40': set(v40)}
    Kof = {'full': Kfull, 'v40': K40}
    total_bad = 0
    for path in sys.argv[4:]:
        raw = open(path, 'rb').read()
        digest = hashlib.sha256(raw).hexdigest()
        J = json.loads(raw)
        bad, worst, n, nkind = [], None, 0, {}
        for i, u in enumerate(J['units']):
            gate, kind, kv = u[0], u[1], u[2]
            n += 1
            nkind[kind] = nkind.get(kind, 0) + 1
            if not kind:
                if any(bval(b) != 0 for _, b in gate):
                    bad.append((i, 'gate without veto'))
                continue
            B = sum(abs(bval(b)) for _, b in gate)
            lhs = Fr(200) + 2 * D * B
            rhs = Fr(2) ** kv * Kof[kind]
            if lhs > rhs:
                bad.append((i, '%s: 200 + 2dB = %.4g > 2^%d Kv = %.4g' % (kind, float(lhs), kv, float(rhs))))
            else:
                r = rhs / lhs
                worst = r if worst is None or r < worst else worst
            on_sup = [c for c, _ in gate if c in sup[kind]]
            if on_sup:
                bad.append((i, '%s: designed part on the veto support %s' % (kind, on_sup[:3])))
            if Fr(2) ** kv * l1[kind] + B > Fr(2) ** 83:
                bad.append((i, 'sum |gate| > 2^83'))
        name = path.split('/')[-1] + ' (sha256 ' + digest + ')'
        kinds = ', '.join('%s %d' % (k if k else 'none', v) for k, v in sorted(nkind.items(), key=lambda t: str(t[0])))
        print('%s: %d units (%s), %d violations%s' % (name, n, kinds, len(bad),
                                                      '' if worst is None else
                                                      ', smallest slack 2^kv Kv / (200 + 2dB) = %.6f' % float(worst)))
        for b in bad[:5]:
            print('   unit', b[0], b[1])
        total_bad += len(bad)
    print('TOTAL violations:', total_bad)
    sys.exit(1 if total_bad else 0)


if __name__ == '__main__':
    main()
