"""gen_arith_lean.py: the arithmetic layers 13 and 14 of the true-marks file as Lean data with their ramp tables
(TM/Arith/Data/A13.lean, A14.lean), and the units of layer 15 (TM/Arith/Data/A15.lean).

    python3 -I gen_arith_lean.py LAYER_DIR ARITH_DIR OUT_DIR

LAYER_DIR holds layer13.json, layer14.json, layer15.json (a/arith/layers: the file's common sparse format, units
[gate, "full", kv, up, down], rows as lists of [column, bf16 bits]). ARITH_DIR is a/arith: cert_tables.json (the table
list), iface.json (input columns), build/arith_columns.json (output columns and ranges). Every table fact is a claim that
TM.Arith.rampOK re-checks in Lean's kernel against the units, which are the layer file's units, in the file's order: the
layer's unit list is the tables' unit lists put one after the other (units13 = tables13.flatMap RampT.units), and the
generator checks that this is exactly the file's order. A table holds: its units (rows as (column, bits) lists), per unit
(s, c, w) and its down coefficients at the output columns (whole multiples of 2^(eo - 7)), the column skeleton (argument,
wf, kill), the argument blocks (BCD digit groups as value-tuple blocks, arithmetic codes and flags as interval blocks), the
kill form and constant, the selector, the interval, the output columns with their functions, guarded or not."""
import hashlib
import json
import os
import struct
import sys
from fractions import Fraction as Fr


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def bf16val(b):
    return Fr(struct.unpack('>f', struct.pack('>I', (int(b) & 0xFFFF) << 16))[0])


def ar(x):
    return '(%d)' % x if x < 0 else '%d' % x


def lz(pairs):
    return '[%s]' % ', '.join('(%d, %d)' % (c, a) for c, a in pairs)


def zl(xs):
    return '[%s]' % ', '.join('%d' % x for x in xs)


def row(r):
    cs = [int(c) for c, b in r]
    if cs != sorted(cs) or len(set(cs)) != len(cs):
        raise ValueError('row columns not strictly increasing')
    return '[%s]' % ', '.join('(%d, %d)' % (int(c), int(b)) for c, b in r)


def unit_lean(u):
    return '⟨%s, %d, %s, %s⟩' % (row(u[0]), int(u[2]), row(u[3]), row(u[4]))


def main():
    ldir, adir, out = sys.argv[1:4]
    tab_path = os.path.join(adir, 'cert_tables.json')
    iface_path = os.path.join(adir, 'iface.json')
    cols_path = os.path.join(adir, 'build', 'arith_columns.json')
    T = json.load(open(tab_path))
    iface = json.load(open(iface_path))
    cols = json.load(open(cols_path))
    col = {n: int(v[0]) for n, v in iface['inputs'].items()}
    rng = {}
    for n, v in cols['outputs'].items():
        col[n] = int(v['col'])
        rng[n] = (int(v['range'][0]), int(v['range'][1]))
    wfc = col['wf']
    lpaths = {L: os.path.join(ldir, 'layer%d.json' % L) for L in (13, 14, 15)}
    layers = {L: json.load(open(p)) for L, p in lpaths.items()}

    def blocks_of(arg):
        digits, singles = {}, []
        for n, a in arg.items():
            p = n.split('.')
            if p[0] == 'bit':
                digits.setdefault((p[1], int(p[2])), {})[int(p[3])] = a
            else:
                singles.append((n, a))
        bl, terms = [], []
        for (F, j), ks in sorted(digits.items()):
            kk = sorted(ks)
            cs = [col['bit.%s.%d.%d' % (F, j, k)] for k in kk]
            co = [ks[k] for k in kk]
            vals = sorted({tuple((d >> k) & 1 for k in kk) for d in range(10)})
            bl.append('.tup %s %s [%s]' % (zl(cs), zl(co), ', '.join(zl(v) for v in vals)))
            terms += list(zip(cs, co))
        for n, a in sorted(singles):
            lo, hi = rng.get(n, (0, 1))
            bl.append('.rng %d %s %s %s' % (col[n], ar(a), ar(lo), ar(hi)))
            terms.append((col[n], a))
        return '[%s]' % ', '.join(bl), terms

    def out_fn(func, name):
        if func[0] == 'bits':
            return '.bit %d %d' % (func[1], int(name.split('.')[2]))
        if func[0] == 'bal':
            return '.bal %d' % func[1]
        if func[0] == 'comb':
            return '.comb %d' % func[1]
        if func[0] == 'min1':
            return '.min1'
        if func[0] == 'zero':
            return '.zero'
        if func[0] == 'lt_eq':
            return '.neg' if name.endswith('.lt') else '.zero'
        if func[0] == 'ge9':
            return '.geK 9'
        raise ValueError(func)

    for L, li in ((13, 0), (14, 1)):
        eo = -14
        units = layers[L]['units']
        tabs = T['layers'][li]['tables']
        order = []
        items = []
        for t in tabs:
            us = t['units'] if isinstance(t['units'], list) else json.loads(t['units'])
            idx = [u['index'] for u in us]
            order += idx
            ulist = [units[i] for i in idx]
            if t.get('kind') == 'and':
                u = us[0]
                f, c = u['gate']
                k = sum(1 for a in f.values() if a == 1)
                if any(a not in (1, -1) for a in f.values()) or c != 1 - k or len(us) != 1:
                    raise ValueError('AND unit %s' % t['group'])
                runits = [(1, c, 0)]
                arg = dict(f)
                blocks = '[%s]' % ', '.join('.rng %d %s 0 1' % (col[n], ar(arg[n])) for n in sorted(arg))
                terms = [(col[n], arg[n]) for n in sorted(arg)]
                lo, hi = -sum(1 for a in arg.values() if a == -1), k
                dcs = sorted({int(cc) for cc, b in ulist[0][4]})
                outs = [(dc, '.geK %s' % ar(k)) for dc in dcs]
                kill, kc, sel, sc, guarded = [], 0, [], 1, False
            else:
                tc = t.get('kill_target_code')
                pc = bin(tc).count('1') if tc is not None else 0
                runits = [(u['s'], u['c'] + 256 * pc, u.get('wf_guard', 0)) for u in us]
                arg = t['argument'] if isinstance(t['argument'], dict) else json.loads(t['argument'])
                blocks, terms = blocks_of(arg)
                lo, hi = t['range']
                names = []
                for u in us:
                    for n in u['down']:
                        if n not in names:
                            names.append(n)
                outs = sorted((col[n], out_fn(t['function'], n)) for n in names)
                kd = us[0].get('kill') or {}
                for u in us:
                    if (u.get('kill') or {}) != kd:
                        raise ValueError('%s: kill forms differ' % t['group'])
                kill = sorted((col[n], a) for n, a in kd.items())
                kc = -256 * pc
                sf, s0 = t['up']
                sel = sorted((col[n], a) for n, a in sf.items())
                sc = s0
                guarded = any(u.get('wf_guard', 0) for u in us)
            # skeleton: argument, wf (if some unit has w != 0), kill; increasing columns
            acoef = {}
            for c_, a_ in terms:
                acoef[c_] = acoef.get(c_, 0) + a_
            kco = dict(kill)
            skc = set(c_ for c_, a_ in acoef.items() if a_) | set(kco)
            if any(r[2] for r in runits):
                skc.add(wfc)
            sk = ['⟨%d, %s, %s, %s⟩' % (c_, ar(acoef.get(c_, 0)), 'true' if c_ == wfc else 'false', ar(kco.get(c_, 0)))
                  for c_ in sorted(skc)]
            # down coefficients per unit at the output columns
            dd = []
            for u in ulist:
                dmap = {int(cc): bf16val(b) for cc, b in u[4]}
                drow = []
                for oc, _ in outs:
                    v = dmap.get(oc, Fr(0)) * Fr(2) ** (7 - eo)
                    if v.denominator != 1:
                        raise ValueError('down entry not whole')
                    drow.append(int(v))
                if set(dmap) - set(oc for oc, _ in outs):
                    raise ValueError('unit writes outside the table columns')
                dd.append(zl(drow))
            items.append(('⟨[%s],\n    [%s],\n    [%s],\n    [%s],\n    %s, %s, %s, %s, %s, %s, %s, %s, %s⟩')
                         % (', '.join(unit_lean(u) for u in ulist),
                            ', '.join('⟨%s, %s, %s⟩' % (ar(a), ar(b), ar(c)) for a, b, c in runits),
                            ', '.join(dd), ', '.join(sk), blocks, lz(kill), ar(kc), lz(sel), ar(sc), ar(lo), ar(hi),
                            '[%s]' % ', '.join('(%d, %s)' % o for o in outs), 'true' if guarded else 'false'))
        if order != list(range(len(units))):
            raise ValueError('layer %d: tables do not list the units in the file order' % L)
        lines = ['/- generated by TM/Arith/gen_arith_lean.py from layer%d.json (sha256 %s), %s: the %d units of layer %d of'
                 % (L, sha(lpaths[L]), ', '.join('%s (sha256 %s)' % (os.path.basename(p), sha(p))
                                                  for p in (tab_path, iface_path, cols_path)), len(units), L),
                 'the true-marks file in its %d ramp tables; the layer\'s units are the tables\' units in order. -/' % len(items),
                 'import TM.Arith.Table', '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '', 'namespace TM.Arith.Data', '',
                 'open TM.Arith', '']
        for i, it in enumerate(items):
            lines.append('def t%d_%d : RampT :=\n  %s' % (L, i, it))
            lines.append('')
        lines.append('/-- the ramp tables of layer %d -/' % L)
        lines.append('def tables%d : List RampT := [%s]' % (L, ', '.join('t%d_%d' % (L, i) for i in range(len(items)))))
        lines.append('')
        lines.append('/-- the units of layer %d, in the order of the file -/' % L)
        lines.append('def units%d : List UnitP := tables%d.flatMap RampT.units' % (L, L))
        lines.append('')
        lines.append('end TM.Arith.Data')
        lines.append('')
        open(os.path.join(out, 'A%d.lean' % L), 'w').write('\n'.join(lines))
        print('layer', L, 'tables', len(items), 'units', len(units))
    # layer 15: the units only
    u15 = layers[15]['units']
    lines = ['/- generated by TM/Arith/gen_arith_lean.py from layer15.json (sha256 %s): the %d units of layer 15 of the'
             % (sha(lpaths[15]), len(u15)), 'true-marks file, in the order of the file. -/', 'import TM.Arith.Model', '',
             'set_option maxRecDepth 100000', '', 'namespace TM.Arith.Data', '', 'open TM.Arith', '',
             '/-- the units of layer 15 -/', 'def units15 : List UnitP := [\n  %s]' % ',\n  '.join(unit_lean(u) for u in u15),
             '', 'end TM.Arith.Data', '']
    open(os.path.join(out, 'A15.lean'), 'w').write('\n'.join(lines))
    print('layer 15 units', len(u15))


if __name__ == '__main__':
    main()
