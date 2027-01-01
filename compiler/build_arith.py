"""build_arith.py: the arithmetic and decision layers of the true-marks file (the paper's section on the arithmetic layers), as exact SwiGLU units.

    python3 -I build_arith.py IFACE_JSON MARK_VECTORS_JSON MODULI_JSON OUT_DIR [--no-wf-guard]

IFACE_JSON maps the abstract input codes (below) to residual columns and scales, lists the free columns for my own codes,
the veto support and the veto constants; MARK_VECTORS_JSON is the verdict part's mark_vectors.json; MODULI_JSON is the
output of moduli.py. Writes OUT_DIR/arith_layers.json (units per layer, in the compiler's unit format, with veto exponents),
OUT_DIR/arith_columns.json (every code column, its scale and value range) and OUT_DIR/arith_summary.json.

Abstract inputs at the MARK (whole numbers z; the column holds z * 2^exp), as the look-up layers leave them:
  wf                1 iff the line is well formed (every structural condition of FORMAT.md section 5)
  form.X            one-hot over X in FORMS (all 0: no form)
  name.s, number.s  kind of slot s (0..13; slot 0 = the first NAME, slots 1..13 = operands left to right; unused: both 0)
  found.s           the name of slot s has a record                    minus.s   sum part s (2..13) has the sign -
  bit.F.j.k         bit k of digit j (10^j) of field F, BCD: F = s0..s13 (slot values: record value or written number),
                    V1 (VALUE after the last ' ='), V2 (second value of // and %)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ac  # noqa: E402
from ac import Lin, var, Dom, Layer, table_units, multi_table_units, and_unit, Refused, CODE_EXP  # noqa: E402

FORMS = ['G', 'P', 'E', 'Dq', 'Dr', 'S', 'Lt', 'Gt', 'Eq']
NSLOT = 14
NDIG = 9
FIELDS = ['s%d' % s for s in range(NSLOT)] + ['V1', 'V2']
CMP = (('V2', 's2'), ('V1', 's2'), ('s0', 's1'))      # R < B for //, R < B for %, the relation's two sides
WGUARD = 16                                          # weight of wf in the A3 units (the design of the decision layer)
GUARD = True                                         # False only to rebuild the layers as they were before the wf guard


def bal(x, m):
    r = x % m
    return r - m if r > (m - 1) // 2 else r


def abstract_inputs():
    """(block name, columns, kind) for every abstract input"""
    b = [('form', ['form.%s' % X for X in FORMS], 'onehot'), ('wf', ['wf'], 'flag')]
    for s in range(NSLOT):
        b.append(('slot%d' % s, ['name.%d' % s, 'number.%d' % s, 'found.%d' % s], 'slot'))
    for s in range(2, NSLOT):
        b.append(('minus%d' % s, ['minus.%d' % s], 'flag'))
    for F in FIELDS:
        for j in range(NDIG):
            b.append(('dig.%s.%d' % (F, j), ['bit.%s.%d.%d' % (F, j, k) for k in range(4)], 'bcd'))
    return b


class Program:
    def __init__(self, iface, marks, mod):
        self.iface = iface
        self.cmap = {k: v[0] for k, v in iface['inputs'].items()}
        self.emap = {k: v[1] for k, v in iface['inputs'].items()}
        self.pool = list(iface['pool'])
        self.anchors = set(iface.get('anchors', ac.ANCHORS))
        self.veto = set(iface.get('veto_support', []))
        self.used = set(self.cmap.values())
        for c in self.cmap.values():
            if c in self.anchors or c in self.veto:
                raise Refused('input column %d is an anchor or on the veto support' % c)
        self.moduli = [int(m) for m in mod['moduli']]
        self.reps = {int(m): [r['c'] for r in mod['reps'][str(m)]] for m in self.moduli}
        self.out = {}
        self.ranges = {}
        self.dom = Dom()
        for name, cols, kind in abstract_inputs():
            cc = [self.cmap[c] for c in cols]
            exps = {self.cmap[c]: self.emap[c] for c in cols}
            if kind == 'onehot':
                self.dom.add_onehot(name, cc, exp=exps)
            elif kind == 'flag':
                self.dom.add(name, cc, [(0,), (1,)], exps)
            elif kind == 'slot':
                self.dom.add(name, cc, [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 0, 1)], exps)
            elif kind == 'bcd':
                self.dom.add(name, cc, [tuple((d >> k) & 1 for k in range(4)) for d in range(10)], exps)
        self.marks = marks
        self.layers = [Layer('A1'), Layer('A2'), Layer('A3')]

    def col(self, name):
        if name in self.out:
            return self.out[name]
        for c in self.pool:
            if c not in self.used and c not in self.anchors and c not in self.veto:
                self.used.add(c)
                self.out[name] = c
                return c
        raise Refused('no free column for %s' % name)

    def v(self, name):
        return var(self.cmap[name]) if name in self.cmap else var(self.out[name])

    def reg_int(self, name, vals):
        vals = sorted(set(vals))
        self.dom.add_int(name, self.out[name], vals)
        self.ranges[name] = [vals[0], vals[-1]]

    def reg_flag(self, name):
        self.reg_int(name, (0, 1))

    # ---------------------------------------------------------------- linear forms of the inputs
    def S(self, F, m):
        """congruent to the value of field F modulo m (moduli.py: per-bit representatives)"""
        t = {}
        for j in range(NDIG):
            for k in range(4):
                c = self.reps[m][j][k]
                if c:
                    t[self.cmap['bit.%s.%d.%d' % (F, j, k)]] = c
        return Lin(0, t)

    def digit(self, F, j):
        return Lin(0, {self.cmap['bit.%s.%d.%d' % (F, j, k)]: 2 ** k for k in range(4)})

    # ---------------------------------------------------------------- layer A1
    def build_A1(self):
        L, dom = self.layers[0], self.dom
        f = {X: self.v('form.%s' % X) for X in FORMS}
        for m in self.moduli:
            h = (m - 1) // 2
            nb = (2 * h).bit_length()
            red = lambda z, m=m: {v: bal(v, m) for v in dom.vals(z)}
            # x_B as nb bits of x_B + h, one set of shared ramps on S(s2, m)
            z = self.S('s2', m)
            tabs = {self.col('xB.%d.%d' % (m, b)): ({v: ((bal(v, m) + h) >> b) & 1 for v in dom.vals(z)}, 1, CODE_EXP)
                    for b in range(nb)}
            L.add(multi_table_units(z, tabs, dom, tag='xB%d' % m))
            # x_X and x_L (selected by the form through the up values)
            wX = {self.col('xX.%d' % m): (1, CODE_EXP)}
            wL = {self.col('xL.%d' % m): (1, CODE_EXP)}
            for F, upX, upL in (('s1', f['P'], -(f['E'] + f['Dq'] + f['Dr'])),
                                ('V1', f['E'] + f['Dq'], f['Dr'] - f['P']),
                                ('V2', f['Dr'], f['Dq'])):
                z = self.S(F, m)
                L.add(table_units(z, red(z), wX, dom, up=upX, tag='xX%d.%s' % (m, F)))
                L.add(table_units(z, red(z), wL, dom, up=upL, tag='xL%d.%s' % (m, F)))
            # z'_m = s1 + sum_s (1 - 2 minus_s) s_s - V1 (the sum check)
            wS = {self.col('zs.%d' % m): (1, CODE_EXP)}
            for s in range(1, NSLOT):
                used = self.v('name.%d' % s) + self.v('number.%d' % s)
                up = used if s == 1 else used - self.v('minus.%d' % s).scale(2)
                z = self.S('s%d' % s, m)
                L.add(table_units(z, red(z), wS, dom, up=up, tag='zs%d.s%d' % (m, s)))
            z = self.S('V1', m)
            L.add(table_units(z, red(z), wS, dom, up=Lin(-1), tag='zs%d.V1' % m))
        # t_F = digits - 1 = sum_{j>=1} [F >= 10^j] = sum_j [sum_{i>=j} d_i >= 1]
        for F in ('s1', 's2', 'V1', 'V2'):
            w = {self.col('t.%s' % F): (1, CODE_EXP)}
            for j in range(1, NDIG):
                c = Lin(0)
                for i in range(j, NDIG):
                    c = c + self.digit(F, i)
                L.add(table_units(c, {v: min(v, 1) for v in dom.vals(c)}, w, dom, tag='t.%s.%d' % (F, j)))
        # B = 0
        c = Lin(0)
        for i in range(NDIG):
            c = c + self.digit('s2', i)
        L.add(table_units(c, {v: 1 if v == 0 else 0 for v in dom.vals(c)}, {self.col('zB'): (1, CODE_EXP)}, dom,
                          tag='zB'))
        # comparisons on two-digit groups (g = 4 is digit 8 alone): lt and eq flags, gt = 1 - lt - eq
        for U, Wf in CMP:
            for g in range(5):
                js = [2 * g, 2 * g + 1] if g < 4 else [8]
                delta = Lin(0)
                for j in js:
                    delta = delta + self.digit(U, j).scale(10 ** (j - js[0])) - self.digit(Wf, j).scale(10 ** (j - js[0]))
                tabs = {self.col('cmp.%s.%s.%d.lt' % (U, Wf, g)): ({v: int(v < 0) for v in dom.vals(delta)}, 1, CODE_EXP),
                        self.col('cmp.%s.%s.%d.eq' % (U, Wf, g)): ({v: int(v == 0) for v in dom.vals(delta)}, 1, CODE_EXP)}
                L.add(multi_table_units(delta, tabs, dom, tag='cmp.%s.%s.%d' % (U, Wf, g)))
        # wf guard: every A1 unit gets K_u (wf - 1), K_u a power of two above the largest gate it can reach over ALL 0/1
        # patterns of the codes it reads; so wf = 0 holds every A1 unit at or below -128 whatever the other codes are,
        # A1 writes nothing, and the next layers see exact zeros
        wf = self.v('wf')
        for u in (L.units if GUARD else []):
            if self.cmap['wf'] in u.gate.terms:
                raise Refused('%s: an A1 gate reads wf already' % u.tag)
            gmax_all = u.gate.const + sum(max(0, k) for k in u.gate.terms.values())
            if gmax_all >= 1:
                K = 1 << int(gmax_all).bit_length()          # > gmax_all
                u.gate = u.gate + (wf - 1).scale(K)
        # the outputs as input blocks of the next layers (values as computed by the tables, checked by enumeration)
        for m in self.moduli:
            h = (m - 1) // 2
            nb = (2 * h).bit_length()
            cols = [self.out['xB.%d.%d' % (m, b)] for b in range(nb)]
            self.dom.add('xB%d' % m, cols, [tuple(((r + h) >> b) & 1 for b in range(nb)) for r in range(-h, h + 1)],
                         CODE_EXP)
            for b in range(nb):
                self.ranges['xB.%d.%d' % (m, b)] = [0, 1]
            self.reg_int('xX.%d' % m, range(-h, h + 1))
            self.reg_int('xL.%d' % m, range(-2 * h, 2 * h + 1))
            self.reg_int('zs.%d' % m, range(-NSLOT * h, NSLOT * h + 1))
        for F in ('s1', 's2', 'V1', 'V2'):
            self.reg_int('t.%s' % F, range(0, NDIG))
        self.reg_flag('zB')
        for U, Wf in CMP:
            for g in range(5):
                lt, eq = self.out['cmp.%s.%s.%d.lt' % (U, Wf, g)], self.out['cmp.%s.%s.%d.eq' % (U, Wf, g)]
                self.dom.add('cmp.%s.%s.%d' % (U, Wf, g), [lt, eq], [(1, 0), (0, 1), (0, 0)], CODE_EXP)
                self.ranges['cmp.%s.%s.%d.lt' % (U, Wf, g)] = [0, 1]
                self.ranges['cmp.%s.%s.%d.eq' % (U, Wf, g)] = [0, 1]

    # ---------------------------------------------------------------- layer A2
    def build_A2(self):
        L, dom = self.layers[1], self.dom
        for m in self.moduli:
            h = (m - 1) // 2
            nb = (2 * h).bit_length()
            comb = lambda z, m=m: {v: int(v % m == 0) for v in dom.vals(z)}
            wP = {self.col('tp.%d' % m): (1, CODE_EXP)}
            for r in range(-h, h + 1):
                code = r + h
                mism = Lin(0)
                for b in range(nb):
                    x = self.v('xB.%d.%d' % (m, b))
                    mism = mism + ((Lin(1) - x) if (code >> b) & 1 else x)
                w = self.v('xX.%d' % m).scale(r) + self.v('xL.%d' % m)
                L.add(table_units(w, comb(w), wP, dom, kill=mism, tag='tp%d.%d' % (m, r)))
            z = self.v('zs.%d' % m)
            L.add(table_units(z, comb(z), {self.col('ts.%d' % m): (1, CODE_EXP)}, dom, tag='ts%d' % m))
        for U, Wf in CMP:
            lt = lambda g: self.v('cmp.%s.%s.%d.lt' % (U, Wf, g))
            eq = lambda g: self.v('cmp.%s.%s.%d.eq' % (U, Wf, g))
            gt = lambda g: Lin(1) - lt(g) - eq(g)
            kinds = ('LT',) if U != 's0' else ('LT', 'GT', 'EQ')
            for kd in kinds:
                w = {self.col('%s.%s.%s' % (kd, U, Wf)): (1, CODE_EXP)}
                if kd == 'EQ':
                    L.add([and_unit([eq(g) for g in range(5)], w, tag='EQ.%s.%s' % (U, Wf))])
                    continue
                first = lt if kd == 'LT' else gt
                for g in range(5):
                    L.add([and_unit([first(g)] + [eq(k) for k in range(g + 1, 5)], w, tag='%s.%s.%s.%d' % (kd, U, Wf, g))])
        for name, X in (('cutP', 's1'), ('cutE', 'V1'), ('cutR', 'V2')):
            z = self.v('t.%s' % X) + self.v('t.s2')
            L.add(table_units(z, {v: int(v >= NDIG) for v in dom.vals(z)}, {self.col(name): (1, CODE_EXP)}, dom, tag=name))
        for m in self.moduli:
            self.reg_flag('tp.%d' % m)
            self.reg_flag('ts.%d' % m)
        for U, Wf in CMP:
            for kd in (('LT',) if U != 's0' else ('LT', 'GT', 'EQ')):
                self.reg_flag('%s.%s.%s' % (kd, U, Wf))
        for name in ('cutP', 'cutE', 'cutR'):
            self.reg_flag(name)

    # ---------------------------------------------------------------- layer A3: decision and verdict write
    def build_A3(self):
        L = self.layers[2]
        u = {v: self.marks['vectors'][v]['u'] for v in ('YES', 'NO', 'GIVEN')}
        k = int(self.marks['k'])
        wNO = {c: (u['NO'][c], k) for c in range(ac.D) if u['NO'][c]}
        wY = {c: (u['YES'][c] - u['NO'][c], k) for c in range(ac.D) if u['YES'][c] != u['NO'][c]}
        wG = {c: (u['GIVEN'][c] - u['NO'][c], k) for c in range(ac.D) if u['GIVEN'][c] != u['NO'][c]}
        f = {X: self.v('form.%s' % X) for X in FORMS}
        wf, found0 = self.v('wf'), self.v('found.0')
        fresh = Lin(1) - found0
        names_ok = Lin(1)
        for s in range(1, NSLOT):
            names_ok = names_ok - self.v('name.%d' % s) + self.v('found.%d' % s)
        tp = [self.v('tp.%d' % m) for m in self.moduli]
        ts = [self.v('ts.%d' % m) for m in self.moduli]
        no = lambda n: Lin(1) - self.v(n)

        def only(X):
            # the form flag X and no other form flag (a code that is not one-hot gives NO)
            o = Lin(1)
            for Y in FORMS:
                if Y != X:
                    o = o - f[Y]
            return [f[X], o]

        L.add([ac.Unit(Lin(1), Lin(1), wNO, 'NO')])
        L.add([and_unit(only('G') + [wf, fresh], wG, tag='GIVEN')])
        L.add([and_unit(only('P') + [wf, fresh, names_ok, no('cutP')] + tp, wY, tag='YES.P')])
        L.add([and_unit(only('E') + [wf, fresh, names_ok, no('cutE'), no('zB')] + tp, wY, tag='YES.E')])
        L.add([and_unit(only('Dq') + [wf, fresh, names_ok, no('cutE'), self.v('LT.V2.s2')] + tp, wY, tag='YES.Dq')])
        L.add([and_unit(only('Dr') + [wf, fresh, names_ok, no('cutR'), self.v('LT.V1.s2')] + tp, wY, tag='YES.Dr')])
        L.add([and_unit(only('S') + [wf, fresh, names_ok] + ts, wY, tag='YES.S')])
        L.add([and_unit(only('Lt') + [wf, found0, names_ok, self.v('LT.s0.s1')], wY, tag='YES.Lt')])
        L.add([and_unit(only('Gt') + [wf, found0, names_ok, self.v('GT.s0.s1')], wY, tag='YES.Gt')])
        L.add([and_unit(only('Eq') + [wf, found0, names_ok, self.v('EQ.s0.s1')], wY, tag='YES.Eq')])
        # wf guard: W (wf - 1) in every YES and GIVEN unit, W = 16 above the largest sum of the unit's other conditions over
        # ALL 0/1 interface patterns (the names condition alone reaches 14) with the A1 and A2 codes in {0, 1}
        for u in (L.units if GUARD else []):
            if u.tag != 'NO':
                u.gate = u.gate + (wf - 1).scale(WGUARD)

    def build(self):
        self.build_A1()
        self.build_A2()
        self.build_A3()


def unit_json(u, dom, kv):
    g, up, dn = ac.weights_of(u, dom)
    ex = lambda x: [x.numerator, x.denominator]
    return {'tag': u.tag, 'veto_exp': kv,
            'gate': {str(c): ex(v) for c, v in sorted(g.items()) if v},
            'up': {str(c): ex(v) for c, v in sorted(up.items()) if v},
            'down': {str(c): ex(v) for c, v in sorted(dn.items()) if v}}


def build_all(iface, marks, mod):
    P = Program(iface, marks, mod)
    P.build()
    Kv = ac.Fr(iface['Kv_num'], iface['Kv_den'])
    layers, summary = [], {'moduli': P.moduli, 'layers': []}
    for L in P.layers:
        kvs = ac.check_layer(L, P.dom, iface['veto_l1'], Kv)
        units = [unit_json(u, P.dom, kv) for u, kv in zip(L.units, kvs)]
        layers.append({'layer': L.name, 'units': units})
        summary['layers'].append({'layer': L.name, 'units': len(units), 'veto_exp_max': max(kvs), 'veto_exp_min': min(kvs)})
    cols = {'outputs': {k: {'col': c, 'exp': CODE_EXP, 'range': P.ranges.get(k)} for k, c in P.out.items()},
            'inputs': iface['inputs']}
    summary['code_columns'] = len(P.out)
    return P, layers, cols, summary


def main():
    global GUARD
    iface_path, marks_path, mod_path, out = sys.argv[1:5]
    if len(sys.argv) > 5 and sys.argv[5] == '--no-wf-guard':
        GUARD = False
    iface = json.load(open(iface_path))
    marks = json.load(open(marks_path))
    mod = json.load(open(mod_path))
    P, layers, cols, summary = build_all(iface, marks, mod)
    os.makedirs(out, exist_ok=True)
    json.dump({'layers': layers}, open(os.path.join(out, 'arith_layers.json'), 'w'))
    json.dump(cols, open(os.path.join(out, 'arith_columns.json'), 'w'), indent=0)
    json.dump(summary, open(os.path.join(out, 'arith_summary.json'), 'w'), indent=1)
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
