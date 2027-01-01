"""cert_arith.py: whole-table certificates of the arithmetic and decision layers, computed from the layer data alone.

    python3 -I cert_arith.py BUILD_DIR IFACE_JSON MODULI_JSON MARK_VECTORS_JSON OUT_JSON

For every group of units (one table: same argument, same up value) it reads the gate, up and down rows of the stored
layer file and checks, in exact whole numbers:
  1. the argument: every gate row of the group is +-1 times ONE linear form Z of the codes plus a constant (every unit is
     a ramp in Z), and Z is the intended form: for a residue modulo m of field F, the coefficient of bit k of digit j is
     congruent to 2^k 10^j modulo m and nothing else is read; for a length, a zero test or a comparison, the digit weights;
  2. the table: for EVERY value of Z that the input blocks allow (BCD digits taken independently, a superset of what
     occurs), the group writes exactly the intended value g(Z) into its columns and nothing elsewhere, and every SiLU input
     is -128 or below, 0, or 128 k with 1 <= k <= 255; the up rows (selectors) are the intended form flags or signs;
  3. layer A2: for every modulus m, every value of the x_B code and every x_X, x_L, the product test writes exactly
     [ (code - h) x_X + x_L = 0 mod m ] (for the other codes the kill term holds every gate at -128 or below); the sum
     test on its whole range; the order flags over all 3^5 outcomes of the digit groups; the cuts over t in [0, 8]^2;
  4. layer A3: every verdict unit is an AND of distinct conditions (gate 128 iff all hold, 0 or below otherwise), each
     has exactly one form flag (mutually exclusive), and the down rows are exactly 2^42 (u_v - u_NO) and 2^42 u_NO;
  5. every unit: veto exponent with 200 + 2 d B <= 2^kv Kv, no gate entry on the veto support, row sizes within the block
     check's limits (sum |gate| <= 2^83 with the veto part, sum |up| <= 2^83).
Any failed check raises; otherwise ALL CHECKS PASS is written to OUT_JSON."""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import build_arith as BA  # noqa: E402

ANCHORS = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17]
NSLOT = 14


class CertFail(Exception):
    pass


def bal(x, m):
    r = x % m
    return r - m if r > (m - 1) // 2 else r


def silu_k(g):
    """g = gate / 128 (whole): SiLU(128 g) / 128 under the contract"""
    if g <= 0:
        return 0
    if g > 255:
        raise CertFail('ramp value %s > 255' % g)
    return g


def whole(q, what):
    if Fr(q).denominator != 1:
        raise CertFail('%s: %s is not whole' % (what, q))
    return int(q)


class Units:
    def __init__(self, build, iface):
        lay = json.load(open(os.path.join(build, 'arith_layers.json')))['layers']
        cols = json.load(open(os.path.join(build, 'arith_columns.json')))
        self.scale = {int(c): int(e) for c, e in iface['inputs'].values()}
        self.name_of = {int(c): n for n, (c, e) in iface['inputs'].items()}
        for n, d in cols['outputs'].items():
            self.scale[int(d['col'])] = int(d['exp'])
            self.name_of[int(d['col'])] = n
        self.col_of = {n: c for c, n in self.name_of.items()}
        self.layers = []
        for L in lay:
            us = []
            for u in L['units']:
                g = {int(c): Fr(a, b) for c, (a, b) in u['gate'].items()}
                up = {int(c): Fr(a, b) for c, (a, b) in u['up'].items()}
                dn = {int(c): Fr(a, b) for c, (a, b) in u['down'].items()}
                rec = {'tag': u['tag'], 'kv': u['veto_exp'], 'gate': g, 'up': up, 'down': dn}
                rec['gf'] = self.form(g, 128, u['tag'])
                rec['uf'] = self.form(up, 1, u['tag'])
                # down entries in whole units of the column's scale per unit of h / 128
                rec['dn'] = {self.name_of.get(c, c): w * 128 / Fr(2) ** self.scale.get(c, 0) for c, w in dn.items()}
                us.append(rec)
            self.layers.append((L['layer'], us))

    def form(self, row, unit, tag):
        """row (column -> weight) as a whole-number linear form of the codes: ({abstract name: coef}, const)"""
        t, const = {}, Fr(0)
        for c, w in row.items():
            if c in ANCHORS:
                const += w * 16 / unit
            else:
                if c not in self.scale:
                    raise CertFail('%s: row reads column %d, which holds no declared code' % (tag, c))
                n = self.name_of[c]
                t[n] = t.get(n, 0) + w * Fr(2) ** (self.scale[c] + 4) / unit
        return {k: whole(v, tag) for k, v in t.items() if v}, whole(const, tag)


def group_of(tag):
    return tag.split(':')[0]


def ramp_sign(f, Z):
    if set(f) != set(Z):
        return None
    for s in (1, -1):
        if all(f[k] == s * Z[k] for k in Z):
            return s
    return None


def table_check(gname, us, Z, values, outs, g_of):
    """every unit is s Z + c; at every value of Z the group writes g_of(name, z) into each output and nothing else"""
    sg = []
    for u in us:
        f, c = u['gf']
        s = ramp_sign(f, Z) if f else 0
        if f and s is None:
            raise CertFail('%s: %s is not a ramp of the group argument' % (gname, u['tag']))
        sg.append((s, c, u['dn']))
    for z in values:
        out = {}
        for s, c, dn in sg:
            h = silu_k(s * z + c)
            if h:
                for n, w in dn.items():
                    out[n] = out.get(n, 0) + w * h
        for n in outs:
            got = out.pop(n, 0)
            if got != g_of(n, z):
                raise CertFail('%s: Z = %s: %s gets %s, intended %s' % (gname, z, n, got, g_of(n, z)))
        if any(v != 0 for v in out.values()):
            raise CertFail('%s: writes outside its columns at Z = %s' % (gname, z))


def digit_values(Z):
    """whole values of Z over independent BCD digits"""
    by = {}
    for k, c in Z.items():
        p = k.split('.')
        if p[0] != 'bit':
            raise CertFail('argument reads a non-digit code %s' % k)
        by.setdefault((p[1], p[2]), {})[int(p[3])] = c
    acc = {0}
    for cs in by.values():
        part = {sum(cs.get(k, 0) * ((d >> k) & 1) for k in range(4)) for d in range(10)}
        acc = {a + b for a in acc for b in part}
    return sorted(acc)


def main():
    build, iface_path, mod_path, marks_path, out = sys.argv[1:6]
    iface = json.load(open(iface_path))
    mod = json.load(open(mod_path))
    marks = json.load(open(marks_path))
    report = certify(build, iface, mod, marks)
    json.dump(report, open(out, 'w'), indent=1)
    print(json.dumps(report, indent=1))


def certify(build, iface, mod, marks):
    U = Units(build, iface)
    moduli = [int(m) for m in mod['moduli']]
    report = {}

    # ---------------------------------------------------------------- layer A1
    def residue_arg(F, m):
        def ok(Z, gname):
            allowed = {'bit.%s.%d.%d' % (F, j, k) for j in range(9) for k in range(4)}
            if not set(Z) <= allowed:
                raise CertFail('%s: argument reads other codes' % gname)
            for j in range(9):
                for k in range(4):
                    if (Z.get('bit.%s.%d.%d' % (F, j, k), 0) - 2 ** k * 10 ** j) % m:
                        raise CertFail('%s: coefficient of bit %d of digit %d is not 2^k 10^j mod %d' % (gname, k, j, m))
        return ok

    def digit_arg(want):
        def ok(Z, gname):
            if Z != {k: v for k, v in want.items() if v}:
                raise CertFail('%s: argument is not the intended digit sum' % gname)
        return ok

    def spec_A1(gname):
        if gname.startswith('xB'):
            m = int(gname[2:])
            h = (m - 1) // 2
            nb = (2 * h).bit_length()
            return (residue_arg('s2', m), ['xB.%d.%d' % (m, b) for b in range(nb)],
                    lambda n, z, m=m, h=h: ((bal(z, m) + h) >> int(n.split('.')[2])) & 1)
        for pre in ('xX', 'xL', 'zs'):
            if gname.startswith(pre):
                m, F = gname[2:].split('.')
                m = int(m)
                return residue_arg(F, m), ['%s.%d' % (pre, m)], lambda n, z, m=m: bal(z, m)
        if gname.startswith('t.'):
            _, F, j = gname.split('.')
            want = {'bit.%s.%d.%d' % (F, i, k): 2 ** k for i in range(int(j), 9) for k in range(4)}
            return digit_arg(want), ['t.%s' % F], lambda n, z: min(z, 1)
        if gname == 'zB':
            want = {'bit.s2.%d.%d' % (i, k): 2 ** k for i in range(9) for k in range(4)}
            return digit_arg(want), ['zB'], lambda n, z: int(z == 0)
        if gname.startswith('cmp.'):
            _, Uf, Wf, g = gname.split('.')
            g = int(g)
            js = [2 * g, 2 * g + 1] if g < 4 else [8]
            want = {}
            for j in js:
                for k in range(4):
                    want['bit.%s.%d.%d' % (Uf, j, k)] = 10 ** (j - js[0]) * 2 ** k
                    want['bit.%s.%d.%d' % (Wf, j, k)] = -10 ** (j - js[0]) * 2 ** k
            return (digit_arg(want), ['cmp.%s.%s.%d.lt' % (Uf, Wf, g), 'cmp.%s.%s.%d.eq' % (Uf, Wf, g)],
                    lambda n, z: int(z < 0) if n.endswith('.lt') else int(z == 0))
        raise CertFail('unknown group %s' % gname)

    _, units1 = U.layers[0]
    n_guard = 0
    for u in units1:
        f, c = u['gf']
        k = f.get('wf', 0)
        # wf = 0: the largest gate over EVERY 0/1 pattern of the other codes (not only the certified domain) must be <= -1
        if c + sum(max(0, v) for n, v in f.items() if n != 'wf') > -1:
            raise CertFail('%s: not held off by wf = 0 on every 0/1 pattern' % u['tag'])
        if k:
            n_guard += 1
        # the tables are checked at wf = 1, where the guard term K (wf - 1) vanishes
        u['gf'] = ({n: v for n, v in f.items() if n != 'wf'}, c + k)
    groups = {}
    for u in units1:
        groups.setdefault(group_of(u['tag']), []).append(u)
    sel = {}
    for gname, us in groups.items():
        arg_ok, outs, g_of = spec_A1(gname)
        ramps = [u for u in us if u['gf'][0]]
        s0 = 1 if ramps[0]['tag'].split(':')[1].startswith('r') else -1
        Z = {k: v * s0 for k, v in ramps[0]['gf'][0].items()}
        arg_ok(Z, gname)
        ufs = {json.dumps([sorted(u['uf'][0].items()), u['uf'][1]]) for u in us}
        if len(ufs) != 1:
            raise CertFail('%s: different up rows in one table' % gname)
        sel[gname] = us[0]['uf']
        table_check(gname, us, Z, digit_values(Z), outs, g_of)
    for m in moduli:
        expect = {'xX%d.s1' % m: ({'form.P': 1}, 0), 'xX%d.V1' % m: ({'form.E': 1, 'form.Dq': 1}, 0),
                  'xX%d.V2' % m: ({'form.Dr': 1}, 0),
                  'xL%d.s1' % m: ({'form.E': -1, 'form.Dq': -1, 'form.Dr': -1}, 0),
                  'xL%d.V1' % m: ({'form.Dr': 1, 'form.P': -1}, 0), 'xL%d.V2' % m: ({'form.Dq': 1}, 0),
                  'zs%d.V1' % m: ({}, -1), 'zs%d.s1' % m: ({'name.1': 1, 'number.1': 1}, 0), 'xB%d' % m: ({}, 1)}
        for s in range(2, NSLOT):
            expect['zs%d.s%d' % (m, s)] = ({'name.%d' % s: 1, 'number.%d' % s: 1, 'minus.%d' % s: -2}, 0)
        for g, want in expect.items():
            if sel.get(g) != want:
                raise CertFail('%s: selector %s, intended %s' % (g, sel.get(g), want))
    for gname, f in sel.items():
        if gname.startswith(('t.', 'zB', 'cmp')) and f != ({}, 1):
            raise CertFail('%s: up row is not the constant 1' % gname)
    report['A1'] = {'tables': len(groups), 'units': len(units1), 'wf_guarded_units': n_guard,
                    'what': 'every table at every value of its argument; arguments and selectors as intended; with '
                            'wf = 0 every unit is at or below -128 on every 0/1 pattern of the other codes'}

    # ---------------------------------------------------------------- layer A2
    _, units2 = U.layers[1]
    groups2 = {}
    for u in units2:
        groups2.setdefault(group_of(u['tag']), []).append(u)
    for gname, us in groups2.items():
        if any(u['uf'] != ({}, 1) for u in us):
            raise CertFail('%s: up row is not the constant 1' % gname)
    need = ['tp%d.%d' % (m, r) for m in moduli for r in range(-((m - 1) // 2), (m - 1) // 2 + 1)]
    need += ['ts%d' % m for m in moduli] + ['cutP', 'cutE', 'cutR']
    missing = [g for g in need if g not in groups2]
    if missing:
        raise CertFail('layer A2 lacks the tables %s' % missing[:5])
    n_tp = 0
    for m in moduli:
        h = (m - 1) // 2
        nb = (2 * h).bit_length()
        outn = 'tp.%d' % m
        for r in range(-h, h + 1):
            us = groups2['tp%d.%d' % (m, r)]
            Zw = {'xX.%d' % m: r, 'xL.%d' % m: 1} if r else {'xL.%d' % m: 1}
            pre = []
            for u in us:
                f, c = u['gf']
                arg = {k: v for k, v in f.items() if not k.startswith('xB.')}
                kil = {k: v for k, v in f.items() if k.startswith('xB.')}
                s = ramp_sign(arg, Zw) if arg else 0
                if arg and s is None:
                    raise CertFail('tp%d.%d: argument is not r x_X + x_L' % (m, r))
                if set(u['dn']) != {outn}:
                    raise CertFail('tp%d.%d: writes outside tp.%d' % (m, r, m))
                pre.append((s, c, kil, u['dn'][outn]))
            wvals = sorted({r * a + b for a in range(-h, h + 1) for b in range(-2 * h, 2 * h + 1)})
            for code in range(0, 2 * h + 1):
                bits = {'xB.%d.%d' % (m, b): (code >> b) & 1 for b in range(nb)}
                kv = [sum(v * bits[k] for k, v in kil.items()) for _, _, kil, _ in pre]
                if code == r + h:
                    for w in wvals:
                        tot = sum(d * silu_k(s * w + c + k) for (s, c, _, d), k in zip(pre, kv))
                        if tot != int(w % m == 0):
                            raise CertFail('tp%d.%d: w = %d gives %s' % (m, r, w, tot))
                else:
                    for (s, c, _, d), k in zip(pre, kv):
                        top = max(s * w + c for w in wvals) if s else c
                        if top + k > 0:
                            raise CertFail('tp%d.%d: unit not held off at code %d' % (m, r, code))
            n_tp += 1
        # sum test
        us = groups2['ts%d' % m]
        for z in range(-NSLOT * h, NSLOT * h + 1):
            tot = 0
            for u in us:
                f, c = u['gf']
                if set(f) - {'zs.%d' % m} or set(u['dn']) != {'ts.%d' % m}:
                    raise CertFail('ts%d reads or writes other codes' % m)
                tot += u['dn']['ts.%d' % m] * silu_k(f.get('zs.%d' % m, 0) * z + c)
            if tot != int(z % m == 0):
                raise CertFail('ts%d at %d' % (m, z))
    for Uf, Wf in BA.CMP:
        for kd in (('LT',) if Uf != 's0' else ('LT', 'GT', 'EQ')):
            outn = '%s.%s.%s' % (kd, Uf, Wf)
            us = [u for u in units2 if group_of(u['tag']).startswith(outn)]
            for asg in itertools.product(('lt', 'eq', 'gt'), repeat=5):
                vals = {}
                for g, a in enumerate(asg):
                    vals['cmp.%s.%s.%d.lt' % (Uf, Wf, g)] = int(a == 'lt')
                    vals['cmp.%s.%s.%d.eq' % (Uf, Wf, g)] = int(a == 'eq')
                tot = 0
                for u in us:
                    f, c = u['gf']
                    tot += u['dn'].get(outn, 0) * silu_k(c + sum(v * vals[k] for k, v in f.items()))
                top = next((a for a in reversed(asg) if a != 'eq'), 'eq')
                if tot != int(top == kd.lower()):
                    raise CertFail('%s at %s' % (outn, asg))
    for name, X in (('cutP', 's1'), ('cutE', 'V1'), ('cutR', 'V2')):
        for tx in range(9):
            for tb in range(9):
                vals = {'t.%s' % X: tx, 't.s2': tb}
                tot = sum(u['dn'].get(name, 0) * silu_k(u['gf'][1] + sum(v * vals[k] for k, v in u['gf'][0].items()))
                          for u in groups2[name])
                if tot != int(tx + tb >= 9):
                    raise CertFail('%s at %d %d' % (name, tx, tb))
    report['A2'] = {'product_test_groups': n_tp, 'units': len(units2),
                    'what': 'product test at every (code of x_B, x_X, x_L); sum test on [-14h, 14h]; order flags over '
                            'all 3^5 group outcomes; cuts over t in [0, 8]^2'}

    # ---------------------------------------------------------------- layer A3
    _, units3 = U.layers[2]
    u = {v: marks['vectors'][v]['u'] for v in ('YES', 'NO', 'GIVEN')}
    k = int(marks['k'])
    forms_seen = []
    guard_max = None
    for un in units3:
        f, c = un['gf']
        if un['uf'] != ({}, 1):
            raise CertFail('%s: up is not the constant 1' % un['tag'])
        if un['tag'] == 'NO':
            if f or c != 1:
                raise CertFail('NO: gate is not the constant 128')
            want = {cc: Fr(u['NO'][cc]) * Fr(2) ** (k - 7) for cc in range(len(u['NO'])) if u['NO'][cc]}
        else:
            v = 'GIVEN' if un['tag'] == 'GIVEN' else 'YES'
            want = {cc: Fr(u[v][cc] - u['NO'][cc]) * Fr(2) ** (k - 7) for cc in range(len(u['NO']))
                    if u[v][cc] != u['NO'][cc]}
            fm = [kk for kk, vv in f.items() if kk.startswith('form.') and vv > 0]
            others = [kk for kk, vv in f.items() if kk.startswith('form.') and vv < 0]
            if len(fm) != 1 or f[fm[0]] != 1 or len(others) != len(BA.FORMS) - 1:
                raise CertFail('%s: not one form flag with every other form flag against it' % un['tag'])
            forms_seen.append(fm[0])
            if any(abs(vv) != 1 for kk, vv in f.items() if kk != 'wf') or f.get('wf') != 1 + BA.WGUARD:
                raise CertFail('%s: a condition weight is not +-1 (wf: 1 + W)' % un['tag'])
            # wf = 0: every interface code any 0/1 value, every A1/A2 code (flags) in {0, 1}: gate <= -1
            off = c + sum(max(0, vv) for kk, vv in f.items() if kk != 'wf')
            if off > -1:
                raise CertFail('%s: wf = 0 does not hold it off on every 0/1 pattern (max %s)' % (un['tag'], off))
            guard_max = off if guard_max is None else max(guard_max, off)
            # maximum over the codes: flags in {0, 1}; a pair (name.s, found.s) is one of (0,0), (1,0), (1,1)
            mx = c
            done = set()
            for kk, vv in f.items():
                if kk in done:
                    continue
                if kk.startswith(('name.', 'found.')):
                    s = kk.split('.')[1]
                    a, b = f.get('name.' + s, 0), f.get('found.' + s, 0)
                    mx += max(0, a, a + b)
                    done |= {'name.' + s, 'found.' + s}
                else:
                    mx += max(0, vv)
            if mx != 1:
                raise CertFail('%s: AND gate maximum %s, not 1' % (un['tag'], mx))
        if un['down'] != want:
            raise CertFail('%s: down row is not the intended mark vector (difference)' % un['tag'])
    if len(set(forms_seen)) != len(forms_seen):
        raise CertFail('two verdict units share a form flag')
    report['A3'] = {'units': len(units3), 'forms': sorted(forms_seen), 'W': BA.WGUARD,
                    'largest_gate_at_wf0': guard_max,
                    'what': 'AND gates (maximum 1 at wf = 1 on the certified domain, every other value <= 0), one form '
                            'flag each, down rows exact; with wf = 0 every YES/GIVEN unit is <= -1 (gate <= -128) on '
                            'every 0/1 pattern of the interface codes with the A1/A2 codes in {0, 1}'}

    # ---------------------------------------------------------------- every unit: veto, sizes
    veto_sup = set(int(x) for x in iface['veto_support'])
    Kv = Fr(iface['Kv_num'], iface['Kv_den'])
    worst = 0
    for _, us in U.layers:
        for un in us:
            if set(un['gate']) & veto_sup:
                raise CertFail('%s: gate entry on the veto support' % un['tag'])
            B = sum(abs(w) for w in un['gate'].values())
            if not Fr(200) + 2 * 2560 * B <= Fr(2) ** un['kv'] * Kv:
                raise CertFail('%s: veto exponent too small' % un['tag'])
            if Fr(2) ** un['kv'] * iface['veto_l1'] + B > Fr(2) ** 83 or sum(abs(w) for w in un['up'].values()) > Fr(2) ** 83:
                raise CertFail('%s: row size' % un['tag'])
            worst = max(worst, un['kv'])
    report['veto'] = {'max_veto_exp': worst, 'Kv': float(Kv)}
    report['result'] = 'ALL CHECKS PASS'
    return report


if __name__ == '__main__':
    main()
