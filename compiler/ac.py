"""ac.py: exact SwiGLU units at the MARK of the true-marks file (Qwen3-4B), in the manner of the joint paper's gate template
(compiler_4b/gates.py, TEMPLATES.md section 2), with three additions used by the arithmetic layers:
  * two-sided tables: ramps max(z - x, 0) right of a split point and max(x - z, 0) left of it, so an evaluated integer may
    take up to 511 values while every ramp stays at most 255 (gates 128 k with k <= 255 are bf16 numbers);
  * up values that are flags or signs (whole numbers in {-1, 0, 1}), so one table serves a field only for the forms or the
    sign that select it (the product 128 k u keeps at most 8 significant bits);
  * kill terms: a gate gets -K (1 - f) for a flag f, so a whole table is off unless f = 1.

Exactness of one unit at the MARK (every value the unit can see is enumerated, conservatively, from the input blocks):
  gate  = 128 g with g a whole number: silu is exactly 0 for g <= 0 (silu_neg, silu_zero) and exactly 128 g for g >= 1
          (silu_pos), when 128 g is a bf16 number (at most 8 significant bits of g);
  up    = u, a whole number with at most 8 significant bits;
  h     = silu(gate) * up = 128 g u must be a bf16 number (mul_ok): at most 8 significant bits of g u;
  rows  = sums of products that are whole multiples of one power of two, at most 2^24 of them (lin_exact24);
  down  = sum over units of (a 2^e / 128) h into a code column: whole multiples of 2^e, at most 2^24 units (lin_exact24).
The MARK row is 1.0 at the ten anchors and 0 elsewhere; an anchor normalises to exactly 16 and a code z 2^e to exactly
z 2^(e + 4) (rms_tight, given the energy bound checked by the builder and the simulator)."""
from fractions import Fraction as Fr
import itertools
import math

D = 2560
F_UNITS = 9728
ANCHORS = [1, 3, 6, 8, 9, 10, 11, 13, 15, 17]
ANCHOR = 1                 # the anchor that carries the constants of gate and up rows
ANCHOR_NORM = 16
NORM_SHIFT = 4
CODE_EXP = -14
MAXK = 255                 # 128 k is a bf16 number for every whole k with 0 <= k <= 255


class Refused(Exception):
    pass


def sigbits(n):
    n = abs(int(n))
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    return n.bit_length()


def bf16_exact(q):
    """q (Fraction) is 0 or a normal bf16 number"""
    q = Fr(q)
    if q == 0:
        return True
    a = abs(q)
    num, den = a.numerator, a.denominator
    if den & (den - 1):
        return False
    e = num.bit_length() - 1 - (den.bit_length() - 1)
    if e < -126 or e > 127:
        return False
    return sigbits(num) <= 8


def split8(n):
    """whole number -> parts with at most 8 significant bits each, adding up to it"""
    n = int(n)
    parts = []
    while n:
        s = -1 if n < 0 else 1
        a = abs(n)
        hb = a.bit_length()
        top = (a >> max(0, hb - 8)) << max(0, hb - 8)
        parts.append(s * top)
        n -= s * top
    return parts


# ------------------------------------------------------------------------------------------------ input blocks
class Dom:
    """The codes at the MARK, as independent blocks. A block is a set of columns with the list of joint assignments it can
    take (whole numbers z; the column holds z * 2^exp). Treating blocks as independent gives a superset of what occurs, so
    every check over it is conservative."""

    def __init__(self):
        self.blocks = {}           # name -> (cols, assigns)
        self.col_block = {}        # col -> name
        self.exp = {}              # col -> exponent of its scale

    def add(self, name, cols, assigns, exp):
        cols = list(cols)
        for c in cols:
            if c in self.col_block:
                raise Refused('column %s is in two blocks (%s, %s)' % (c, self.col_block[c], name))
            self.col_block[c] = name
            self.exp[c] = exp if not isinstance(exp, dict) else exp[c]
        assigns = sorted(set(tuple(int(v) for v in a) for a in assigns))
        for a in assigns:
            assert len(a) == len(cols)
        self.blocks[name] = (cols, assigns)

    def add_int(self, name, col, vals, exp=CODE_EXP):
        self.add(name, [col], [(v,) for v in vals], exp)

    def add_flag(self, name, col, exp=CODE_EXP):
        self.add_int(name, col, (0, 1), exp)

    def add_onehot(self, name, cols, exp=CODE_EXP, allow_none=True):
        n = len(cols)
        a = [tuple(1 if i == k else 0 for i in range(n)) for k in range(n)]
        if allow_none:
            a.append(tuple([0] * n))
        self.add(name, cols, a, exp)

    def vals(self, lin):
        """the set of values lin can take (sumset over the blocks it touches)"""
        by_block = {}
        for c, k in lin.terms.items():
            if c not in self.col_block:
                raise Refused('column %s is read but belongs to no input block' % c)
            by_block.setdefault(self.col_block[c], {})[c] = k
        acc = {lin.const}
        for b, ks in by_block.items():
            cols, assigns = self.blocks[b]
            idx = [(cols.index(c), k) for c, k in ks.items()]
            part = {sum(k * a[i] for i, k in idx) for a in assigns}
            acc = {x + y for x in acc for y in part}
            if len(acc) > 200000:
                raise Refused('value set too large')
        return {int(x) if Fr(x).denominator == 1 else Fr(x) for x in acc}

    def max_abs_terms(self, lin):
        """max over the domain of |const| + sum |coef * z| (the size of the row's products, in units)"""
        tot = abs(lin.const)
        for c, k in lin.terms.items():
            cols, assigns = self.blocks[self.col_block[c]]
            i = cols.index(c)
            tot += abs(k) * max(abs(a[i]) for a in assigns)
        return tot


class Lin:
    """const + sum coef * z_col, coefficients whole numbers (Fractions allowed but checked)"""

    def __init__(self, const=0, terms=None):
        self.const = Fr(const)
        self.terms = {c: Fr(k) for c, k in (terms or {}).items() if k != 0}

    def __add__(self, o):
        if not isinstance(o, Lin):
            o = Lin(o)
        t = dict(self.terms)
        for c, k in o.terms.items():
            t[c] = t.get(c, 0) + k
        return Lin(self.const + o.const, t)

    __radd__ = __add__

    def __neg__(self):
        return self.scale(-1)

    def __sub__(self, o):
        if not isinstance(o, Lin):
            o = Lin(o)
        return self + (-o)

    def __rsub__(self, o):
        return Lin(o) - self

    def scale(self, a):
        return Lin(self.const * a, {c: k * a for c, k in self.terms.items()})

    def is_zero(self):
        return self.const == 0 and not self.terms

    def whole(self):
        return self.const.denominator == 1 and all(k.denominator == 1 for k in self.terms.values())


def var(col):
    return Lin(0, {col: 1})


# ------------------------------------------------------------------------------------------------ units
class Unit:
    __slots__ = ('gate', 'up', 'down', 'tag')

    def __init__(self, gate, up, down, tag):
        self.gate, self.up, self.down, self.tag = gate, up, dict(down), tag   # down: {col: (a, exp)} writes a g u 2^exp


class Layer:
    def __init__(self, name):
        self.name = name
        self.units = []

    def add(self, units):
        self.units.extend(units)
        return units


def _filled(zv, g, tag):
    lo, hi = min(zv), max(zv)
    if hi - lo > 2 * MAXK:
        raise Refused('%s: z takes %d..%d (more than 511 values)' % (tag, lo, hi))
    missing = [v for v in zv if v not in g]
    if missing:
        raise Refused('%s: table misses values %s' % (tag, missing[:5]))
    gh, last = {}, None          # unreachable integers hold the last value (keeps second differences sparse)
    for v in range(lo, hi + 1):
        if v in g:
            last = g[v]
        gh[v] = last
    return gh


def multi_table_units(z, tables, dom, up=None, tag='', kill=None, K=None, split='auto'):
    """Units that write, for every entry col -> (g, a, exp) of `tables`, a * g(z) * u * 2^exp into col, with ONE set of ramps
    shared by all tables (each unit's down row carries every table's second difference at its ramp).
    z: an integer Lin; g: dict value -> whole number on every value z can take; u = up (a Lin with values in {-1, 0, 1}) or 1.
    kill: a Lin with whole values >= 0; the units are off unless it is 0 (the gate gets -K kill, K = 256 by default).
    Ramps right of the split point s are max(z - x, 0), left of it max(x - z, 0); every ramp value stays <= 255."""
    zv = dom.vals(z)
    lo, hi = min(zv), max(zv)
    filled = {c: (_filled(zv, g, tag), a, e) for c, (g, a, e) in tables.items()}
    if split == 'auto':
        s = lo if hi - lo <= MAXK else max(lo, hi - MAXK)
    else:
        s = split
    if hi - s > MAXK or s - lo > MAXK:
        raise Refused('%s: split %d leaves a ramp longer than 255 (z in %d..%d)' % (tag, s, lo, hi))
    if up is None:
        up = Lin(1)
    killterm = Lin(0)
    if kill is not None:
        killterm = kill.scale(-(K if K is not None else MAXK + 1))

    def coef(gh, x, side):
        if side == 'c':
            return gh[s]
        if side == 'r':
            return gh[x + 1] - gh[x] if x == s else gh[x + 1] - 2 * gh[x] + gh[x - 1]
        return gh[x - 1] - gh[x] if x == s else gh[x - 1] - 2 * gh[x] + gh[x + 1]

    units = []

    def mk(gl, x, side, t):
        parts = {}
        for c, (gh, a, e) in filled.items():
            v = coef(gh, x, side)
            if v:
                parts[c] = (split8(a * v), e)
        if not parts:
            return
        n = max(len(p) for p, _ in parts.values())
        for i in range(n):             # coefficients with more than 8 significant bits are spread over copies of the unit
            down = {c: (p[i], e) for c, (p, e) in parts.items() if i < len(p)}
            units.append(Unit(gl + killterm, up, down, t if n == 1 else '%s.%d' % (t, i)))

    mk(Lin(1), None, 'c', tag + ':c')
    for x in range(s, hi):
        mk(z - x, x, 'r', tag + ':r%d' % x)
    for x in range(s, lo, -1):
        mk(Lin(x) - z, x, 'l', tag + ':l%d' % x)
    return units


def table_units(z, g, write, dom, up=None, tag='', kill=None, K=None, split='auto'):
    """one table g written into every column of write ({col: (a, exp)})"""
    return multi_table_units(z, {c: (g, a, e) for c, (a, e) in write.items()}, dom, up=up, tag=tag, kill=kill, K=K,
                             split=split)


def onehot_units(z, cls, cols, dom, exp=CODE_EXP, tag='', kill=None, K=None):
    """[cls(z) = k] * 2^exp into cols[k] for every class k that has a column, from one set of shared ramps"""
    zv = dom.vals(z)
    tables = {cols[k]: ({v: (1 if cls(v) == k else 0) for v in zv}, 1, exp) for k in cols}
    return multi_table_units(z, tables, dom, tag=tag, kill=kill, K=K)


def and_unit(conds, write, tag='', up=None):
    """One unit that is on (gate exactly 128) iff every condition is 1; each condition is a Lin that is 1 when it holds and a
    whole number <= 0 otherwise. write: {col: (a, exp)} gets a * 2^exp when on (times the up value)."""
    g = Lin(1 - len(conds))
    for c in conds:
        g = g + c
    return Unit(g, up if up is not None else Lin(1), write, tag)


# ------------------------------------------------------------------------------------------------ certificate of a layer
def check_layer(layer, dom, veto_l1, Kv, d=D):
    """Checks every unit of the layer over the domain (conservative) and returns per-unit veto exponents and a summary.
    veto_l1: sum |v_c| of the veto (for the size bound of a gate row)."""
    kvs = []
    col_sum = {}
    for u in layer.units:
        if not (u.gate.whole() and u.up.whole()):
            raise Refused('%s: coefficients not whole' % u.tag)
        G = dom.vals(u.gate)
        U = dom.vals(u.up)
        for uu in U:
            if sigbits(uu) > 8:
                raise Refused('%s: up value %s has more than 8 significant bits' % (u.tag, uu))
        gmax = 0
        for g in G:
            if g >= 1:
                if sigbits(g) > 8:
                    raise Refused('%s: gate 128*%s is not a bf16 number' % (u.tag, g))
                for uu in U:
                    if sigbits(g * uu) > 8:
                        raise Refused('%s: product 128*%s*%s has more than 8 significant bits' % (u.tag, g, uu))
                gmax = max(gmax, g)
        # row sizes (lin_exact24): gate products are 128 * whole numbers, up products whole numbers
        if dom.max_abs_terms(u.gate) > 2 ** 24 or dom.max_abs_terms(u.up) > 2 ** 24:
            raise Refused('%s: a row exceeds 2^24 units' % u.tag)
        hmax = gmax * max(abs(x) for x in U) if gmax else 0
        for c, (a, e) in u.down.items():
            if sigbits(a) > 8:
                raise Refused('%s: down coefficient %s has more than 8 significant bits' % (u.tag, a))
            col_sum.setdefault((c, e), 0)
            col_sum[(c, e)] += abs(a) * hmax
        # veto exponent: 200 + 2 d B <= 2^k Kv, B = sum of the designed gate weights' sizes
        B = sum(abs(k) * 128 / Fr(2) ** (dom.exp[c] + NORM_SHIFT) for c, k in u.gate.terms.items())
        B += abs(u.gate.const) * 128 / ANCHOR_NORM
        k = 0
        while Fr(200) + 2 * d * B > Fr(2) ** k * Kv:
            k += 1
        kvs.append(k)
    exps = {}
    for (c, e), s in col_sum.items():
        exps.setdefault(c, set()).add(e)
        if s > 2 ** 24:
            raise Refused('column %s: the down sum can reach %s units (> 2^24)' % (c, s))
    for c, es in exps.items():
        if len(es) > 1:
            raise Refused('column %s written at two scales' % c)
    return kvs


def spread_const(row, value, anchors=ANCHORS):
    """put a constant (value = sum of entries times 16) onto the anchors, at most 8 significant bits per anchor entry"""
    q = Fr(value) / ANCHOR_NORM
    if q == 0:
        return
    num, den = q.numerator, q.denominator
    parts = split8(num)
    if len(parts) > len(anchors):
        raise Refused('constant %s needs %d anchors' % (value, len(parts)))
    for a, p in zip(anchors, parts):
        row[a] = row.get(a, 0) + Fr(p, den)


def weights_of(u, dom):
    """actual row entries (Fractions) of a unit: gate, up, down"""
    gate, up, down = {}, {}, {}
    for c, k in u.gate.terms.items():
        gate[c] = gate.get(c, 0) + k * 128 / Fr(2) ** (dom.exp[c] + NORM_SHIFT)
    spread_const(gate, u.gate.const * 128)
    for c, k in u.up.terms.items():
        up[c] = up.get(c, 0) + k / Fr(2) ** (dom.exp[c] + NORM_SHIFT)
    spread_const(up, u.up.const)
    for c, (a, e) in u.down.items():
        down[c] = down.get(c, 0) + Fr(a) * Fr(2) ** e / 128
    for nm, row in (('gate', gate), ('up', up), ('down', down)):
        for c, v in row.items():
            if not bf16_exact(v):
                raise Refused('%s: %s entry %s at column %s is not a bf16 number' % (u.tag, nm, v, c))
    return gate, up, down
