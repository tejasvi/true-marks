"""Builds the added layers 1..11 of the look-up (phase A: reading, the parse as far as names and the record need, the two slot
layers, the record copy, the look-up), as sparse layer files that the simulator and the GPU harness read.

Layer file (JSON): "index", "name"; "qn", "kn" (128 bf16 bit patterns each); "q", "k", "v": rows [row, [[col, bits], ...]];
"q_veto", "k_veto": [row, kind, e] (the row also carries 2^e times the veto of that kind: "full" = the certified veto of the
joint paper, "v40" = sparse_veto_40.json); "o": [out_col, [[in_dim, bits], ...]]; "units": [gate, veto_kind, kv, up, down] with
gate / up / down lists of [col, bits] (down: [out_col, bits]); a unit with a veto carries 2^kv times that veto in its gate row.
kv is the least k with 200 + 2 d B <= 2^k K, B the SUM of the sizes of the gate row's entries (the block check's veto clause,
Cert.gateOK) and K the veto's margin (Kn/2 for the full veto, 11,610.7 for v40); checked exactly with fractions.
Rows of q are head * 128 + dim (32 heads), rows of k and v are group * 128 + dim (8 groups; head h uses group h // 4).
Every weight is a bf16 number; the input norm and the norm before the MLP have weight 1.

The designs, layer by layer, and every exactness argument: the paper's section on the layers. Codes are z 2^-14 at the MARK
(normalised z 2^-10), the record payload 2^-6 (normalised 1/4). An AND unit over code terms has the gate
256 (sum of terms) + 128 - 256 N (code weight 2^18, constant through an anchor), exactly 128 when every term holds and at most
-128 otherwise; its up reads the anchor (2^-11 x 16 = 2^-7), so its output is exactly 1 and its down rows write the codes.

  python3 -I build_layers.py MODEL_DIR READ_LAYER_JSON DESIGN_DIR OUT_DIR
"""
import json
import math
import os
import struct
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gates_lib as G              # noqa: E402
import lookup_leads as LLD         # noqa: E402
import record_units_yes as RU      # noqa: E402

TWO = Fr(2)
D, HD, NH, NG, FFN = 2560, 128, 32, 8, 9728
K_FULL = Fr(249866, 10)            # Kn / 2, the verdict margin agreed with check_row.py
K_V40 = Fr(116107, 10)             # v40's margin over every ordinary row with the bf16 rounding bound
A1 = 1                             # anchor column read for constants and ups
CSTAR = 966                        # a veto column whose normalised entry at YES/GIVEN is exactly 2 (pinned)
SP, EQ, PL, MI, TI, DV, FD, MO, LT, GT, CM, BR = range(12)
SIGN_ID = {' =': EQ, ' +': PL, ' -': MI, ' *': TI, ' /': DV, ' //': FD, ' %': MO, ' <': LT, ' >': GT, ',': CM}
OPS = (PL, MI, TI, DV, FD, MO)


def bf16_bits(x):
    x = Fr(x)
    if x == 0:
        return 0
    assert LLD.is_bf16(x), x
    f = float(x)
    b = struct.unpack('<I', struct.pack('<f', f))[0]
    assert b & 0xFFFF == 0
    return b >> 16


def bits_val(b):
    return Fr(struct.unpack('<f', struct.pack('<I', int(b) << 16))[0])


def pow2(e):
    return TWO ** e


def least_kv(B, K):
    """the least integer k with 200 + 2 d B <= 2^k K (exact), B the sum of the sizes of a gate row"""
    need = 200 + 2 * D * Fr(B)
    k = math.ceil(math.log2(float(need / K)))
    while pow2(k) * K < need:
        k += 1
    while pow2(k - 1) * K >= need:
        k -= 1
    assert pow2(k) * K >= need > pow2(k - 1) * K
    return k


class Layer:
    def __init__(self, index, name):
        self.index, self.name = index, name
        self.q, self.k, self.v, self.o = {}, {}, {}, {}
        self.qveto, self.kveto = {}, {}
        self.qn = [Fr(1)] * HD
        self.kn = [Fr(1)] * HD
        self.units = []

    def unit(self, gate, up, down, veto='full'):
        assert len(self.units) < FFN
        self.units.append((dict(gate), veto, dict(up), dict(down)))

    def to_json(self):
        units = []
        for gate, veto, up, down in self.units:
            kv = None
            if veto:
                B = sum((abs(w) for w in gate.values()), Fr(0))
                K = K_FULL if veto == 'full' else K_V40
                kv = least_kv(B, K)
            units.append([[[c, bf16_bits(w)] for c, w in sorted(gate.items()) if w != 0], veto, kv,
                          [[c, bf16_bits(w)] for c, w in sorted(up.items()) if w != 0],
                          [[c, bf16_bits(w)] for c, w in sorted(down.items()) if w != 0]])

        def rows(m):
            return [[r, [[c, bf16_bits(w)] for c, w in sorted(cs.items()) if w != 0]] for r, cs in sorted(m.items())]
        return {'index': self.index, 'name': self.name, 'qn': [bf16_bits(x) for x in self.qn],
                'kn': [bf16_bits(x) for x in self.kn], 'q': rows(self.q), 'k': rows(self.k), 'v': rows(self.v),
                'q_veto': [[r, kd, e] for r, (kd, e) in sorted(self.qveto.items())],
                'k_veto': [[r, kd, e] for r, (kd, e) in sorted(self.kveto.items())],
                'o': rows(self.o), 'units': units}


def and_unit(L, terms, n_on, down, const_extra=Fr(0), veto='full'):
    """an AND unit: terms {col: integer coefficient} over codes normalised to 2^-10; the satisfied sum is n_on"""
    gate = {c: Fr(t) * pow2(18) for c, t in terms.items() if t}
    const = Fr(128) - 256 * Fr(n_on) + const_extra
    parts = RU.bf16_parts(const / 16, Fr(1, 2 ** 20)) if const else []
    anchors = [1, 3, 6]
    for a, p in zip(anchors, parts):
        gate[a] = gate.get(a, Fr(0)) + p
    L.unit(gate, {A1: pow2(-11)}, down, veto)


def erase_unit(L, col, scale_in):
    """erase a column at the MARK: it holds c (normalised 16 c when c has at most 8 significant bits); scale_in is unused
    (kept for clarity: the unit reads the column with 2^-11 and writes minus its output)"""
    L.unit({A1: Fr(8)}, {col: pow2(-11)}, {col: Fr(-1)})


class Cond:
    """the terms of an AND unit: a list of conditions, each a linear form of codes (normalised 2^-10, coefficient 1 = one code)
    plus a constant, whose value is 1 (or n, for n terms that must all hold) when it holds and smaller otherwise"""

    def __init__(self):
        self.t, self.n, self.c = {}, 0, 0

    def add(self, terms, n=1, c=0):
        for col, w in terms.items():
            self.t[col] = self.t.get(col, 0) + w
        self.n += n
        self.c += c
        return self

    def copy(self):
        x = Cond()
        x.t, x.n, x.c = dict(self.t), self.n, self.c
        return x

    def unit(self, L, down, veto='full'):
        and_unit(L, self.t, self.n, down, const_extra=Fr(256) * self.c, veto=veto)


def cond_gate(cd):
    gate = {c: Fr(t) * pow2(18) for c, t in cd.t.items() if t}
    const = Fr(128) - 256 * Fr(cd.n) + Fr(256) * cd.c
    parts = RU.bf16_parts(const / 16, Fr(1, 2 ** 20)) if const else []
    for a, p in zip([1, 3, 6], parts):
        gate[a] = gate.get(a, Fr(0)) + p
    return gate


def cond_erase(L, cd, col, veto='full'):
    """erase column col at the MARK when the condition cd holds (gate exactly 128), keep it otherwise (gate <= -128)"""
    L.unit(cond_gate(cd), {col: pow2(-11)}, {col: Fr(-1)}, veto)


def thr_pair(L, terms, cnum, dest, val=None, veto='full'):
    """a clipped pair: writes val (default 2^-14) to dest exactly when sum_c terms[c] z_c >= cnum (codes z_c at 2^-14), else 0;
    the gate 512 (S - cnum + 1) - 128 is >= 384 or <= -128, a bf16 number for |S - cnum| <= 62"""
    val = pow2(-14) if val is None else val
    gate = {col: Fr(t) * pow2(19) for col, t in terms.items() if t}
    for shift, sgn in ((0, 1), (256, -1)):
        g2 = dict(gate)
        const = Fr(-512 * (cnum - 1) - 128 - shift)
        for a, pp in zip([1, 3, 6], RU.bf16_parts(const / 16, Fr(1, 2 ** 20))):
            g2[a] = g2.get(a, Fr(0)) + pp
        L.unit(g2, {A1: pow2(-11)}, {dest: sgn * val / 2}, veto)


def erase_v40(L, col):
    """erase column col at a MARK in a layer whose units carry the sparse veto v40 (0 at YES/GIVEN): the gate reads column 17
    (16 at a MARK, 0 at YES/GIVEN) and anchor 1 (16 at a MARK, 9/8 at YES/GIVEN): 128 at a MARK, -135 at YES/GIVEN"""
    L.unit({17: Fr(128), 1: Fr(-120)}, {col: pow2(-11)}, {col: Fr(-1)}, veto='v40')


def o_exponent(thr):
    x = (float(thr) / 1024 - 2.0 ** -50) / (10 * 5120)
    return math.floor(math.log2(x))


def main():
    model_dir, rl_path, ddir, outdir = sys.argv[1:5]
    os.makedirs(outdir, exist_ok=True)
    rl = json.load(open(rl_path))
    lib = rl['heads']
    qbits = lib['q_bits']
    thr = [bits_val(b) for b in rl['thr_bits']]
    Lay = json.load(open(os.path.join(ddir, 'layout.json')))
    R = json.load(open(os.path.join(ddir, 'reserved_columns.json')))
    alpha = json.load(open(os.path.join(os.path.dirname(os.path.dirname(ddir)), 'alphabet.json')))
    mm = G.embed_memmap(model_dir)
    oexp = {c: o_exponent(thr[c]) for c in range(D)}
    CLS = {int(p): v for p, v in Lay['CLS'].items()}
    BRf = {int(p): v for p, v in Lay['IND_BR'].items()}
    OPf = {int(p): v for p, v in Lay['IND_OP'].items()}
    Bk = {int(k): v for k, v in Lay['Bk'].items()}
    RUN = {int(r): v for r, v in Lay['RUN'].items()}
    DIVR = {int(c): v for c, v in Lay['DIVR'].items()}
    OPm = {int(q): v for q, v in Lay['OPm'].items()}
    T = {int(p): {int(c): v for c, v in d.items()} for p, d in Lay['T'].items()}
    DIST = {int(f): {int(p): v for p, v in d.items()} for f, d in Lay['DIST'].items()}
    D0def = Lay['DIST0_default']
    PAY = Lay['PAYLOAD']
    IF = Lay['IFACE']
    feats1 = {int(p): v for p, v in Lay['L1_features'].items()}
    SFEAT = {int(f): v for f, v in Lay['S_features'].items()}
    LLT = {int(f): v for f, v in Lay['LL_temp'].items()}
    SC = {int(f): v for f, v in Lay['SLOTCODE'].items()}
    copy = Lay['copy_columns']
    LB = json.load(open(os.path.join(ddir, 'layout_b.json')))
    PSP = {int(p): v for p, v in LB['PLACE_SP'].items()}
    PSG = {int(p): v for p, v in LB['PLACE_SG'].items()}
    SCR = LB['SCR']
    VEND = {int(e): v for e, v in LB['VEND'].items()}
    HASN = {int(s): v for s, v in LB['HASNAME'].items()}
    FORMS = ('given', 'product', 'exact', 'quot', 'rem', 'sum', 'lt', 'gt', 'eq')
    grp = R['yes_given_rows']['groups']
    copy_found, copy_df = grp['copy_found'][0], grp['copy_df'][0]
    copy_name, copy_value = grp['copy_name'], grp['copy_value']

    def b(p, bit):                       # the column of bit `bit` (0..3) set, at place p
        return CLS[p][2 * (3 - bit) + 2]

    def nb(p, bit):
        return CLS[p][2 * (3 - bit) + 3]

    def pattern(p, cls_id):             # the 5 columns that all hold 1 exactly when place p holds non-digit class cls_id
        cols = [CLS[p][0]]
        for bit in (3, 2, 1, 0):
            cols.append(b(p, bit) if (cls_id >> bit) & 1 else nb(p, bit))
        return cols

    def code_down(p, cls_digit, cls_id):
        """the code columns a class unit at place p writes (2^-14 each)"""
        out = {}
        if cls_digit is not None:
            out[CLS[p][1]] = pow2(-14)
            v = cls_digit
        else:
            out[CLS[p][0]] = pow2(-14)
            v = cls_id
        for bit in (3, 2, 1, 0):
            out[b(p, bit) if (v >> bit) & 1 else nb(p, bit)] = pow2(-14)
        return out

    def patd(p, cls_id):                # the pattern as AND terms (all five must hold: n = 5)
        return {c: 1 for c in pattern(p, cls_id)}

    def body(p):                        # place p lies in the line's body, p <= k - 2: one Bk[k] with k >= p + 2 (0 or 1)
        return {Bk[k2]: 1 for k2 in range(p + 2, 32)}

    def Dg(p):                          # a digit at p
        return {CLS[p][1]: 1}

    # ------------------------------------------------------------------------------------------------ layer 1: reading
    L1 = Layer(1, 'reading: 32 places, skeleton classes')
    sk = json.load(open(os.path.join(ddir, 'gates', 'skeleton_F32.json')))
    skcols = sk['cols']
    for h in range(NH):
        for dim in range(HD):
            qb = qbits[h][dim]
            if int(qb) & 0x7FFF:
                L1.q[h * HD + dim] = {A1: bits_val(qb) / 16}
    for g in range(NG):
        for dim in range(HD):
            L1.k[g * HD + dim] = {A1: Fr(-1, 2)}
            L1.kveto[g * HD + dim] = ('full', -4)
        for i in range(32):
            L1.v[g * HD + i] = {skcols[i]: Fr(1)}
    for h in range(NH):
        p = h + 1
        for i in range(32):
            c = feats1[p][i]
            L1.o[c] = {h * HD + i: pow2(oexp[c])}
    L1.qn = [bits_val(x) for x in lib['qn_bits']]
    L1.kn = [bits_val(x) for x in lib['kn_bits']]
    rows_alpha = {int(r['id']): r for r in alpha['rows']}
    cert_sk = {c['token']: c for c in sk['classes']}
    for p in range(1, 33):
        for tok, c in cert_sk.items():
            assert c['ok']
            r = rows_alpha[tok]
            hk = G.bf16_round32(G.normalised_rows(mm, np.array([tok])))[0].astype(np.float64)[np.array(skcols)]
            gate = {}
            for i, j in enumerate(c['j']):
                if j == 0:
                    continue
                e = math.floor(math.log2(abs(hk[i]))) - 7
                col = feats1[p][i]
                gate[col] = Fr(j) * pow2(c['u'] - e - 4 - oexp[col])
            for a, pp in zip([1, 3, 6], c['anchor_parts']):
                gate[a] = gate.get(a, Fr(0)) + Fr(pp[0], pp[1])
            if r['cls'] == 'digit':
                down = code_down(p, int(r['value']), None)
            elif r['cls'] == 'space':
                down = code_down(p, None, SP)
                down[PSP[p]] = pow2(-14)                 # phase B: "a space" at place p
            elif r['cls'] == 'break':
                down = code_down(p, None, BR)
                down[BRf[p]] = pow2(-14)
            else:
                sid = SIGN_ID[r['text']]
                down = code_down(p, None, sid)
                if sid in OPS and p in OPf:
                    down[OPf[p]] = pow2(-14)
                if sid != CM:
                    down[PSG[p]] = pow2(-14)             # phase B: "a sign" (= + - * / // % < >) at place p
            L1.unit(gate, {A1: pow2(-11)}, down)
    for p in range(1, 33):
        for c in feats1[p]:
            erase_unit(L1, c, None)

    # ------------------------------------------------------------------------------------------------ layer 2: Bk, RUN, DIVR
    L2 = Layer(2, 'parse: line start, digit runs, comma of // and %')
    for k in range(1, 32):
        terms = {BRf[k + 1]: 1}
        for q in range(1, k + 1):
            terms[BRf[q]] = -1
        and_unit(L2, terms, 1, {Bk[k]: pow2(-14)})
    for r in range(1, 11):
        and_unit(L2, {CLS[q][1]: 1 for q in range(1, r + 1)}, r, {RUN[r]: pow2(-14)})
    for c in range(3, 12):
        terms = {CLS[q][1]: 1 for q in range(1, c - 1)}
        for col in pattern(c - 1, SP) + pattern(c, CM):
            terms[col] = terms.get(col, 0) + 1
        and_unit(L2, terms, (c - 2) + 10, {DIVR[c]: pow2(-14)})

    # ------------------------------------------------------------------------------------------------ layer 3
    L3 = Layer(3, 'parse: masked operators, DF, slot-0 default, the written values and the record value')
    for q in range(1, 32):
        terms = {OPf[q]: 1}
        for k2 in range(q + 2, 32):
            terms[Bk[k2]] = terms.get(Bk[k2], 0) + 1
        and_unit(L3, terms, 2, {OPm[q]: pow2(-14)})
    for k in range(4, 32):
        terms = {Bk[k]: 1}
        for col in pattern(k - 1, EQ):
            terms[col] = terms.get(col, 0) + 1
        and_unit(L3, terms, 6, {PAY['DF']: pow2(-6)})
    and_unit(L3, {Bk[k]: -1 for k in range(1, 32)}, 0, {D0def: pow2(-14)})
    for j in range(9):
        for bit in range(4):
            i = 4 * j + bit
            t = {RUN[j + 1]: 1, b(j + 1, bit): 1}
            t1 = dict(t)
            for c in range(3, 12):
                t1[DIVR[c]] = -1
            and_unit(L3, t1, 2, {IF['V1'][i]: pow2(-14)})
            t2 = dict(t)
            for c in range(3, 12):
                t2[DIVR[c]] = 1
            and_unit(L3, t2, 3, {IF['V2'][i]: pow2(-14)})
            for c in range(3, 12):
                last = c + 1 + j
                if last > 32:
                    continue
                t3 = {DIVR[c]: 1, b(last, bit): 1}
                for q in range(c + 1, last + 1):
                    t3[CLS[q][1]] = t3.get(CLS[q][1], 0) + 1
                and_unit(L3, t3, 2 + (j + 1), {IF['V1'][i]: pow2(-14)})

    # phase B, layer 3. s0 = the line's first sign (place k - 1); E1 / E2 = the line ends with "= ␣ d^n" / "= ␣ d^a , ␣ d^b"
    for k in range(3, 32):
        Cond().add({Bk[k]: 1}).add(patd(k - 1, EQ), 5).unit(L3, {SCR['S0EQ']: pow2(-14)})
    for n in range(1, 10):
        cd = Cond()
        for q in range(1, n + 1):
            cd.add(Dg(q))
        cd.add({PSP[n + 1]: 1}).add(patd(n + 2, EQ), 5).unit(L3, {SCR['E1']: pow2(-14)})
    for c in range(3, 12):
        for a in range(1, 10):
            if c + a + 2 > 31:
                continue
            cd = Cond().add({DIVR[c]: 1})
            for q in range(c + 1, c + a + 1):
                cd.add(Dg(q))
            cd.add({PSP[c + a + 1]: 1}).add(patd(c + a + 2, EQ), 5).unit(L3, {SCR['E2']: pow2(-14)})
    # the forms that the line's tokens fix alone: given (NAME = VALUE), < and > (NAME < OPERAND), = (NAME = NAME)
    for n in range(1, 10):
        for sid, fm in ((EQ, 'given'), (LT, 'lt'), (GT, 'gt')):
            cd = Cond().add({Bk[n + 3]: 1})
            for q in range(1, n + 1):
                cd.add(Dg(q))
            cd.add({PSP[n + 1]: 1}).add(patd(n + 2, sid), 5).unit(L3, {IF['form'][fm]: pow2(-14)})
    for sid, fm in ((EQ, 'eq'), (LT, 'lt'), (GT, 'gt')):
        Cond().add({Bk[3]: 1}).add(patd(2, sid), 5).add({CLS[1][0]: -1, CLS[1][1]: -1}, 1, 1).unit(
            L3, {IF['form'][fm]: pow2(-14)})
    # counts of the signs in the body (places <= k - 2), each sign type in its own column
    for p in range(1, 30):
        for sid, nm in ((EQ, 'CNT_EQB'), (LT, 'CNT_LTGT'), (GT, 'CNT_LTGT'), (CM, 'CNT_CM'), (TI, 'CNT_TI'), (DV, 'CNT_DV'),
                        (FD, 'CNT_FD'), (MO, 'CNT_MO')):
            Cond().add(body(p)).add(patd(p, sid), 5).unit(L3, {SCR[nm]: pow2(-14)})
    # bad neighbours (left place p + 1, right place p, both after the NAME: p + 1 <= k - 1), each rule in its own count
    for p in range(1, 31):
        Ml = body(p)
        if not Ml:
            continue
        N0, D0 = CLS[p][0], CLS[p][1]
        N1, D1 = CLS[p + 1][0], CLS[p + 1][1]
        # BP1: a sign followed by neither a space nor a name (N + D - SP at p is 1 exactly then)
        Cond().add(Ml).add({PSG[p + 1]: 1}).add({N0: 1, D0: 1, PSP[p]: -1}).unit(L3, {SCR['CNT_BP1']: pow2(-14)})
        # BP2: a space followed by a non-digit
        Cond().add(Ml).add({PSP[p + 1]: 1}).add({D0: -1}, 1, 1).unit(L3, {SCR['CNT_BP2']: pow2(-14)})
        # BP3: a digit followed by a space or a name (SP + 1 - N - D)
        Cond().add(Ml).add({D1: 1}).add({PSP[p]: 1, N0: -1, D0: -1}, 1, 1).unit(L3, {SCR['CNT_BP3']: pow2(-14)})
        # BP4: a name followed by a digit, a space or a name (1 + SP - N)
        Cond().add(Ml).add({N1: -1, D1: -1}, 1, 1).add({PSP[p]: 1, N0: -1}, 1, 1).unit(L3, {SCR['CNT_BP4']: pow2(-14)})
        # BP5: a comma followed by a non-space; BP6: a comma behind a non-digit
        Cond().add(Ml).add(patd(p + 1, CM), 5).add({PSP[p]: -1}, 1, 1).unit(L3, {SCR['CNT_BP5']: pow2(-14)})
        Cond().add(Ml).add(patd(p, CM), 5).add({D1: -1}, 1, 1).unit(L3, {SCR['CNT_BP6']: pow2(-14)})
        # BP7: a leading zero (a space, the digit 0, a digit)
        if p >= 2:
            Cond().add(Ml).add({PSP[p + 1]: 1}).add({D0: 1, nb(p, 3): 1, nb(p, 2): 1, nb(p, 1): 1, nb(p, 0): 1}, 5).add(
                Dg(p - 1)).unit(L3, {SCR['CNT_BP7']: pow2(-14)})
        # BP8: ten digits in a row, places p .. p + 9, inside the line (k >= p + 10)
        Ml9 = {Bk[k2]: 1 for k2 in range(p + 10, 32)}
        if Ml9:
            cd = Cond().add(Ml9)
            for q in range(p, p + 10):
                cd.add(Dg(q))
            cd.unit(L3, {SCR['CNT_BP8']: pow2(-14)})
    # VEND[e]: a VALUE operand ends at place e (its units digit): digits e .. e+n-1, a space at e+n, and in front of it an op
    # inside the line, or the line's first sign when that is < or >, or the line's first sign = when an op follows the value
    for e in range(1, 32):
        for n in range(1, 10):
            if e + n + 1 > 31:
                break
            base = Cond()
            for q in range(e, e + n):
                base.add(Dg(q))
            base.add({PSP[e + n]: 1})
            last = Cond() if e == 1 else Cond().add({CLS[e - 1][1]: -1}, 1, 1)     # e is the units digit
            Mq = {Bk[k2]: 1 for k2 in range(e + n + 3, 32)}
            if Mq and (e + n + 1) in OPf:
                cd = base.copy().add({OPf[e + n + 1]: 1}).add(Mq)
                cd.add(last.t, last.n, last.c).unit(L3, {VEND[e]: pow2(-14)})
            if e + n + 2 <= 31:
                for sid in (LT, GT):
                    cd = base.copy().add({Bk[e + n + 2]: 1}).add(patd(e + n + 1, sid), 5)
                    cd.add(last.t, last.n, last.c).unit(L3, {VEND[e]: pow2(-14)})
                if e >= 2 and (e - 1) in OPf:
                    base.copy().add({Bk[e + n + 2]: 1}).add(patd(e + n + 1, EQ), 5).add({OPf[e - 1]: 1}).unit(
                        L3, {VEND[e]: pow2(-14)})
    for p in range(1, 33):
        erase_unit(L3, PSP[p], None)
        erase_unit(L3, PSG[p], None)

    # ------------------------------------------------------------------------------------------------ layer 4: count thresholds
    L4 = Layer(4, 'parse: operator counts as thresholds (clipped pairs)')
    for p in range(1, 32):
        for c in range(1, 13):
            gate = {OPm[q]: pow2(19) for q in range(p + 1, 32)}
            for shift, sgn in ((0, 1), (256, -1)):
                g2 = dict(gate)
                const = Fr(-512 * (c - 1) - 128 - shift)
                for a, pp in zip([1, 3, 6], RU.bf16_parts(const / 16, Fr(1, 2 ** 20))):
                    g2[a] = g2.get(a, Fr(0)) + pp
                L4.unit(g2, {A1: pow2(-11)}, {T[p][c]: sgn * pow2(-15)})

    # phase B, layer 4: the record value DV = V1 on a line that defines a name (DF, at 2^-6: coefficient 2^-8); V1 = 0 on a
    # relation < or > (the value there is the operand); thresholds of the counts of layer 3
    for i in range(36):
        Cond().add({IF['V1'][i]: 1}).add({PAY['DF']: Fr(1, 256)}).unit(L4, {PAY['DV'][i]: pow2(-6)})
        cond_erase(L4, Cond().add({IF['form']['lt']: 1, IF['form']['gt']: 1}), IF['V1'][i])
    for nm, terms, cnum in (('T_EQB1', {SCR['CNT_EQB']: 1}, 1), ('T_EQB2', {SCR['CNT_EQB']: 1}, 2),
                            ('T_LTGT1', {SCR['CNT_LTGT']: 1}, 1), ('T_CM1', {SCR['CNT_CM']: 1}, 1),
                            ('T_CM2', {SCR['CNT_CM']: 1}, 2), ('T_TI1', {SCR['CNT_TI']: 1}, 1),
                            ('T_DV1', {SCR['CNT_DV']: 1}, 1), ('T_FD1', {SCR['CNT_FD']: 1}, 1),
                            ('T_MO1', {SCR['CNT_MO']: 1}, 1),
                            ('T_OTH1', {SCR['CNT_TI']: 1, SCR['CNT_DV']: 1, SCR['CNT_FD']: 1, SCR['CNT_MO']: 1}, 1),
                            ('T_OP1', {OPm[q]: 1 for q in range(1, 32)}, 1), ('T_OP2', {OPm[q]: 1 for q in range(1, 32)}, 2)):
        thr_pair(L4, terms, cnum, SCR[nm])
    for r in range(1, 9):
        thr_pair(L4, {SCR['CNT_BP%d' % r]: 1}, 1, SCR['T_BP%d' % r])

    # ------------------------------------------------------------------------------------------------ layer 5: slot distances
    L5 = Layer(5, 'parse: the place of every name operand (slots 1..13)')
    for f in range(1, 14):
        for p in range(1, 32):
            terms = {CLS[p][1]: -1, CLS[p][0]: -1}
            for k2 in range(p + 2, 32):
                terms[Bk[k2]] = terms.get(Bk[k2], 0) + 1
            extra = Fr(256)                                  # X_p = 1 - n4 - b4: its constant 1
            if f == 1:
                extra += 256                                 # T[p][0] = 1
            else:
                terms[T[p][f - 1]] = terms.get(T[p][f - 1], 0) + 1
            if f <= 12:
                terms[T[p][f]] = terms.get(T[p][f], 0) - 1
            and_unit(L5, terms, 3, {DIST[f][p]: pow2(-14)}, const_extra=extra)

    # phase B, layer 5: DIST also marks a VALUE operand, at its units digit e, with the same slot count; the forms that need
    # the counts: product, exact division, //, %, sum
    for f in range(1, 14):
        for e in range(1, 32):
            terms = {VEND[e]: 1}
            extra = Fr(0)
            if f == 1:
                extra += 256                                 # T[e][0] = 1
            else:
                terms[T[e][f - 1]] = 1
            if f <= 12:
                terms[T[e][f]] = terms.get(T[e][f], 0) - 1
            and_unit(L5, terms, 2, {DIST[f][e]: pow2(-14)}, const_extra=extra)
    S_ = SCR
    common_neg = {S_['T_EQB2']: -1, S_['T_LTGT1']: -1}
    for fm, need, neg in (('product', [S_['E1'], S_['T_TI1']], [S_['T_OP2'], S_['T_CM1']]),
                          ('exact', [S_['E1'], S_['T_DV1']], [S_['T_OP2'], S_['T_CM1']]),
                          ('quot', [S_['E2'], S_['T_FD1'], S_['T_CM1']], [S_['T_OP2'], S_['T_CM2']]),
                          ('rem', [S_['E2'], S_['T_MO1'], S_['T_CM1']], [S_['T_OP2'], S_['T_CM2']]),
                          ('sum', [S_['E1']], [S_['T_OTH1'], S_['T_CM1']])):
        cd = Cond().add({S_['S0EQ']: 1}).add({S_['T_EQB1']: 1}).add({S_['T_OP1']: 1})
        for c in need:
            cd.add({c: 1})
        cd.add(dict(common_neg), 0)
        cd.add({c: -1 for c in neg}, 0)
        cd.unit(L5, {IF['form'][fm]: pow2(-14)})

    # ------------------------------------------------------------------------------------------------ layer 6: one place per slot
    # a malformed line may give two places the same operator count; keep the one nearest the MARK (smallest place) and erase
    # the others in place: clipped pair on g = L E[f][p] + 512 sum_{q<p} E[f][q] - L - 128 (E = the code of layer 5)
    L6 = Layer(6, 'parse: keep one place per slot (the nearest to the MARK)')
    Lbig = 512 * 32
    for f in range(1, 14):
        for p in range(2, 32):
            gate = {DIST[f][p]: Fr(Lbig) * pow2(10)}
            for q in range(1, p):
                gate[DIST[f][q]] = gate.get(DIST[f][q], Fr(0)) + Fr(512) * pow2(10)
            for shift, sgn in ((0, -1), (256, 1)):
                g2 = dict(gate)
                const = Fr(-Lbig - 128 - shift)
                for a, pp in zip([1, 3, 6], RU.bf16_parts(const / 16, Fr(1, 2 ** 20))):
                    g2[a] = g2.get(a, Fr(0)) + pp
                L6.unit(g2, {A1: pow2(-11)}, {DIST[f][p]: sgn * pow2(-15)})

    # phase B, layer 6: WS into the WF column (exactly one form, no bad neighbours; the names are checked in layer 12);
    # V2 = 0 off // and %
    Cond().add({IF['form'][fm]: 1 for fm in FORMS}).add({SCR['T_BP%d' % r]: -1 for r in range(1, 9)}, 0).unit(
        L6, {IF['WF']: pow2(-14)})
    for i in range(36):
        cond_erase(L6, Cond().add({IF['form']['quot']: -1, IF['form']['rem']: -1}, 0), IF['V2'][i])

    # ------------------------------------------------------------------------------------------------ layer 7
    L7 = Layer(7, 'parse: default distance 32 for every slot without a name; erase the class codes, indicators, scratch')
    for f in range(1, 14):
        and_unit(L7, {DIST[f][p]: -1 for p in range(1, 32)}, 0, {DIST[f][32]: pow2(-14)})
    for p in range(1, 33):
        for c in CLS[p]:
            erase_unit(L7, c, None)
    for col in list(BRf.values()) + list(OPf.values()) + list(RUN.values()) + list(DIVR.values()) + list(OPm.values()):
        erase_unit(L7, col, None)
    for p in T:
        for c in T[p].values():
            erase_unit(L7, c, None)

    # phase B, layer 7 (DIST is one place per slot after layer 6): number.f, HASNAME_f, the number slots' BCD, minus.s
    for f in range(1, 14):
        for e in range(1, 32):
            Cond().add({DIST[f][e]: 1}).add(Dg(e)).unit(L7, {IF['number'][f]: pow2(-14)})
            Cond().add({DIST[f][e]: 1}).add({CLS[e][0]: -1, CLS[e][1]: -1}, 1, 1).unit(L7, {HASN[f]: pow2(-14)})
    for f in range(1, 14):
        # the places a VALUE operand of slot f can end at in a line of at most 31 tokens: e = 1 (only slot 1, a relation's
        # operand) or 4 <= e <= 30 - 2f, and its digit j at e + j <= 30 - 2f
        es = ([1] if f == 1 else []) + list(range(4, 30 - 2 * f + 1))
        for e in es:
            for j in range(0, min(8, 30 - 2 * f - e) + 1):
                for k in range(4):
                    cd = Cond().add({DIST[f][e]: 1})
                    for q in range(e, e + j + 1):
                        cd.add(Dg(q))
                    cd.add({b(e + j, k): 1}).unit(L7, {IF['value'][f][4 * j + k]: pow2(-14)})
    for s in range(2, 14):
        used = {DIST[s][p]: 1 for p in range(1, 32)}
        for q in range(1, 32):
            cd = Cond().add({IF['form']['sum']: 1}).add({OPm[q]: 1}).add(patd(q, MI), 5).add(dict(used))
            if s == 2:
                cd.add({}, 1, 1)                             # T[q][0] = 1: no op left of q
            else:
                cd.add({T[q][s - 2]: 1})
            cd.add({T[q][s - 1]: -1}, 0)
            cd.unit(L7, {IF['minus'][str(s)]: pow2(-14)})
    for col in list(SCR.values()) + list(VEND.values()):
        erase_unit(L7, col, None)

    # ------------------------------------------------------------------------------------------------ layers 8, 9: slots
    names = json.load(open(os.path.join(ddir, 'gates', 'cols_names_F64.json')))['cols']
    cert_plain, cert_spaced = {}, {}
    for fn in sorted(os.listdir(os.path.join(ddir, 'gates'))):
        if fn.startswith('plain_F64_') or fn.startswith('spaced_F64_'):
            J = json.load(open(os.path.join(ddir, 'gates', fn)))
            for c in J['classes']:
                tgt = cert_plain if fn.startswith('plain') else cert_spaced
                if c.get('ok') and (c['token'] not in tgt or c['margin_rel'] > tgt[c['token']]['margin_rel']):
                    tgt[c['token']] = c
    codes = json.load(open(os.path.join(ddir, 'name_codes.json')))
    name_of_plain = {n['plain_id']: n for n in codes['names']}
    name_of_space = {n['space_id']: n for n in codes['names']}
    assert len(cert_plain) == 474 and len(cert_spaced) == 474
    hk_cache = {}

    def own_feats(tok):
        if tok not in hk_cache:
            hk_cache[tok] = G.bf16_round32(G.normalised_rows(mm, np.array([tok])))[0].astype(np.float64)[np.array(names)]
        return hk_cache[tok]

    def slot_layer(index, slots):
        S = Layer(index, 'slots %d..%d: heads with a distance chosen at the MARK, name units' % (slots[0], slots[-1]))
        S.qn = [bits_val(x) for x in lib['qn_bits']]
        S.kn = [bits_val(x) for x in lib['kn_bits']]
        for hidx, f in enumerate(slots):
            if f == 0:
                sel = {k: Bk[k] for k in range(1, 32)}
                sel[32] = D0def
            else:
                sel = DIST[f]
            for dim in range(HD):
                row = {}
                for dist, col in sel.items():
                    qb = qbits[dist - 1][dim]
                    if int(qb) & 0x7FFF:
                        row[col] = bits_val(qb) * pow2(10)
                if row:
                    S.q[hidx * HD + dim] = row
        groups = sorted(set(h // 4 for h in range(len(slots))))
        for g in groups:
            for dim in range(HD):
                S.k[g * HD + dim] = {A1: Fr(-1, 2)}
                S.kveto[g * HD + dim] = ('full', -4)
            for i in range(64):
                S.v[g * HD + i] = {names[i]: Fr(1)}
        for hidx, f in enumerate(slots):
            for i in range(64):
                c = SFEAT[f][i]
                S.o[c] = {hidx * HD + i: pow2(oexp[c])}
        for f in slots:
            certs = cert_plain if f == 0 else cert_spaced
            table = name_of_plain if f == 0 else name_of_space
            flag = {Bk[k]: 1 for k in range(1, 32)} if f == 0 else {DIST[f][p]: 1 for p in range(1, 32)}
            for tok, c in certs.items():
                hk = own_feats(tok)
                gate = {}
                for i, j in enumerate(c['j']):
                    if j == 0:
                        continue
                    e = math.floor(math.log2(abs(hk[i]))) - 7
                    col = SFEAT[f][i]
                    gate[col] = Fr(j) * pow2(c['u'] - e - 4 - oexp[col])
                for col in flag:
                    gate[col] = gate.get(col, Fr(0)) + Fr(512) * pow2(10)
                parts = [Fr(pp[0], pp[1]) for pp in c['anchor_parts']]
                anchors = [1, 3, 6, 8]
                parts.append(Fr(-512, 16))
                for a, pp in zip(anchors, parts):
                    gate[a] = gate.get(a, Fr(0)) + pp
                nm = table[tok]
                down = {IF['name'][f]: pow2(-14)}
                for bit, cb in enumerate(nm['code']):
                    down[SC[f][bit]] = pow2(-14) if cb else -pow2(-14)
                S.unit(gate, {A1: pow2(-11)}, down)
        for f in slots:
            for c in SFEAT[f]:
                erase_unit(S, c, None)
            sel = list(Bk.values()) + [D0def] if f == 0 else list(DIST[f].values())
            for c in sel:
                erase_unit(S, c, None)
        return S

    L8 = slot_layer(8, list(range(0, 7)))
    L9 = slot_layer(9, list(range(7, 14)))
    # phase B: the payload's name bits DB = slot 0's code bit 1 (SC = +2^-14) on a line that defines a name (DF)
    for bit in range(22):
        Cond().add({SC[0][bit]: 1}).add({PAY['DF']: Fr(1, 256)}).unit(L9, {PAY['DB'][bit]: pow2(-6)})

    # ------------------------------------------------------------------------------------------------ layer 10: record copy
    L10 = Layer(10, 'record copy: distance-1 head, record units at YES/GIVEN, erasures at the MARK (all v40)')
    # the query reads column 17 (16 at a MARK, 0 at YES/GIVEN) and column 966 (0 at a MARK: a veto column; exactly 2 at
    # YES/GIVEN, the public row's own entry, pinned), so it is exactly the library's distance-1 query at both (yes_copy_head.py)
    for dim in range(HD):
        qb = qbits[0][dim]
        if int(qb) & 0x7FFF:
            L10.q[dim] = {17: bits_val(qb) / 16, CSTAR: bits_val(qb) / 2}
    # one veto per block (Cert.blockChkB): this layer carries only v40. Design-A keys 2^-3 v40 - e_1 / 2: an ordinary key is
    # (k, ..., k) with k <= -2^-3 11,610.7 + (sqrt d + 1) / 2 < 0; YES/GIVEN -9/16, a MARK -8: every key exactly -1 (EqRowsW)
    lamK10 = pow2(-3)
    assert lamK10 * K_V40 - Fr(1, 2) * (51 + 1) > 1400          # sqrt(2560) < 51
    for dim in range(HD):
        L10.k[dim] = {A1: Fr(-1, 2)}
        L10.kveto[dim] = ('v40', -3)
    L10.qn = [bits_val(x) for x in lib['qn_bits']]
    L10.kn = [bits_val(x) for x in lib['kn_bits']]
    sources = [17, PAY['DF']] + PAY['DB'] + PAY['DV']
    dests = [copy_found, copy_df] + copy_name + copy_value
    for i, (src, dst) in enumerate(zip(sources, dests)):
        L10.v[i] = {src: Fr(1)}
        L10.o[dst] = {i: pow2(RU.OC)}
    rec = RU.design(model_dir, os.path.join(ddir, 'reserved_columns.json'), os.path.join(ddir, 'column_maxima.json'))
    rec.pop('_exact')
    W_m, W_c = Fr(rec['W_m']), Fr(rec['W_c'])
    up_rec = {10: pow2(-10)}

    def rec_unit(kind, extra_terms, down):
        consts = [Fr(x) for x in rec['units'][kind]['w_const']]
        gate = {copy_found: W_m}
        for col, coef in extra_terms.items():
            gate[col] = gate.get(col, Fr(0)) + coef * W_c
        assert len(consts) == 1
        gate[10] = consts[0]
        L10.unit(gate, up_rec, down, veto='v40')

    rec_unit('F', {copy_df: 2}, {copy_found: pow2(-9)})
    for bit in range(22):
        rec_unit('P', {copy_df: 1, copy_name[bit]: 1}, {copy_name[bit]: pow2(-9)})
        rec_unit('N', {copy_df: 2, copy_name[bit]: -1}, {copy_name[bit]: -pow2(-9)})
    for k in range(36):
        rec_unit('D', {copy_df: 1, copy_value[k]: 1}, {copy_value[k]: pow2(-9)})
    for c in dests:
        erase_v40(L10, c)
    for c in [PAY['DF']] + PAY['DB'] + PAY['DV']:
        erase_v40(L10, c)

    # ------------------------------------------------------------------------------------------------ layer 11: look-up
    L11 = Layer(11, 'look-up: one head per slot (keys with v40; no MLP)')
    C_pairs, I_pairs = list(range(42, 64)), list(range(37, 42))
    for f in range(14):
        for bit, i in enumerate(C_pairs):
            for dim in (i, i + 64):
                L11.q[f * HD + dim] = {SC[f][bit]: pow2(10)}
        for i in I_pairs:
            for dim in (i, i + 64):
                L11.q[f * HD + dim] = {A1: Fr(21, 256)}
    L11.qn = [Fr(256)] * HD
    L11.kn = [Fr(1)] * HD
    for g in range(4):
        for dim in range(HD):
            i = dim % 64
            row = {}
            if i in C_pairs:
                row[copy_name[i - 42]] = Fr(16)
            elif i in I_pairs:
                row[17] = Fr(1, 2)
            elif i == 0:
                row[10] = pow2(-20)
            L11.k[g * HD + dim] = row
            L11.kveto[g * HD + dim] = ('v40', 6)
        L11.v[g * HD + 0] = {copy_found: Fr(1)}
        for k in range(36):
            L11.v[g * HD + 1 + k] = {copy_value[k]: Fr(1)}
    for f in range(14):
        for k in range(37):
            c = LLT[f][k]
            L11.o[c] = {f * HD + k: pow2(oexp[c])}
    # ------------------------------------------------------------------------------------------------ layer 12: conversion
    L12 = Layer(12, 'conversion of the look-up results, wf and minus checked against the names, erasures (no attention)')
    rll = rec['record_ll']
    for f in range(14):
        for k in range(37):
            c = LLT[f][k]
            val = Fr(rll['xhat_found']) if k == 0 else Fr(rll['xhat_digit'])
            num = val.numerator
            norm = 16 * pow2(oexp[c]) * val                  # the copied value after the MARK's norm
            W = pow2(2) * num / norm                         # product = 4 num
            assert LLD.is_bf16(W)
            const = Fr(128) - 4 * num
            gate = {c: W}
            for a, pp in zip([1, 3, 6], RU.bf16_parts(const / 16, Fr(1, 2 ** 20))):
                gate[a] = gate.get(a, Fr(0)) + pp
            dst = IF['found'][f] if k == 0 else IF['value'][f][k - 1]
            L12.unit(gate, {A1: pow2(-11)}, {dst: pow2(-14)})
    # wf: the WF column holds WS (layer 6); erase it when the first token is no plain name or an operand place holds a
    # non-skeleton token that is no spaced name: [16 WS - name.0 + sum_s (HASNAME_s - name.s) >= 16] (name.s <= HASNAME_s)
    wterms = {IF['WF']: 16, IF['name'][0]: -1}
    for s in range(1, 14):
        wterms[HASN[s]] = wterms.get(HASN[s], 0) + 1
        wterms[IF['name'][s]] = wterms.get(IF['name'][s], 0) - 1
    thr_pair(L12, wterms, 16, IF['WF'], val=-pow2(-14))
    # minus.s only on a part that is a name or a number: erase it when the place holds a non-skeleton token that is no name
    for s in range(2, 14):
        cond_erase(L12, Cond().add({IF['minus'][str(s)]: 1, HASN[s]: 1}, 2).add({IF['name'][s]: -1}, 0), IF['minus'][str(s)])
    for f in range(14):
        for c in LLT[f]:
            erase_unit(L12, c, None)
        for c in SC[f]:
            erase_unit(L12, c, None)
    for s in range(1, 14):
        erase_unit(L12, HASN[s], None)

    layers = [L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12]
    for L in layers:
        J = L.to_json()
        json.dump(J, open(os.path.join(outdir, 'layer%02d.json' % L.index), 'w'))
        print('layer %2d %-70s q %4d k %4d v %4d o %4d units %5d' % (L.index, L.name[:70], len(L.q), len(L.k), len(L.v),
                                                                     len(L.o), len(L.units)))


if __name__ == '__main__':
    main()
