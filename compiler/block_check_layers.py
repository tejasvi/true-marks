"""Check every layer file against the joint paper's block check (Cert.blockChkB) as far as the files decide it.

usage: blockcheck.py LAYERS_DIR READ_LAYER_JSON SPARSE_VETO_JSON OUT_JSON

Clauses (units of 2^-300 written as plain values here):
  gate rows: 200 + 2 d restSum <= 2^kv K  (K = Kn/2 for the full veto, 11,610.7 for v40), and restSum + 2^kv vSum <= 2^83
  up rows: restSum <= 2^83;  q, k rows: restSum + 2^e vSum <= 2^14;  v rows: restSum <= 1 (2d restSum <= bN/bD = 2d)
  o rows: one entry each (the exponent comes from thr, checked when built)
  one veto vector per block (the block format has a single vq): the kinds used per layer are listed
  a rest entry on a column of the row's own veto support is replaced by the veto entry in the block format: listed
"""
import json
import math
import os
import struct
import sys
from fractions import Fraction as Fr

D = 2560
K_FULL = Fr(249866, 10)
K_V40 = Fr(116107, 10)


def bval(b):
    return Fr(struct.unpack('<f', struct.pack('<I', int(b) << 16))[0])


def least_k(B, K):
    need = 200 + 2 * D * B
    k = 0
    while Fr(2) ** k * K < need:
        k += 1
    while k > -300 and Fr(2) ** (k - 1) * K >= need:
        k -= 1
    return k


def main():
    ldir, rl_path, sv_path, out = sys.argv[1:5]
    rl = json.load(open(rl_path))
    vfull = [Fr(w) for w in rl['veto']]
    sv = json.load(open(sv_path))
    v40 = {int(c): Fr(w) for c, w in zip(sv['columns'], sv['weights'])}
    supp = {'full': {c for c, w in enumerate(vfull) if w != 0}, 'v40': set(v40)}
    vsum = {'full': sum(abs(w) for w in vfull), 'v40': sum(abs(w) for w in v40.values())}
    Kof = {'full': K_FULL, 'v40': K_V40}
    res = {'vsum': {k: float(v) for k, v in vsum.items()}, 'layers': []}
    tot_bad = 0
    for fn in sorted(os.listdir(ldir)):
        if not (fn.startswith('layer') and fn.endswith('.json')):
            continue
        J = json.load(open(os.path.join(ldir, fn)))
        kinds = set()
        qv = {r: (kd, e) for r, kd, e in J['q_veto']}
        kvd = {r: (kd, e) for r, kd, e in J['k_veto']}
        rep = {'file': fn, 'index': J['index']}

        def rows_l1(rows, vetos):
            worst, worst_row, on_supp = Fr(0), None, 0
            for r, ents in rows:
                s = sum(abs(bval(b)) for c, b in ents)
                if r in vetos:
                    kd, e = vetos[r]
                    kinds.add(kd)
                    s += Fr(2) ** e * vsum[kd]
                    on_supp += sum(1 for c, b in ents if c in supp[kd])
                if s > worst:
                    worst, worst_row = s, r
            return worst, worst_row, on_supp
        ql1, qrow, qsupp = rows_l1(J['q'], qv)
        kl1, krow, ksupp = rows_l1(J['k'], kvd)
        vl1, _, _ = rows_l1(J['v'], {})
        o_multi = sum(1 for r, ents in J['o'] if len(ents) != 1)
        rep.update({'q_row_l1_max': float(ql1), 'q_row_argmax': qrow, 'q_ok_2p14': ql1 <= 2 ** 14,
                    'k_row_l1_max': float(kl1), 'k_row_argmax': krow, 'k_ok_2p14': kl1 <= 2 ** 14,
                    'v_row_l1_max': float(vl1), 'v_ok': vl1 <= 1, 'o_rows_not_single': o_multi,
                    'rest_on_own_veto_support_qk': qsupp + ksupp})
        n_units = len(J['units'])
        bad, worst_def, kv_hist_old, kv_hist_new = 0, 0, {}, {}
        max_gate_entry, max_up_entry, max_row_l1, max_up_l1 = Fr(0), Fr(0), Fr(0), Fr(0)
        gate_supp = 0
        for gate, veto, kv, up, down in J['units']:
            g = [(c, bval(b)) for c, b in gate]
            u = [(c, bval(b)) for c, b in up]
            B = sum(abs(w) for c, w in g)
            max_gate_entry = max([max_gate_entry] + [abs(w) for c, w in g])
            max_up_entry = max([max_up_entry] + [abs(w) for c, w in u])
            max_up_l1 = max(max_up_l1, sum(abs(w) for c, w in u))
            if veto:
                kinds.add(veto)
                K = Kof[veto]
                kn = least_k(B, K)
                kv_hist_old[kv] = kv_hist_old.get(kv, 0) + 1
                kv_hist_new[kn] = kv_hist_new.get(kn, 0) + 1
                if Fr(2) ** kv * K < 200 + 2 * D * B:
                    bad += 1
                    worst_def = max(worst_def, kn - kv)
                max_row_l1 = max(max_row_l1, B + Fr(2) ** kn * vsum[veto])
                gate_supp += sum(1 for c, w in g if c in supp[veto])
            else:
                bad += 1
        rep.update({'units': n_units, 'units_failing_gate_clause_with_file_kv': bad, 'largest_kv_deficit': worst_def,
                    'kv_file_hist': {str(k): v for k, v in sorted(kv_hist_old.items(), key=lambda t: (t[0] is None, t[0]))},
                    'kv_l1_hist': {str(k): v for k, v in sorted(kv_hist_new.items())},
                    'max_gate_entry_log2': round(math.log2(float(max_gate_entry)), 3) if max_gate_entry else None,
                    'max_up_entry': float(max_up_entry), 'max_up_l1': float(max_up_l1),
                    'max_gate_row_l1_with_l1_kv_log2': round(math.log2(float(max_row_l1)), 3) if max_row_l1 else None,
                    'gate_rows_ok_2p83': max_row_l1 <= Fr(2) ** 83, 'rest_on_own_veto_support_gates': gate_supp,
                    'veto_kinds': sorted(kinds)})
        tot_bad += bad
        res['layers'].append(rep)
        print(json.dumps(rep), flush=True)
    res['units_failing_total'] = tot_bad
    json.dump(res, open(out, 'w'), indent=1)
    print('units failing the gate clause with the file kv:', tot_bad)


if __name__ == '__main__':
    main()
