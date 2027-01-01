"""The look-up leads of the final layer file: reads the look-up heads of layer 11 and the copy head of layer 10, derives every
parameter of lookup_leads.py from the stored weights (and the exact values at the verdict row), checks them against the
design, runs lookup_leads.py with them, and writes its result together with the sha256 of every file it read.

  python3 -I leads_from_layer.py DESIGN_DIR LAYERS_DIR ROT_QWEN3_LEAN OUT_JSON
"""
import hashlib
import json
import os
import struct
import subprocess
import sys
from fractions import Fraction as Fr

HD = 128


def bval(b):
    return Fr(struct.unpack('<f', struct.pack('<I', int(b) << 16))[0])


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()


def main():
    ddir, ldir, rot, out = sys.argv[1:5]
    f11, f10 = os.path.join(ldir, 'layer11.json'), os.path.join(ldir, 'layer10.json')
    L11, L10 = json.load(open(f11)), json.load(open(f10))
    Lay = json.load(open(os.path.join(ddir, 'layout.json')))
    RU = json.load(open(os.path.join(ddir, 'record_units_yes.json')))
    SC0 = Lay['SLOTCODE']['0']
    copy = Lay['copy_columns']
    cname = copy[2:24]
    q = {r: {c: bval(b) for c, b in ents} for r, ents in L11['q']}
    k = {r: {c: bval(b) for c, b in ents} for r, ents in L11['k']}
    kv = {r: (kd, e) for r, kd, e in L11['k_veto']}
    qn = set(bval(b) for b in L11['qn'])
    kn = set(bval(b) for b in L11['kn'])
    assert qn == {Fr(256)} and kn == {Fr(1)}, (qn, kn)
    C, I = list(range(42, 64)), list(range(37, 42))
    x_mark = Fr(16)                                             # a code 2^-14 and every anchor normalise to 16 x at a MARK
    # query of slot 0 (every slot the same with its own code columns): content raw = w * (+-2^-10), indicator raw = w * 16
    for bit, i in enumerate(C):
        for d in (i, i + 64):
            assert list(q[d]) == [SC0[bit]], d
    content_raw = {q[i][SC0[b]] * Fr(1, 1024) for b, i in enumerate(C)}
    rI = {q[d][1] * x_mark for i in I for d in (i, i + 64)}
    others = [d for d in range(HD) if d not in q]
    assert content_raw == {Fr(1)} and len(rI) == 1 and len(others) == HD - 2 * (len(C) + len(I))
    rI = rI.pop()
    # keys (group 0; every group the same): content col copy_name x w, indicator col 17 x w, pair 0 col 10 x w, v40 x 2^6
    kc = {k[d][cname[i - 42]] for i in C for d in (i, i + 64)}
    ki = {k[d][17] for i in I for d in (i, i + 64)}
    kb = {k[d][10] for d in (0, 64)}
    assert len(kc) == len(ki) == len(kb) == 1 and all(kv[r] == ('v40', 6) for r in range(4 * HD))
    kc, ki, kb = kc.pop(), ki.pop(), kb.pop()
    rl = RU['record_ll']
    x_rec_name, x_rec_c10 = Fr(rl['xhat_name']), Fr(rl['xhat_c10'])
    new_ind = ki * x_mark                                        # a MARK's raw indicator entry
    bnew = kb * x_mark                                           # a MARK's raw bias
    krec = kc * x_rec_name                                       # a record's raw content entry
    brec = kb * x_rec_c10                                        # a record's raw bias (column 10 at YES/GIVEN: 197/64)
    byes = brec                                                  # a YES/GIVEN that is not a record: the same bias
    # a YES/GIVEN that is not a record: its copy columns hold 2^OC x (a normalised entry of the previous token), normalised
    # again at YES/GIVEN (1/rho at most 51 with the copies included); the largest entry of any column is below 12.1
    oc = {bval(ents[0][1]) for r, ents in L10['o']}
    assert len(oc) == 1
    oc = oc.pop()
    gyes_bound = kc * oc * Fr(121, 10) * 51
    gyes = Fr(1, 2 ** 32)
    assert gyes_bound <= gyes, float(gyes_bound)
    assert new_ind == 8, new_ind                                 # lookup_leads.py's raw indicator of a new token
    params = {'qn': '256', 'rI': str(rI), 'bias': '0', 'bnew': str(bnew), 'krec': str(krec), 'brec': str(brec),
              'gyes': str(gyes), 'byes': str(byes)}
    design = {'qn': '256', 'rI': '21/16', 'bias': '0', 'bnew': '1/65536', 'krec': '127/128', 'brec': '197/67108864',
              'gyes': '1/4294967296', 'byes': '197/67108864'}
    assert params == design, params
    tmp = out + '.leads_raw.json'
    here = os.path.dirname(os.path.abspath(__file__))
    subprocess.run([sys.executable, '-I', os.path.join(here, 'lookup_leads.py'), rot, tmp] +
                   ['%s=%s' % kvp for kvp in params.items()], check=True)
    R = json.load(open(tmp))
    os.remove(tmp)
    res = {'params_from_layer': params, 'gyes_bound_from_layer': float(gyes_bound),
           'inputs_sha256': {'layer11.json': sha(f11), 'layer10.json': sha(f10),
                             'layout.json': sha(os.path.join(ddir, 'layout.json')),
                             'record_units_yes.json': sha(os.path.join(ddir, 'record_units_yes.json')),
                             'RotQwen3.lean': sha(rot), 'lookup_leads.py': sha(os.path.join(here, 'lookup_leads.py')),
                             'leads_from_layer.py': sha(os.path.abspath(__file__))},
           'lead_present_kit': min(v['score_units'] for kk, v in R['leads']['kit'].items() if kk.startswith('P')),
           'lead_absent_kit': min(v['score_units'] for kk, v in R['leads']['kit'].items() if kk.startswith('A')),
           'lead_present_lemma': min(v['score_units'] for kk, v in R['leads']['lemma'].items() if kk.startswith('P')),
           'lead_absent_lemma': min(v['score_units'] for kk, v in R['leads']['lemma'].items() if kk.startswith('A')),
           'smallest_lead_kit': R['smallest_lead_score_units_kit'], 'smallest_lead_lemma': R['smallest_lead_score_units_lemma'],
           'leads': R['leads'], 'alpha': R['alpha'], 'beta': R['beta'], 'beta_empty': R['beta_empty'], 'kappa': R['kappa'],
           'a': R['a'], 'sizes': R['sizes'], 'sizes_ok': R['sizes_ok'], 'all_ok_kit': R['all_ok_kit']}
    json.dump(res, open(out, 'w'), indent=1)
    print('leads of the final layer 11: smallest %.1f (kit), %.1f (lemma); all ok %s' %
          (res['smallest_lead_kit'], res['smallest_lead_lemma'], res['all_ok_kit']))
    for kk, vv in sorted(R['leads']['kit'].items()):
        print('  %-45s %10.1f' % (kk, vv['score_units']))


if __name__ == '__main__':
    main()
