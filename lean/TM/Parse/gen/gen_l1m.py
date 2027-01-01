"""Write TM/Parse/Chk/L1M.lean: the data checks of layer 1's MLP (TM.Parse.Mlp1.Read1OK) on TM.Parse.Data.L01, by the kernel,
one chunk of rows at a time, with the bit masks of the feature columns (FM1) and the class units (CM1) as literals.
  python3 -I gen_l1m.py LAYER01_JSON DATA_L01_LEAN FEAT_LEAN OUT_LEAN"""
import json
import re
import sys

src, data, feat, out = sys.argv[1:5]
J = json.load(open(src))
FM = 0
for c, ents in J['o']:
    FM |= 1 << c
D = open(data).read()
Fe = open(feat).read()
m = re.search(r'def featL1 : List \(Nat × Nat × Nat\) := \[(.*?)\]\n', Fe, re.S)
units = [int(a) for a, _, _ in re.findall(r'\((\d+), (\d+), (\d+)\)', m.group(1))]
CM = 0
for j in units:
    CM |= 1 << j


def chunks(name):
    return re.findall(r'^def (%s_\d+) : List Cert\.RowSpec' % name, D, re.M)


L = ['''/-
TM.Parse.Chk.L1M: the data checks of layer 1's MLP (TM.Parse.Mlp1.Read1OK) on TM.Parse.Data.L01, computed by the kernel one chunk
of rows at a time, with the bit masks of the feature columns (the output columns of the o rows) and of the class units (featL1).
-/
import TM.Parse.Mlp1
import TM.Parse.Feat
import TM.Parse.Rows1
import TM.Parse.Veto

namespace TM.Parse.Chk.L1M

open TM.Parse Cert Models.Qwen3_4B

/-- the bit mask of the feature columns -/
def FM1 : Nat := 0x%x

/-- the bit mask of the class units -/
def CM1 : Nat := 0x%x

theorem fm_eq : maskOf (hcols Data.L01.B) = FM1 := by decide +kernel
theorem cm_eq : maskOf (featL1.map (·.1)) = CM1 := by decide +kernel

theorem hsg : sortedI Data.L01.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L01.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L01.B.dn = true := by decide +kernel
theorem hso : sortedI Data.L01.B.o = true := by decide +kernel
''' % (FM, CM)]


def combo(name, field, pred):
    cs = chunks(name)
    for c in cs:
        L.append('theorem c_%s_%s : Data.L01.%s.all (%s) = true := by decide +kernel' % (field, c, c, pred))
    L.append('theorem h_%s : Data.L01.B.%s.all (%s) = true := by\n  show Data.L01.%s.all (%s) = true\n  simp only [Data.L01.%s, '
             'List.all_append, %s, Bool.and_self, Bool.true_and]' % (
                 field, name, pred, name, pred, name, ', '.join('c_%s_%s' % (field, c) for c in cs)))


combo('g', 'g', 'gRow1 FM1 CM1')
combo('u', 'u', 'uRow1 FM1 CM1')
L[-1] = L[-1]  # noqa
cs = chunks('u')
for c in cs:
    L.append('theorem c_ug_%s : Data.L01.%s.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel' % (c, c))
L.append('theorem h_ug : Data.L01.B.u.all (ugRow1 Data.L01.B CM1) = true := by\n  show Data.L01.u.all (ugRow1 Data.L01.B CM1) = true\n'
         '  simp only [Data.L01.u, List.all_append, %s, Bool.and_self, Bool.true_and]' % ', '.join('c_ug_%s' % c for c in cs))
combo('dn', 'dn', 'dnRow1 Data.L01.B vq FM1 CM1')
cs = chunks('g')
for c in cs:
    L.append('theorem c_gv_%s : Data.L01.%s.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel'
             % (c, c))
L.append('theorem h_gv : Data.L01.B.g.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by\n'
         '  show Data.L01.g.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true\n'
         '  simp only [Data.L01.g, List.all_append, %s, Bool.and_self, Bool.true_and]' % ', '.join('c_gv_%s' % c for c in cs))
L.append('''
theorem chk_cu : featL1.all (fun e => (restOf Data.L01.B.u e.1).isSome) = true := by decide +kernel
theorem chk_cg : featL1.all (fun e => (restOf Data.L01.B.g e.1).isSome) = true := by decide +kernel
theorem chk_fd : (hcols Data.L01.B).all (fun c => (restOf Data.L01.B.dn c).isSome) = true := by decide +kernel

end TM.Parse.Chk.L1M
''')
open(out, 'w').write('\n'.join(L))
print('FM bits', bin(FM).count('1'), 'CM bits', bin(CM).count('1'), 'chunks g/u/dn', len(chunks('g')), len(chunks('u')),
      len(chunks('dn')))
