"""Write TM/Parse/Chk/IntNN.lean: the data checks of the integer MARK step (intLayerOK) on layer NN, computed by the kernel through
the fast check (TM.Parse.IntFast) with the mask of the units whose up row reads a column that is no anchor, one chunk of rows at
a time (the chunks of the data module, so that memory stays small).
  python3 -I gen_intchk.py NN LAYER_JSON DATA_LEAN OUT_LEAN"""
import json
import re
import sys

ANC = {1, 3, 6, 8, 9, 10, 11, 13, 15, 17}
nn, src, data, out = sys.argv[1:5]
J = json.load(open(src))
M = 0
for j, (gate, veto, kv, up, down) in enumerate(J['units']):
    if len(up) == 1 and up[0][1] == 14848 and up[0][0] not in ANC:
        M |= 1 << j
D = open(data).read()


def chunks(name):
    return re.findall(r'^def (%s_\d+) : List Cert\.RowSpec' % name, D, re.M)


L = []
L.append('''/-
TM.Parse.Chk.Int{nn}: the data checks of the integer MARK step (TM.Parse.MarkLayer.intLayerOK) on layer {n}
(TM.Parse.Data.L{nn}), computed by the kernel through the fast check (TM.Parse.IntFast), one chunk of rows at a time, with the mask
of the units whose up row reads a column that is no anchor.
-/
import TM.Parse.Data.L{nn}
import TM.Parse.IntFast
import TM.Parse.Veto

namespace TM.Parse.Chk.Int{nn}

open TM.Parse Models.Qwen3_4B

/-- the mask of the units whose up row reads a column that is no anchor -/
def M : Nat := 0x{M:x}

theorem mask : nonAncMask Data.L{nn}.B.u = M := by decide +kernel

theorem hq : Data.L{nn}.B.q.isEmpty = true := by decide +kernel
theorem hk : Data.L{nn}.B.k.isEmpty = true := by decide +kernel
theorem hv : Data.L{nn}.B.v.isEmpty = true := by decide +kernel
theorem ho : Data.L{nn}.B.o.isEmpty = true := by decide +kernel
theorem hsg : sortedI Data.L{nn}.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L{nn}.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L{nn}.B.dn = true := by decide +kernel
'''.format(nn=nn, n=int(nn), M=M))
for name, field, pred in (('g', 'g', 'gRowF vq'), ('u', 'u', 'upOK'), ('dn', 'dn', 'dnRowF vq M')):
    cs = chunks(name)
    for c in cs:
        L.append('theorem c_%s : Data.L%s.%s.all (%s) = true := by decide +kernel' % (c, nn, c, pred))
    if cs:
        L.append('theorem h%s : Data.L%s.B.%s.all (%s) = true := by\n  show Data.L%s.%s.all (%s) = true\n  simp only [Data.L%s.%s, '
                 'List.all_append, %s, Bool.and_self, Bool.true_and]' % (
                     name, nn, field, pred, nn, name, pred, nn, name, ', '.join('c_' + c for c in cs)))
    else:
        L.append('theorem h%s : Data.L%s.B.%s.all (%s) = true := by decide +kernel' % (name, nn, field, pred))
L.append('''
theorem fast : intFast Data.L{nn}.B vq M = true := by
  unfold intFast
  rw [hq, hk, hv, ho, hsg, hsu, hsd, hg, hu, hdn]
  rfl

theorem int_ok : intLayerOK Data.L{nn}.B vq = true := intFast_sound (by rw [mask]; exact fast)

end TM.Parse.Chk.Int{nn}
'''.format(nn=nn))
open(out, 'w').write('\n'.join(L))
print(nn, 'mask bits', bin(M).count('1'), 'chunks g/u/dn', len(chunks('g')), len(chunks('u')), len(chunks('dn')))
