"""Write TM/Parse/Chk/LNN.lean for a large layer: the fast check chunk by chunk (one kernel run per chunk of rows), against the
generalized check TM.Gen.BlockX (q, k rows up to 2^X).
  python3 -I gen_chkc.py NN X DATA_LEAN OUT_LEAN"""
import re
import sys

nn, X, data_path, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
src = open(data_path).read()
chunks = {}
for m in ('q', 'k', 'v', 'o', 'g', 'u', 'dn'):
    names = re.findall(r'^def (%s_\d+) : List Cert\.RowSpec' % m, src, re.M)
    chunks[m] = names
D = 'Data.L%s' % nn
S, KS = '224448', 'ksAll'
pred = {
    'q': '(qkRow %s %s %s)' % (S, KS, X),
    'k': '(qkRow %s %s %s)' % (S, KS, X),
    'v': '(vRow %s 2560 %s.B.bN %s.B.bD %s)' % (S, D, D, KS),
    'o': '(oRow %s.B %s tqZ %s)' % (D, S, KS),
    'g': '(gRow %s 2560 Kh 64 %s)' % (S, KS),
    'u': '(uRow %s %s)' % (S, KS),
    'dn': '(dnRow %s)' % KS,
}
L = []
L.append('/-')
L.append('TM.Parse.Chk.L%s: the block conditions of layer %d (TM.Parse.Data.L%s), checked chunk by chunk by the kernel (one run per' % (
    nn, int(nn), nn))
L.append('chunk of rows, so that memory stays small), against the generalized check (TM.Gen.BlockX, q and k rows up to')
L.append('2^%s), and BlockOKX relative to the table certificate\'s veto, half its margin, and the thresholds tqZ.' % X)
L.append('-/')
L.append('import TM.Parse.Data.L%s' % nn)
L.append('import TM.Parse.Veto')
L.append('import TM.Parse.Rows')
L.append('import TM.Parse.BlockChunk')
L.append('')
L.append('open NetSem NetSem2')
L.append('')
L.append('namespace TM.Parse.Chk.L%s' % nn)
L.append('')
L.append('open TM.Parse Cert Models.Qwen3_4B TM.Gen')
L.append('')
for m in ('q', 'k', 'v', 'o', 'g', 'u', 'dn'):
    L.append('theorem s_%s : sortedI %s.B.%s = true := by decide +kernel' % (m, D, m))
L.append('')
for m in ('q', 'k', 'v', 'o', 'g', 'u', 'dn'):
    for nm in chunks[m]:
        L.append('theorem h_%s : %s.%s.all %s = true := by decide +kernel' % (nm, D, nm, pred[m]))
    if chunks[m]:
        hs = ', '.join('h_%s' % nm for nm in chunks[m])
        L.append('theorem all_%s : %s.B.%s.all %s = true := by' % (m, D, m, pred[m]))
        L.append('  show %s.%s.all %s = true' % (D, m, pred[m]))
        L.append('  simp only [%s.%s, List.all_append, %s, Bool.and_self, Bool.true_and]' % (D, m, hs))
    else:
        L.append('theorem all_%s : %s.B.%s.all %s = true := by' % (m, D, m, pred[m]))
        L.append('  show %s.%s.all %s = true' % (D, m, pred[m]))
        L.append('  simp only [%s.%s, List.all_nil]' % (D, m))
    L.append('')
L.append('theorem fast : fastChkX %s.B tqZ 2560 Kh 64 %s %s %s = true :=' % (D, S, KS, X))
L.append('  fastChkX_of_rows (by decide) s_q s_k s_v s_o s_g s_u s_dn all_q all_k all_v all_o all_g all_u all_dn')
L.append('    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)')
L.append('')
L.append('theorem chk : blockChkBX %s.B vq tqZ 2560 Kh 64 12 %s = true := fastChkX_sound fast vsum12 veto_ks' % (D, X))
L.append('')
L.append('theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))')
L.append('    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))')
L.append('    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :')
L.append('    BlockOKX Ws Ns (layerOf %s.B vq 2560 32 8 64 9728) ((%s.B.bN : ℝ) / %s.B.bD) (vecV vq 2560)' % (D, D, D))
L.append('      ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) %s :=' % X)
L.append('  blockOK_of_chkX chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd')
L.append('')
L.append('end TM.Parse.Chk.L%s' % nn)
open(out, 'w').write('\n'.join(L) + '\n')
print(nn, {m: len(v) for m, v in chunks.items()})
