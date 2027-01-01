"""Write TM/Parse/Chk/LNN.lean: the fast block check of layer NN and BlockOK (q, k rows within the joint paper's 2^14).
  python3 -I gen_chk.py NN OUT_LEAN"""
import sys

nn, out = sys.argv[1], sys.argv[2]
txt = '''/-
TM.Parse.Chk.L{nn}: the block conditions of layer {n} (TM.Parse.Data.L{nn}), computed by the kernel with the fast check, and
BlockOK relative to the table certificate's veto, half its margin, and its thresholds with the reserved columns at 0
(TM.Parse.Rows.tqZ, so that the zeroed verdict row meets them too).
-/
import TM.Parse.Data.L{nn}
import TM.Parse.Veto
import TM.Parse.Rows
import Cert.BlockFinal

open NetSem NetSem2

namespace TM.Parse.Chk.L{nn}

open TM.Parse Cert Models.Qwen3_4B

theorem fast : fastChk Data.L{nn}.B tqZ 2560 Kh 64 224448 ksAll = true := by decide +kernel

theorem chk : blockChkB Data.L{nn}.B vq tqZ 2560 Kh 64 12 = true := fastChk_sound fast vsum12 veto_ks

theorem block_ok {{Ws : Finset (ℕ × ℕ)}} {{Ns : Finset ℕ}} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOK Ws Ns (layerOf Data.L{nn}.B vq 2560 32 8 64 9728) ((Data.L{nn}.B.bN : ℝ) / Data.L{nn}.B.bD) (vecV vq 2560)
      ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) :=
  blockOK_of_chk chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Parse.Chk.L{nn}
'''.format(nn=nn, n=int(nn))
open(out, 'w').write(txt)
