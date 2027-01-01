"""Write TM/Parse/Chk/LNN.lean for a layer with large q, k rows (slot layers): the fast check against TM.Gen.BlockX and BlockOKX.
  python3 -I gen_chkx.py NN X OUT_LEAN"""
import sys

nn, X, out = sys.argv[1], sys.argv[2], sys.argv[3]
txt = '''/-
TM.Parse.Chk.L{nn}: the block conditions of layer {n} (TM.Parse.Data.L{nn}), whose query rows exceed the joint paper's 2^14: the
fast check against the generalized check (TM.Gen.BlockX, q and k rows up to 2^{X}), computed by the kernel, and BlockOKX
relative to the table certificate's veto, half its margin, and its thresholds with the reserved columns at 0 (TM.Parse.Rows.tqZ).
-/
import TM.Parse.Data.L{nn}
import TM.Parse.Veto
import TM.Parse.Rows
import TM.Parse.BlockFastX

open NetSem NetSem2

namespace TM.Parse.Chk.L{nn}

open TM.Parse Cert Models.Qwen3_4B TM.Gen

theorem fast : fastChkX Data.L{nn}.B tqZ 2560 Kh 64 224448 ksAll {X} = true := by decide +kernel

theorem chk : blockChkBX Data.L{nn}.B vq tqZ 2560 Kh 64 12 {X} = true := fastChkX_sound fast vsum12 veto_ks

theorem block_ok {{Ws : Finset (ℕ × ℕ)}} {{Ns : Finset ℕ}} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOKX Ws Ns (layerOf Data.L{nn}.B vq 2560 32 8 64 9728) ((Data.L{nn}.B.bN : ℝ) / Data.L{nn}.B.bD) (vecV vq 2560)
      ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) {X} :=
  blockOK_of_chkX chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Parse.Chk.L{nn}
'''.format(nn=nn, n=int(nn), X=X)
open(out, 'w').write(txt)
