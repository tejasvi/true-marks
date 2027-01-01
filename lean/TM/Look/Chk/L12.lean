/-
TM.Look.Chk.L12: the block conditions of layer 12 (TM.Look.Data.L12: the conversion of the look-up results, the wf and minus
checks and the erasures; no attention), computed by the kernel with the fast check, and BlockOK relative to the table
certificate's veto, half its margin, and its thresholds with the reserved columns at 0 (TM.Parse.Rows.tqZ, so that the zeroed
verdict row meets them too).
-/
import TM.Look.Data.L12
import TM.Parse.Veto
import TM.Parse.Rows
import Cert.BlockFinal

open NetSem NetSem2

namespace TM.Look.Chk.L12

open TM.Parse Cert Models.Qwen3_4B

theorem fast : fastChk TM.Look.Data.L12.B tqZ 2560 Kh 64 224448 ksAll = true := by decide +kernel

theorem chk : blockChkB TM.Look.Data.L12.B vq tqZ 2560 Kh 64 12 = true := fastChk_sound fast vsum12 veto_ks

theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOK Ws Ns (layerOf TM.Look.Data.L12.B vq 2560 32 8 64 9728)
      ((TM.Look.Data.L12.B.bN : ℝ) / TM.Look.Data.L12.B.bD) (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (rowE tqZ 2560) :=
  blockOK_of_chk chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Look.Chk.L12

#print axioms TM.Look.Chk.L12.chk
#print axioms TM.Look.Chk.L12.block_ok
