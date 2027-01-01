/-
TM.Look.Chk.L11: the block conditions of layer 11 (TM.Look.Data.L11: the 14 look-up heads; no MLP; keys 2^6 v40 plus the
record code, the indicator and the bias), computed by the kernel with the fast check against the generalized check
(TM.Gen.BlockX: query and key rows up to 2^24; the key rows reach 2^6 x 98,318 + 17 = 6,292,369), and BlockOKX relative to v40,
its margin K40 = 109727/10 (TM.Look.Veto40.Kn40 / 2^64) and the thresholds tqZ (tq with the reserved columns at 0: after layer
10 the rows of YES and GIVEN hold record copies there).
-/
import TM.Look.Data.L11
import TM.Look.Veto40
import TM.Parse.Rows
import TM.Parse.BlockFastX
import Cert.BlockFinal

open NetSem NetSem2

namespace TM.Look.Chk.L11

open TM.Parse TM.Look Cert Models.Qwen3_4B TM.Gen

theorem fast : fastChkX TM.Look.Data.L11.B tqZ 2560 Kn40 64 98318 ks40 24 = true := by decide +kernel

theorem chk : blockChkBX TM.Look.Data.L11.B vq40 tqZ 2560 Kn40 64 12 24 = true := fastChkX_sound fast vsum40 veto40_ks

theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOKX Ws Ns (layerOf TM.Look.Data.L11.B vq40 2560 32 8 64 9728)
      ((TM.Look.Data.L11.B.bN : ℝ) / TM.Look.Data.L11.B.bD) (vecV vq40 2560) ((Kn40 : ℝ) / 2 ^ 64) (rowE tqZ 2560) 24 :=
  blockOK_of_chkX chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Look.Chk.L11

#print axioms TM.Look.Chk.L11.chk
#print axioms TM.Look.Chk.L11.block_ok
