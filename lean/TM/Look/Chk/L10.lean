/-
TM.Look.Chk.L10: the block conditions of layer 10 (TM.Look.Data.L10: the record copy; keys, record units and erasures all
carry the sparse veto v40), computed by the kernel with the fast check, and BlockOK relative to v40, its margin K40 = 109727/10
(TM.Look.Veto40.Kn40 / 2^64) and the table's own thresholds tq.  Not tqZ: this layer writes the 60 copy columns, which the
zeroed verdict rows hold at 0, so those rows change here by design (the record); the block check is about the ordinary rows.
The key rows (2^-3 v40 - e_1/2) stay below the joint paper's 2^14, so the plain check applies.
-/
import TM.Look.Data.L10
import TM.Look.Veto40
import Cert.BlockFinal

open NetSem NetSem2

namespace TM.Look.Chk.L10

open TM.Parse TM.Look Cert Models.Qwen3_4B

theorem fast : fastChk TM.Look.Data.L10.B tq 2560 Kn40 64 98318 ks40 = true := by decide +kernel

theorem chk : blockChkB TM.Look.Data.L10.B vq40 tq 2560 Kn40 64 12 = true := fastChk_sound fast vsum40 veto40_ks

theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns 2560) (hmsz : Sz2 Ns (2 * 64))
    (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560)) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560))
    (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64)) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728)) :
    BlockOK Ws Ns (layerOf TM.Look.Data.L10.B vq40 2560 32 8 64 9728)
      ((TM.Look.Data.L10.B.bN : ℝ) / TM.Look.Data.L10.B.bD) (vecV vq40 2560) ((Kn40 : ℝ) / 2 ^ 64) (rowE tq 2560) :=
  blockOK_of_chk chk (by decide) (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

end TM.Look.Chk.L10

#print axioms TM.Look.Chk.L10.chk
#print axioms TM.Look.Chk.L10.block_ok
