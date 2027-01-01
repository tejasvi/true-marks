/- v40 over the embedding table of Qwen3_4B: the veto condition with the sparse veto v40 and the margin Kn40 / 2^64 on every
ordinary token, for the table E of the joint certificate (the same rows). -/
import Models.Qwen3_4B.V40.Table40
import Models.Qwen3_4B.Main

open NetSem NetSem2 B16

namespace Models.Qwen3_4B.V40
open Models.Qwen3_4B

theorem v40_ok : VetoOK E ord ((en:ℝ) / ed) (Cert.vecV q40 dd) ((Kn40:ℝ) / 2 ^ Ks) := fun t ht =>
  (Cert.rowChk_sound (by decide) (by decide) (by decide) (by decide) (by decide) (row40_ok t.val t.isLt ht)).2

/-- the 60 source columns of the copy head are at most 6 rho in size on every ordinary token -/
theorem src_ok (t : Fin V) (ht : ord t) (c : Fin 2560) (hc : c.val ∈ srcCols) :
    |(Cert.rowE (Cert.tblRow chunks 128 t.val) 2560 c).val| ≤ 6 * rho (1 / 1000000) (Cert.rowE (Cert.tblRow chunks 128 t.val) 2560) :=
  srcChk_sound (rowSrc_ok t.val t.isLt ht) c hc

end Models.Qwen3_4B.V40
