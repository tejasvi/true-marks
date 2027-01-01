/-
TM.HostFactsReal: the host facts of the interface (version 1.3) for the real table of Qwen3-4B and the true-marks file's new
rows.  The host's embedding table is the table `Models.Qwen3_4B.E` of the joint paper's table certificate (its rows are the
bytes of model.embed_tokens.weight, sha256 eabe5625...); the certificates of the table (`table_ok`), of v40 (`v40_ok`) and of
the copy head's source columns (`src_ok`) are kernel checks over every row (Models.Qwen3_4B.Main, Models.Qwen3_4B.V40.Main40).
-/
import TM.HostFacts
import Models.Qwen3_4B.V40.Main40

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM

open Cert Models.Qwen3_4B

/-- v40 as the certificate packs it is the interface's v40 -/
theorem q40_fld_chk : (List.range 2560).all (fun c => Cert.fld V40.q40 c == if c ∈ Q4.v40Cols then Cert.fld vq c else 0) = true := by
  decide +kernel

theorem vecV_q40 (c : Fin dq) : vecV V40.q40 2560 c = veto40 c := by
  have h := List.all_eq_true.mp q40_fld_chk c.val (List.mem_range.mpr c.isLt)
  simp only [beq_iff_eq] at h
  unfold veto40 vetoFull vecV
  split_ifs at h with hc
  · rw [if_pos hc, h]
  · rw [if_neg hc, h]
    unfold vdec; simp

/-- the certificate's margin of v40 is at least K40 -/
theorem K40_le_Kn40 : K40 ≤ (V40.Kn40 : ℝ) / 2 ^ 64 := by
  unfold K40 V40.Kn40
  rw [le_div_iff₀ (by positivity)]
  norm_num

/-- the copy head's source columns of the certificate are those of the interface -/
theorem srcCols_eq : V40.srcCols = 17 :: Q4.colDF :: (Q4.colDB ++ Q4.colDV) := by decide

theorem ord_iff (t : Fin V) : ord t ↔ t.val ≠ 151669 := by
  unfold ord mk; simp

/-- **the host facts for the real table**: a host whose embedding table is the certified table of Qwen3-4B, whose heads read
the groups h / 4, with the file's new rows (MARK's row, PYES on YES and GIVEN, the host's row 902 on NO) -/
theorem hostFacts_real (host : Net Vq dq Hq Gq mq Fq) (rowE' : Fin Vq → Fin dq → B16)
    (hemb : ∀ t : Fin Vq, host.emb t = Models.Qwen3_4B.E t)
    (hgrp : host.grp = grp4)
    (hmark : ∀ c : Fin dq, rowE' q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : rowE' q4.YES = rowE TM.Parse.PYES 2560) (hgiven : rowE' q4.GIVEN = rowE TM.Parse.PYES 2560)
    (hno : rowE' q4.NO = host.emb ⟨902, by decide⟩) :
    HostFacts host rowE' := by
  have heps : ((en : ℕ) : ℝ) / ((ed : ℕ) : ℝ) = 1 / 1000000 := by unfold en ed; norm_num
  have hT : TableOK host.emb (fun t => t.val ≠ 151669) (1 / 1000000) (vecV vq 2560) ((Kn : ℝ) / 2 ^ 64) (rowE tq 2560) := by
    have h := table_ok
    rw [heps] at h
    refine ⟨fun t ht c => ?_, fun t ht => ?_⟩
    · rw [hemb t]; exact h.emb t ((ord_iff t).mpr ht) c
    · rw [hemb t]; exact h.veto t ((ord_iff t).mpr ht)
  have h40 : ∀ t : Fin Vq, t.val ≠ 151669 → VetoMargin veto40 K40 (host.emb t) := by
    intro t ht
    have h := V40.v40_ok t ((ord_iff t).mpr ht)
    rw [heps] at h
    rw [hemb t]
    have hr := rho_pos (by norm_num : (0 : ℝ) < 1 / 1000000) (Models.Qwen3_4B.E t)
    have hK := K40_le_Kn40
    show ∑ c, veto40 c * (Models.Qwen3_4B.E t c).val + (∑ c, |veto40 c * (Models.Qwen3_4B.E t c).val|) / 100 ≤
      -K40 * rho (1 / 1000000) (Models.Qwen3_4B.E t)
    simp only [← vecV_q40]
    have : -((V40.Kn40 : ℝ) / 2 ^ Ks) * rho (1 / 1000000) (Models.Qwen3_4B.E t) ≤ -K40 * rho (1 / 1000000) (Models.Qwen3_4B.E t) := by
      unfold Ks; nlinarith
    exact h.trans this
  have hsrc : ∀ t : Fin Vq, t.val ≠ 151669 → ∀ c ∈ 17 :: Q4.colDF :: (Q4.colDB ++ Q4.colDV),
      |at' (host.emb t) c| ≤ 6 * rho (1 / 1000000) (host.emb t) := by
    intro t ht c hc
    rw [← srcCols_eq] at hc
    have hlt : c < 2560 := by
      have := List.all_eq_true.mp (show V40.srcCols.all (fun c => decide (c < 2560)) = true by decide) c hc
      simpa using this
    have h := V40.src_ok t ((ord_iff t).mpr ht) ⟨c, hlt⟩ hc
    rw [hemb t]
    unfold at'
    rw [dif_pos hlt]
    exact h
  exact hostFacts_file host rowE' hT h40 hsrc hgrp hmark hyes hgiven hno

end TM
