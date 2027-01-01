/-
TM.HostFacts: the host facts of the interface (`TM.HostFacts`, version 1.3) for the input rows of the true-marks file.

The file's input rows are the host's table on every token that is not new, the zeroed row PYES (TM.Parse.Rows) on YES and
GIVEN, and the host's row of token 902 on NO; MARK's row is excluded.  `hostFacts_file` derives the host facts from:
* the joint paper's table certificate for the host's table (`TableOK` with the veto vq, the margin Kn / 2^64 and the thresholds
  tq on every token but 151669), a theorem of the joint paper's certificate modules;
* the sparse veto v40 with the margin K40, and the bound 6 rho on the copy head's 60 source columns, on every host row but
  151669: certificates of the same kind (Models.Qwen3_4B.V40);
* the host's key-value groups (head h reads group h / 4) and MARK's input row (1.0 at the anchors, +0 elsewhere);
* kernel checks of PYES and of the thresholds, proven here.
-/
import TM.Interface
import TM.Parse.TableFile

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM

open Cert Models.Qwen3_4B

/-! ## 1. Kernel checks of the rows and the thresholds -/

/-- the thresholds of the interface are TM.Parse.tqZ -/
theorem q4_tqZ : Q4.tqZ = TM.Parse.tqZ := by decide

/-- PYES keeps the full veto with the margin 39,000 (39,138.9 measured) -/
theorem yes39_chk : rowChk TM.Parse.PYES vq TM.Parse.tqZ 2560 (39000 * 2 ^ 64) 64 1 1000000 = true := by decide +kernel

/-- every threshold of the joint certificate is at least 2^-126 in size (its magnitude field at least 2^7) -/
theorem tq_mag_chk : (List.range 2560).all (fun c => Nat.ble 128 (magOf (fld tq c))) = true := by decide +kernel

/-- every entry of PYES is 0 or at least 2^-126 in size -/
theorem pyes_mag_chk :
    (List.range 2560).all (fun c => magOf (fld TM.Parse.PYES c) == 0 || Nat.ble 128 (magOf (fld TM.Parse.PYES c))) = true := by
  decide +kernel

theorem two_pow_m126 : (2 : ℝ) ^ (-126 : ℤ) = 128 * (2 : ℝ) ^ (-133 : ℤ) := by
  rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

theorem tq_abs_ge (c : Fin 2560) : (2 : ℝ) ^ (-126 : ℤ) ≤ |(rowE tq 2560 c).val| := by
  have h := List.all_eq_true.mp tq_mag_chk c.val (List.mem_range.mpr c.isLt)
  simp only [Nat.ble_eq] at h
  rw [abs_val_rowE, two_pow_m126]
  have : (128 : ℝ) ≤ magOf (fld tq c.val) := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem pyes_normal (c : Fin 2560) :
    (rowE TM.Parse.PYES 2560 c).val = 0 ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |(rowE TM.Parse.PYES 2560 c).val| := by
  have h := List.all_eq_true.mp pyes_mag_chk c.val (List.mem_range.mpr c.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with h | h
  · left
    have h1 := abs_val_rowE TM.Parse.PYES 2560 c
    rw [h, Nat.cast_zero, zero_mul] at h1
    exact abs_eq_zero.mp h1
  · right
    rw [abs_val_rowE, two_pow_m126]
    have : (128 : ℝ) ≤ magOf (fld TM.Parse.PYES c.val) := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-- the interface's thresholds are at most the joint certificate's -/
theorem thrZ_le (c : Fin dq) : |(thrZ c).val| ≤ |(rowE tq 2560 c).val| := by
  have := TM.Parse.thr_le c
  unfold thrZ
  rw [q4_tqZ]
  exact this

/-! ## 2. The margins -/

theorem Kv_eq : Kv = (TM.Parse.Kh : ℝ) / 2 ^ 64 := by
  unfold Kv
  have h2 : ((2 * TM.Parse.Kh : ℕ) : ℝ) = (Kn : ℝ) := by exact_mod_cast TM.Parse.two_Kh
  push_cast at h2
  rw [← h2]
  ring

theorem eps_eq : ((1 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = 1 / 1000000 := by norm_num

/-! ## 3. Plain rows -/

/-- the plain row of a host row, from the joint certificate -/
theorem plain_of_table {E : Fin Vq → Fin dq → B16}
    (hT : TableOK E (fun t => t.val ≠ 151669) (1 / 1000000) (vecV vq 2560) ((Kn : ℝ) / 2 ^ 64) (rowE tq 2560))
    (t : Fin Vq) (ht : t.val ≠ 151669) : PlainRow (E t) := by
  have hK : Kv ≤ (Kn : ℝ) / 2 ^ 64 := by
    unfold Kv
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    norm_num
  refine ⟨fun c => (hT.emb t ht c).1, fun c => (hT.emb t ht c).2.2.1, fun c => (hT.emb t ht c).2.1,
    fun c => Or.inr ((tq_abs_ge c).trans (hT.emb t ht c).2.2.2), ?_, fun c => (thrZ_le c).trans (hT.emb t ht c).2.2.2⟩
  have hv := hT.veto t ht
  have hr := rho_pos (by norm_num : (0 : ℝ) < 1 / 1000000) (E t)
  show ∑ c, vecV vq dq c * (E t c).val + (∑ c, |vecV vq dq c * (E t c).val|) / 100 ≤ -Kv * rho (1 / 1000000) (E t)
  nlinarith

/-- the plain row PYES of YES and GIVEN, from the kernel check `rowChk_sound` -/
theorem plain_pyes : PlainRow (rowE TM.Parse.PYES 2560) := by
  obtain ⟨hE, hV⟩ := rowChk_sound (P := TM.Parse.PYES) (Q := vq) (R := TM.Parse.tqZ) (d := 2560) (Kn := TM.Parse.Kh)
    (Ks := 64) (enum := 1) (eden := 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    TM.Parse.yes_chk
  refine ⟨fun c => (hE c).1, fun c => (hE c).2.2.1, fun c => (hE c).2.1, pyes_normal, ?_, fun c => ?_⟩
  · show ∑ c, vecV vq dq c * (rowE TM.Parse.PYES 2560 c).val + (∑ c, |vecV vq dq c * (rowE TM.Parse.PYES 2560 c).val|) / 100 ≤
      -Kv * rho (1 / 1000000) (rowE TM.Parse.PYES 2560)
    rw [Kv_eq, ← eps_eq]
    exact hV
  · unfold thrZ
    rw [q4_tqZ]
    exact (hE c).2.2.2

/-- PYES keeps the full veto with the margin Kyes -/
theorem yes_margin : VetoMargin vetoFull Kyes (rowE TM.Parse.PYES 2560) := by
  obtain ⟨-, hV⟩ := rowChk_sound (P := TM.Parse.PYES) (Q := vq) (R := TM.Parse.tqZ) (d := 2560) (Kn := 39000 * 2 ^ 64)
    (Ks := 64) (enum := 1) (eden := 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    yes39_chk
  show ∑ c, vecV vq dq c * (rowE TM.Parse.PYES 2560 c).val + (∑ c, |vecV vq dq c * (rowE TM.Parse.PYES 2560 c).val|) / 100 ≤
    -Kyes * rho (1 / 1000000) (rowE TM.Parse.PYES 2560)
  have hK : ((39000 * 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 = Kyes := by unfold Kyes; push_cast; ring
  rw [← hK, ← eps_eq]
  exact hV

/-! ## 4. The host facts of the file -/

/-- **the host facts for the input rows of the true-marks file**: the host's table meets the joint paper's table certificate,
the sparse veto v40 with the margin K40 and the bound 6 rho on the copy head's source columns on every token but 151669; the
host's heads read the groups h / 4; the file's new rows are MARK's row of 1.0 at the anchors, PYES on YES and GIVEN, and the
host's row of token 902 on NO -/
theorem hostFacts_file (host : Net Vq dq Hq Gq mq Fq) (rowE' : Fin Vq → Fin dq → B16)
    (hT : TableOK host.emb (fun t => t.val ≠ 151669) (1 / 1000000) (vecV vq 2560) ((Kn : ℝ) / 2 ^ 64) (rowE tq 2560))
    (h40 : ∀ t : Fin Vq, t.val ≠ 151669 → VetoMargin veto40 K40 (host.emb t))
    (hsrc : ∀ t : Fin Vq, t.val ≠ 151669 → ∀ c ∈ 17 :: Q4.colDF :: (Q4.colDB ++ Q4.colDV),
      |at' (host.emb t) c| ≤ 6 * rho (1 / 1000000) (host.emb t))
    (hgrp : host.grp = grp4)
    (hmark : ∀ c : Fin dq, rowE' q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : rowE' q4.YES = rowE TM.Parse.PYES 2560) (hgiven : rowE' q4.GIVEN = rowE TM.Parse.PYES 2560)
    (hno : rowE' q4.NO = host.emb ⟨902, by decide⟩) :
    HostFacts host rowE' := by
  have hmarkv : ∀ t : Fin Vq, t ≠ q4.MARK → t.val ≠ 151669 := fun t ht h => ht (Fin.ext h)
  have hrow : ∀ t : Fin Vq, t ≠ q4.MARK → (t = q4.YES ∨ t = q4.GIVEN) ∨ t = q4.NO ∨
      inRow host rowE' t = host.emb t := by
    intro t ht
    by_cases hy : t = q4.YES
    · exact Or.inl (Or.inl hy)
    by_cases hg : t = q4.GIVEN
    · exact Or.inl (Or.inr hg)
    by_cases hn : t = q4.NO
    · exact Or.inr (Or.inl hn)
    right; right
    unfold inRow
    apply ite_eq_right
    rintro (h | h | h | h)
    · exact ht h
    · exact hy h
    · exact hn h
    · exact hg h
  have hnew : ∀ t : Fin Vq, (t = q4.YES ∨ t = q4.GIVEN ∨ t = q4.NO) → inRow host rowE' t = rowE' t := by
    intro t ht
    unfold inRow
    apply ite_eq_left
    rcases ht with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t hm hy hg => ?_, fun t hm hy hg => ?_, fun t hm hy hg => ?_, hgrp, hmark⟩
  · rcases hrow t ht with (h | h) | h | h
    · rw [hnew t (Or.inl h), h, hyes]; exact plain_pyes
    · rw [hnew t (Or.inr (Or.inl h)), h, hgiven]; exact plain_pyes
    · rw [hnew t (Or.inr (Or.inr h)), h, hno]; exact plain_of_table hT _ (by decide)
    · rw [h]; exact plain_of_table hT t (hmarkv t ht)
  · rcases ht with h | h
    · rw [hnew t (Or.inl h), h, hyes]; exact yes_margin
    · rw [hnew t (Or.inr (Or.inl h)), h, hgiven]; exact yes_margin
  · rcases hrow t hm with (h | h) | h | h
    · exact absurd h hy
    · exact absurd h hg
    · rw [hnew t (Or.inr (Or.inr h)), h, hno]; exact h40 _ (by decide)
    · rw [h]; exact h40 t (hmarkv t hm)
  · rcases hrow t hm with (h | h) | h | h
    · exact absurd h hy
    · exact absurd h hg
    · rw [hnew t (Or.inr (Or.inr h)), h, hno]; exact hsrc _ (by decide)
    · rw [h]; exact hsrc t (hmarkv t hm)
  · rcases hrow t hm with (h | h) | h | h
    · exact absurd h hy
    · exact absurd h hg
    · rw [hnew t (Or.inr (Or.inr h)), h, hno]; exact fun c => (hT.emb _ (by decide) c).2.2.2
    · rw [h]; exact fun c => (hT.emb t (hmarkv t hm) c).2.2.2

end TM
