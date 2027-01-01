/-
Cert.BlockSum: sums over a row of a checked matrix.
-/
import Cert.BlockSpec

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

/-- the veto's sizes summed over the first 2^K channels -/
def vSum (vq K : Nat) : Nat := rangeSum (fun c => fld vq c % 32768) K 0

theorem abs_vInt (vq c : Nat) : |(vInt vq c : ℝ)| = ((fld vq c % 32768 : Nat) : ℝ) := by
  unfold vInt
  split_ifs
  · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity)]

theorem sum_abs_vInt_le (vq K d : Nat) (hK : d ≤ 2 ^ K) : ∑ c : Fin d, |(vInt vq c : ℝ)| ≤ (vSum vq K : ℝ) := by
  simp only [abs_vInt]
  rw [Fin.sum_univ_eq_sum_range (fun c => ((fld vq c % 32768 : Nat) : ℝ)) d, vSum, rangeSum_eq]
  push_cast
  simp only [zero_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun _ _ _ => by positivity)

theorem encB_eq_bv (z k : Int) : encB z k = bv (encode z k) := rfl

/-- an upper bound of the sum of the sizes of row i, in units of 2^-300 (veto exponents must be at least -300) -/
def rowBound (rows : List RowSpec) (vq K i : Nat) : Nat :=
  match rows.find? (fun r => r.i == i) with
  | none => 0
  | some r => restSum r.rest + match r.vexp with
    | none => 0
    | some k => vSum vq K * 2 ^ (k + 300).toNat

theorem sum_bentry_le {rows : List RowSpec} {vq K d : Nat} (hK : d ≤ 2 ^ K) (h : (rows.all fun r => rowChkB vq K r) = true)
    (hk : (rows.all fun r => match r.vexp with | none => true | some k => decide (-300 ≤ k)) = true) (i : Nat) :
    ∑ c : Fin d, |(bentry rows vq i c).val| ≤ (rowBound rows vq K i : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  unfold bentry rowBound entryBits
  cases hf : rows.find? (fun r => r.i == i) with
  | none => simp [bv_zero, NetSem2.val_zero16]
  | some r =>
    simp only
    have hr' := List.all_eq_true.mp h r (find_mem hf)
    have hk' := List.all_eq_true.mp hk r (find_mem hf)
    unfold rowChkB at hr'
    simp only [Bool.and_eq_true] at hr'
    obtain ⟨h1, h2⟩ := hr'
    cases hkk : r.vexp with
    | none =>
      simp only
      calc ∑ c : Fin d, |(bv (restAt r.rest c)).val| ≤ (restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ) := sum_restAt_le r.rest d Finset.univ
        _ = ((restSum r.rest + 0 : ℕ) : ℝ) * (2:ℝ) ^ (-300:ℤ) := by simp
    | some k =>
      simp only
      rw [hkk] at h2 hk'
      simp only [decide_eq_true_eq] at hk'
      have hval : ∀ c : Fin d, |(bv (if fld vq c % 32768 = 0 then restAt r.rest c else encode (vInt vq c) k)).val| ≤
          |(bv (restAt r.rest c)).val| + |(vInt vq c : ℝ)| * (2:ℝ) ^ k := by
        intro c
        have hn := abs_nonneg (bv (restAt r.rest c)).val
        split_ifs with hv
        · have : 0 ≤ |(vInt vq c : ℝ)| * (2:ℝ) ^ k := by positivity
          linarith
        · have := allBelow_spec _ K 0 h2 c (lt_of_lt_of_le c.isLt hK)
          simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at this
          rcases this with h3 | h3
          · exact absurd h3 hv
          · have h4 := (encode_val _ _ h3).2
            rw [encB_eq_bv] at h4
            rw [h4, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ k)]
            linarith
      calc ∑ c : Fin d, |(bv (if fld vq c % 32768 = 0 then restAt r.rest c else encode (vInt vq c) k)).val|
          ≤ ∑ c : Fin d, (|(bv (restAt r.rest c)).val| + |(vInt vq c : ℝ)| * (2:ℝ) ^ k) := Finset.sum_le_sum fun c _ => hval c
        _ = ∑ c : Fin d, |(bv (restAt r.rest c)).val| + (∑ c : Fin d, |(vInt vq c : ℝ)|) * (2:ℝ) ^ k := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ (restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ) + (vSum vq K : ℝ) * (2:ℝ) ^ k :=
            add_le_add (sum_restAt_le r.rest d Finset.univ) (mul_le_mul_of_nonneg_right (sum_abs_vInt_le vq K d hK) (by positivity))
        _ = ((restSum r.rest + vSum vq K * 2 ^ (k + 300).toNat : ℕ) : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
            push_cast
            have e : (2:ℝ) ^ k = (2:ℝ) ^ ((k + 300).toNat : ℕ) * (2:ℝ) ^ (-300:ℤ) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; omega
            rw [e]; ring

/-- a row with veto exponent k: its distance from 2^k times the veto is at most the size of its rest -/
theorem sum_bentry_sub_le {rows : List RowSpec} {vq K d : Nat} (hK : d ≤ 2 ^ K) (h : (rows.all fun r => rowChkB vq K r) = true)
    {i : Nat} {r : RowSpec} {k : Int} (hr : rows.find? (fun r => r.i == i) = some r) (hkk : r.vexp = some k) :
    ∑ c : Fin d, |(bentry rows vq i c).val - (2:ℝ) ^ k * vecV vq d c| ≤ (restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  have hr' := List.all_eq_true.mp h r (find_mem hr)
  unfold rowChkB at hr'
  simp only [Bool.and_eq_true] at hr'
  obtain ⟨h1, h2⟩ := hr'
  rw [hkk] at h2
  have hval : ∀ c : Fin d, |(bentry rows vq i c).val - (2:ℝ) ^ k * vecV vq d c| ≤ |(bv (restAt r.rest c)).val| := by
    intro c
    unfold bentry entryBits vecV
    rw [hr, vdec_eq_vInt]
    simp only [hkk]
    split_ifs with hv
    · have h0 : vInt vq c = 0 := by unfold vInt; rw [hv]; split_ifs <;> simp
      rw [h0]; simp
    · have := allBelow_spec _ K 0 h2 c (lt_of_lt_of_le c.isLt hK)
      simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h3 | h3
      · exact absurd h3 hv
      · have h4 := (encode_val _ _ h3).2
        rw [encB_eq_bv] at h4
        rw [h4, mul_comm, sub_self, abs_zero]; exact abs_nonneg _
  calc ∑ c : Fin d, |(bentry rows vq i c).val - (2:ℝ) ^ k * vecV vq d c| ≤ ∑ c : Fin d, |(bv (restAt r.rest c)).val| :=
        Finset.sum_le_sum fun c _ => hval c
    _ ≤ (restSum r.rest : ℝ) * (2:ℝ) ^ (-300:ℤ) := sum_restAt_le r.rest d Finset.univ

end Cert
