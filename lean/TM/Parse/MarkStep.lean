/-
TM.Parse.MarkStep: the up values and hidden values of the units of a parse layer at a MARK row in integer form, equal to the
integer model's (TM.Parse.IntModel.hidI), in the regime.
-/
import TM.Parse.MarkLayer
import Cert.BlockOKThm

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem val_14848 : (bv 14848).val = (2:ℝ) ^ (-11:ℤ) := by
  rw [val_ivb, show ivb 14848 = 2 ^ 122 by decide]
  have h : ((2 ^ 122 : ℤ) : ℝ) = (2:ℝ) ^ (122:ℤ) := by norm_num
  rw [h, ← zpow_add₀ two_ne_zero]
  norm_num

theorem valQ_14848 : valQ 14848 = 1 / 2048 := by
  unfold valQ; rw [show ivb 14848 = 2 ^ 122 by decide]; norm_num

/-- the normalised entry as a real number agrees with the model's xhatQ -/
theorem xhat_cast (z : Fin 2560 → ℤ) (c : Fin 2560) :
    (if c.val ∈ anc then (16:ℝ) else (z c : ℝ) * (2:ℝ) ^ (-10:ℤ)) = ((xhatQ (zN z) c.val : ℚ) : ℝ) := by
  unfold xhatQ
  rw [zN_fin]
  split_ifs
  · norm_num
  · push_cast; rw [show (2:ℝ) ^ (-10:ℤ) = 1 / 1024 by norm_num]; ring

/-- a row of a matrix without veto parts, found for index i: its entries are the rest's -/
theorem bentry_found {rows : List RowSpec} {vq i : Nat} {r : RowSpec} (hn : rows.all noVeto = true)
    (h : rows.find? (fun r => r.i == i) = some r) (c : Nat) : bentry rows vq i c = bv (restAt r.rest c) := by
  rw [bentry_noveto hn, h]

/-- a row index of a matrix without veto parts that has no row: its entries are 0 -/
theorem bentry_none {rows : List RowSpec} {vq i : Nat} (hn : rows.all noVeto = true)
    (h : rows.find? (fun r => r.i == i) = none) (c : Nat) : bentry rows vq i c = 0#16 := by
  rw [bentry_noveto hn, h]; rfl

/-- **the up value of a unit** whose up row is the single entry 2^-11 at the column c0: 2^-11 times the normalised entry -/
theorem up_single (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hun : B.u.all noVeto = true) {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (z : Fin 2560 → ℤ)
    (hb : ∀ c : Fin 2560, (b p c).fin ∧ (b p c).val = if c.val ∈ anc then 16 else (z c : ℝ) * (2:ℝ) ^ (-10:ℤ))
    (hsmall : ∀ c, |z c| ≤ 256) (j : Fin 9728) {r : RowSpec} (hfind : B.u.find? (fun r => r.i == j.val) = some r)
    (c0 : Fin 2560) (hrest : r.rest = [(c0.val, 14848)]) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).fin ∧
      (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hent : ∀ c : Fin 2560, A.u j c = bv (if c.val = c0.val then 14848 else 0) := by
    intro c
    show bentry B.u vq j.val c.val = _
    rw [bentry_found hun hfind, hrest]
    by_cases hc : c.val = c0.val
    · rw [if_pos hc]; simp [restAt, hc]
    · rw [if_neg hc]; simp [restAt, Ne.symm hc]
  have hfin : ∀ c, (A.u j c).fin := by
    intro c; rw [hent c]; split_ifs
    · decide
    · decide
  have hz : ∀ c, c ≠ c0 → (A.u j c).val * (b p c).val = 0 := by
    intro c hc
    rw [hent c, if_neg (fun h => hc (Fin.ext h)), bv_zero, val_zero16, zero_mul]
  have hprod : (A.u j c0).val * (b p c0).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
    rw [hent c0, if_pos rfl, val_14848]
  have hnu : Nrm (A.u j c0) := by
    right; rw [hent c0, if_pos rfl, val_14848, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  by_cases hca : c0.val ∈ anc
  · -- at an anchor: the product is 2^-7
    have hbc : (b p c0).val = 16 := by rw [(hb c0).2, if_pos hca]
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then 1 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-7:ℤ) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true, Int.cast_one, one_mul]
        rw [hprod, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · right; rw [hc]; refine ⟨hnu, ?_⟩
        right; rw [hbc]; norm_num
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = 1 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = 1 := by simp [zu, apply_ite]
      rw [this]; norm_num
    have h := M3.lin_exact_val hK A.u b p j hsg hfin (fun c => (hb c).1) (-7) (by norm_num) (by norm_num) zu hzu hnrm hs2
      (by rw [hs1]; norm_num)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
    norm_num
  · -- elsewhere: the product is z_c0 2^-21
    have hbc : (b p c0).val = (z c0 : ℝ) * (2:ℝ) ^ (-10:ℤ) := by rw [(hb c0).2, if_neg hca]
    let zu : Fin 2560 → ℤ := fun c => if c = c0 then z c0 else 0
    have hzu : ∀ c, (A.u j c).val * (b p c).val = (zu c : ℝ) * (2:ℝ) ^ (-21:ℤ) := by
      intro c
      by_cases hc : c = c0
      · simp only [zu, hc, ite_true]
        rw [hprod, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num
      · simp only [zu, hc, ite_false, Int.cast_zero, zero_mul]; exact hz c hc
    have hnrm : ∀ c, zu c = 0 ∨ (Nrm (A.u j c) ∧ Nrm (b p c)) := by
      intro c
      by_cases hc : c = c0
      · by_cases hz0 : z c0 = 0
        · left; simp only [zu, hc, ite_true, hz0]
        · right; rw [hc]; refine ⟨hnu, ?_⟩
          right; rw [hbc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
          have hz1 : (1:ℝ) ≤ |(z c0 : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
          calc (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 * (2:ℝ) ^ (-10:ℤ) := (one_mul _).symm
            _ ≤ |(z c0 : ℝ)| * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right hz1 (by positivity)
      · left; simp only [zu, hc, ite_false]
    have hs1 : ∑ c, zu c = z c0 := by simp [zu]
    have hs2 : ∑ c, |zu c| ≤ 2 ^ 24 := by
      have : ∑ c, |zu c| = |z c0| := by simp [zu, apply_ite]
      rw [this]; exact (hsmall c0).trans (by norm_num)
    have h := M3.lin_exact_val hK A.u b p j hsg hfin (fun c => (hb c).1) (-21) (by norm_num) (by norm_num) zu hzu hnrm hs2
      (by rw [hs1]; exact hsmall c0)
    refine ⟨h.1, ?_⟩
    rw [h.2, hs1, hbc, mul_comm ((2:ℝ) ^ (-11:ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]
    norm_num

/-- the gate of a unit without a gate row is 0 -/
theorem gate_none (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (hbf : ∀ c, (b p c).fin) (j : Fin 9728)
    (hfind : B.g.find? (fun r => r.i == j.val) = none) :
    IsRound ((0 : ℤ) : ℝ) (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j) := by
  have hent : ∀ c : Fin 2560, (layerOf B vq 2560 32 8 64 9728).g j c = 0#16 := by
    intro c
    show bentry B.g vq j.val c.val = _
    unfold bentry entryBits
    rw [hfind]
    rfl
  obtain ⟨t, ht, hr⟩ := hK.lin_ok (layerOf B vq 2560 32 8 64 9728).g b p j hsg (fun c => by rw [hent c]; decide)
    hbf (by simp only [hent, val_zero16, zero_mul, abs_zero, Finset.sum_const_zero]; positivity)
  rw [ht.zero (fun c => by rw [hent c, val_zero16, zero_mul])] at hr
  simpa using hr

end TM.Parse
