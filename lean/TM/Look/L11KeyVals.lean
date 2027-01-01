/-
TM.Look.L11KeyVals: the QK-normed keys of layer 11 at a MARK and at a YES or GIVEN row with a record, as intervals (the key gain
is 1, so the norm is within 1/200 of the raw entry over the scale, `norm_one2`):
* at a MARK: the indicator dimensions in [3.55, 3.6] (8 / sqrt 5 = 3.5777), every other dimension at most 2^-15 in size;
* at a record of the name n: the content dimensions in +-[1.69, 1.72] by the code bits of n ((127/128) / 0.58172 = 1.7056),
  every other dimension at most 2^-15 in size.
-/
import TM.Look.L11Key

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

theorem val_0x3f00 : (bv 0x3f00).val = 1 / 2 := by
  rw [val_bits _ (2 ^ 132) (by decide)]; norm_num

theorem val_0x3580 : (bv 0x3580).val = (2 : ℝ) ^ (-20 : ℤ) := by
  rw [val_bits _ (2 ^ 113) (by decide)]; norm_num

/-- the gain of layer 11's keys: 1 in every dimension -/
theorem kn_val (d : HD mq) : (A11.kn d).fin ∧ (A11.kn d).val = 1 := by
  show (bv (B.kn.getD (flatF d) 0)).fin ∧ (bv (B.kn.getD (flatF d) 0)).val = 1
  have hlt : flatF d < 128 := by
    obtain ⟨h, i⟩ := d; unfold flatF; have := h.isLt; have := i.isLt; simp only [mq] at *; omega
  rw [kn_eq, List.getD_eq_getElem _ _ (by simp; exact hlt), List.getElem_replicate]
  exact Cert.bv_one

theorem sum64' (a b c0 : ℝ) :
    ∑ i : Fin mq, (if 42 ≤ i.val then a else if 37 ≤ i.val then b else if i.val = 0 then c0 else 0) =
      22 * a + 5 * b + c0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 42 ≤ i then a else if 37 ≤ i then b else if i = 0 then c0 else 0) 64]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem sumHD' (a b c0 : ℝ) :
    ∑ d : HD mq, (if 42 ≤ d.2.val then a else if 37 ≤ d.2.val then b else if d.2.val = 0 then c0 else 0) =
      2 * (22 * a + 5 * b + c0) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun (x : Fin 2) _ => sum64' a b c0]
  simp
  ring

/-- the raw key at a MARK: 8 at the indicator dimensions, 2^-16 in pair 0, 0 elsewhere -/
noncomputable def rKM (d : HD mq) : ℝ :=
  if 42 ≤ d.2.val then 0 else if 37 ≤ d.2.val then 8 else if d.2.val = 0 then (2 : ℝ) ^ (-16 : ℤ) else 0

-- the columns 10 and 17 and the copy columns are no columns of v40
set_option exponentiation.threshold 50000 in
theorem not_v40_10 : fld TM.Look.vq40 10 % 32768 = 0 := by decide
set_option exponentiation.threshold 50000 in
theorem not_v40_17 : fld TM.Look.vq40 17 % 32768 = 0 := by decide
set_option exponentiation.threshold 50000 in
theorem not_v40_copy : (List.range 60).all (fun i => fld TM.Look.vq40 (cCopy i) % 32768 == 0) = true := by decide

theorem not_v40_copy' (i : ℕ) (hi : i < 60) : fld TM.Look.vq40 (cCopy i) % 32768 = 0 := by
  have := List.all_eq_true.mp not_v40_copy i (List.mem_range.mpr hi)
  simpa using this

theorem copy_ltK (i : ℕ) (hi : i < 60) : cCopy i < 2560 := by
  have h : (List.range 60).all (fun i => decide (cCopy i < 2560)) = true := by decide
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

theorem v40_veto : Q4.v40Cols.all (fun c => Q4.vetoSupport.contains c && !(Q4.colCopy.contains c) &&
    !(payloadCols.contains c) && decide (c < 2560)) = true := by decide

/-- **the raw key at a MARK row after layer 10** -/
theorem rawK_mark (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (j : Fin T) {pl : Option (TM.System1.Line Nm)}
    (hP : ParseRow pl (x j)) (hM : Mark10 (x j) (y j)) (g : Fin Gq) (hg : g.val < 4) (d : HD mq) :
    (rawK K y (g, j) d).fin ∧ (rawK K y (g, j) d).val = rKM d := by
  have hw1 : ∀ c, (A11.n1 c).fin ∧ (A11.n1 c).val = 1 := fun c => Cert.bv_one
  have hsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hN := mark10_norm16 hK hsz hw1 x y j hP hM
  have ha : ∀ c, (K.norm A11.n1 y j c).fin := fun c => (hN c).1
  have hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0 := by
    intro c hc
    have h := List.all_eq_true.mp v40_veto c.val hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    have hnc : c.val ∉ Q4.colCopy := fun hm => by rw [List.contains_iff_mem.mpr hm] at h2; exact Bool.noConfusion h2
    have hnp : c.val ∉ payloadCols := fun hm => by rw [List.contains_iff_mem.mpr hm] at h3; exact Bool.noConfusion h3
    have hy : (y j c).val = 0 := by
      rw [hM.keep c hnc hnp, ← L11.at'_fin]
      exact hP.veto c.val (List.contains_iff_mem.mp h1)
    exact (hN c).2.1 hy
  obtain ⟨h, i⟩ := d
  have hi : i.val < 64 := i.isLt
  have hs := kSpec_at g.val h.val i.val h.isLt hi
  have hanc : ∀ a : ℕ, a ∈ Q4.anchors → ∀ ha' : a < 2560, (K.norm A11.n1 y j ⟨a, ha'⟩).val = 16 := by
    intro a hma ha'
    have hy : (y j ⟨a, ha'⟩).val = 1 := by
      have h := List.all_eq_true.mp anc_not_copy a hma
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [hM.keep ⟨a, ha'⟩ (fun hm => by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1)
        (fun hm => by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.2)]
      have := hP.anchors a hma
      rwa [show a = (⟨a, ha'⟩ : Fin dq).val from rfl, L11.at'_fin] at this
    rw [(hN _).2.2 _ val_16.2.1 val_16.2.2 (by rw [hy, val_16.1]; ring), val_16.1]
  by_cases h42 : 42 ≤ i.val
  · rw [if_pos h42] at hs
    have hb : 2 + (i.val - 42) < 60 := by omega
    set c0 : Fin dq := ⟨cCopy (2 + (i.val - 42)), copy_ltK _ hb⟩
    have hy : (y j c0).val = 0 := hM.erased c0 (Or.inl (by
      show cCopy (2 + (i.val - 42)) ∈ Q4.colCopy
      have h60 : Q4.colCopy.length = 60 := by decide
      unfold cCopy; rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _))
    have r := rawK_one hK y j g hg (h, i) ha hv c0 0x4180 hs (not_v40_copy' _ hb) 0 0 (by norm_num) (by norm_num)
      (by norm_num) (by rw [(hN c0).2.1 hy]; norm_num) (Or.inl (by rw [(hN c0).2.1 hy, mul_zero]))
    refine ⟨r.1, ?_⟩; rw [r.2]; unfold rKM; rw [if_pos h42]; norm_num
  · by_cases h37 : 37 ≤ i.val
    · rw [if_neg h42, if_pos h37] at hs
      have r := rawK_one hK y j g hg (h, i) ha hv ⟨17, by decide⟩ 0x3f00 hs not_v40_17 8 0 (by norm_num) (by norm_num)
        (by norm_num) (by rw [val_0x3f00, hanc 17 (by decide) (by decide)]; norm_num)
        (by right; refine ⟨Or.inr (by rw [val_0x3f00]; norm_num), Or.inr (by rw [hanc 17 (by decide) (by decide)]; norm_num)⟩)
      refine ⟨r.1, ?_⟩; rw [r.2]; unfold rKM; rw [if_neg h42, if_pos h37]; norm_num
    · by_cases h0 : i.val = 0
      · rw [if_neg h42, if_neg h37, if_pos h0] at hs
        have r := rawK_one hK y j g hg (h, i) ha hv ⟨10, by decide⟩ 0x3580 hs not_v40_10 1 (-16) (by norm_num)
          (by norm_num) (by norm_num)
          (by rw [val_0x3580, hanc 10 (by decide) (by decide)]; norm_num)
          (by
            right; refine ⟨Or.inr (by rw [val_0x3580]; norm_num), Or.inr (by rw [hanc 10 (by decide) (by decide)]; norm_num)⟩)
        refine ⟨r.1, ?_⟩; rw [r.2]; unfold rKM; rw [if_neg h42, if_neg h37, if_pos h0]; norm_num
      · rw [if_neg h42, if_neg h37, if_neg h0] at hs
        have r := rawK_none hK y j g hg (h, i) ha hv hs
        refine ⟨r.1, ?_⟩; rw [r.2]; unfold rKM; rw [if_neg h42, if_neg h37, if_neg h0]

/-! ## Normalised keys: intervals from the raw keys and the scale -/

/-- an interval for a normed entry of weight 1: within 1/200 of raw / rho -/
theorem interval_pos {raw ρ L U k t : ℝ} (hraw : 0 ≤ raw) (hL : 0 < L) (hLρ : L ≤ ρ) (hρU : ρ ≤ U)
    (hk : |k - raw / ρ| ≤ |raw / ρ| / 200 + t) : raw / U * (199 / 200) - t ≤ k ∧ k ≤ raw / L * (201 / 200) + t := by
  have hρ : 0 < ρ := lt_of_lt_of_le hL hLρ
  have hU : 0 < U := lt_of_lt_of_le hρ hρU
  have h0 : 0 ≤ raw / ρ := div_nonneg hraw hρ.le
  rw [abs_of_nonneg h0] at hk
  have h1 : raw / U ≤ raw / ρ := div_le_div_of_nonneg_left hraw hρ hρU
  have h2 : raw / ρ ≤ raw / L := div_le_div_of_nonneg_left hraw hL hLρ
  rw [abs_le] at hk
  constructor <;> nlinarith

/-- the normed key entry at a row is within 1/200 of the raw entry over the scale -/
theorem keyN_near {K : Kernel} (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (d : HD mq)
    (hraw : ∀ d, (rawK K y (g, j) d).fin) (hrawb : ∀ d, |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (56:ℤ)) :
    (keyN K y (g, j) d).fin ∧ |(keyN K y (g, j) d).val - (rawK K y (g, j) d).val / rho (1 / 1000000) (rawK K y (g, j))| ≤
      |(rawK K y (g, j) d).val / rho (1 / 1000000) (rawK K y (g, j))| / 200 + (2:ℝ) ^ (-134:ℤ) := by
  have hsz : Sz2 (normLens dq mq) (Fintype.card (HD mq)) := ⟨by simp [HD, mq], by simp [normLens, HD, dq, mq]⟩
  obtain ⟨h1, -, h3⟩ := norm_one2 hK.toOk2 (by norm_num) A11.kn (rawK K y) (g, j) d (kn_val d) hraw hrawb hsz
  exact ⟨h1, h3⟩

/-- **the normed keys at a MARK row after layer 10**: the indicator dimensions in [3.55, 3.6], every other dimension at most
2^-15 in size -/
theorem keyN_mark {K : Kernel} (hK : KR3 K) {T : ℕ} (x y : Fin T → Fin dq → B16) (j : Fin T)
    {pl : Option (TM.System1.Line Nm)} (hP : ParseRow pl (x j)) (hM : Mark10 (x j) (y j)) (g : Fin Gq) (hg : g.val < 4)
    (d : HD mq) :
    (keyN K y (g, j) d).fin ∧
      (if 37 ≤ d.2.val ∧ d.2.val < 42 then 355 / 100 ≤ (keyN K y (g, j) d).val ∧ (keyN K y (g, j) d).val ≤ 36 / 10
       else |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (-15:ℤ)) := by
  have hraw := rawK_mark hK x y j hP hM g hg
  have hrawb : ∀ d, |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d => by
    rw [(hraw d).2]; unfold rKM; split_ifs <;> norm_num
  have hsum : ∑ d, (rawK K y (g, j) d).val ^ 2 = 640 + (2:ℝ) ^ (-31:ℤ) := by
    rw [Finset.sum_congr rfl fun d _ => by
      rw [(hraw d).2, show rKM d ^ 2 = (if 42 ≤ d.2.val then 0 else if 37 ≤ d.2.val then 64 else
        if d.2.val = 0 then (2:ℝ) ^ (-32:ℤ) else 0) by unfold rKM; split_ifs <;> norm_num], sumHD']
    norm_num
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ2 := rho_sq heps (rawK K y (g, j))
  rw [hsum, card_HD] at hρ2
  have hρpos := rho_pos heps (rawK K y (g, j))
  set ρ := rho (1 / 1000000) (rawK K y (g, j)) with hρ
  have hL : (22360679 / 10000000 : ℝ) ≤ ρ := by
    have h : (22360679 / 10000000 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  have hU : ρ ≤ 22360683 / 10000000 := by
    have h : ρ ^ 2 ≤ (22360683 / 10000000 : ℝ) ^ 2 := by rw [hρ2]; norm_num
    exact (pow_le_pow_iff_left₀ hρpos.le (by norm_num) two_ne_zero).1 h
  obtain ⟨hk, hnear⟩ := keyN_near hK y j g d (fun d => (hraw d).1) hrawb
  refine ⟨hk, ?_⟩
  rw [(hraw d).2] at hnear
  obtain ⟨h, i⟩ := d
  by_cases hI : 37 ≤ i.val ∧ i.val < 42
  · rw [if_pos hI]
    have hv : rKM (h, i) = 8 := by unfold rKM; rw [if_neg (show ¬ 42 ≤ i.val by omega), if_pos hI.1]
    rw [hv] at hnear
    obtain ⟨a1, a2⟩ := interval_pos (by norm_num) (by norm_num) hL hU hnear
    have t1 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 10 ^ 30 := by norm_num
    constructor
    · refine le_trans ?_ a1; norm_num
    · refine le_trans a2 ?_; norm_num
  · rw [if_neg hI]
    have hv : |rKM (h, i)| ≤ (2:ℝ) ^ (-16:ℤ) := by
      unfold rKM
      by_cases a : 42 ≤ i.val
      · simp [a]
      · have b : ¬ 37 ≤ i.val := fun b => hI ⟨b, by omega⟩
        simp only [a, b, if_false]
        split_ifs <;> norm_num
    have hnear' : |(keyN K y (g, j) (h, i)).val| ≤ (2:ℝ) ^ (-16:ℤ) / ρ * (201 / 200) + (2:ℝ) ^ (-134:ℤ) := by
      have e1 : |rKM (h, i) / ρ| ≤ (2:ℝ) ^ (-16:ℤ) / ρ := by
        rw [abs_div, abs_of_pos hρpos]; exact div_le_div_of_nonneg_right hv hρpos.le
      have := abs_sub_abs_le_abs_sub (keyN K y (g, j) (h, i)).val (rKM (h, i) / ρ)
      linarith
    refine hnear'.trans ?_
    have e2 : (2:ℝ) ^ (-16:ℤ) / ρ ≤ (2:ℝ) ^ (-16:ℤ) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith)
    have t1 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 10 ^ 30 := by norm_num
    have e3 : (2:ℝ) ^ (-16:ℤ) / 2 * (201 / 200) + 1 / 10 ^ 30 ≤ (2:ℝ) ^ (-15:ℤ) := by norm_num
    nlinarith

end TM.Look.L11
