/-
TM.Look.L11KeyRec: the QK-normed keys of layer 11 at a YES or GIVEN row after layer 10, from the normalised row (`YesNorm`'s
facts): 0 on the columns of v40 and at column 17, between 3 and 16/5 at column 10, and at the name copies exactly +-127/2048
(a record) or at most 2^-36 (no record).
* record of the name n': the content dimensions in +-[1.69, 1.72] by the code bits of n', every other dimension at most 2^-15;
* no record: the content and indicator dimensions at most 2^-15, every other dimension at most 1/64.
-/
import TM.Look.L11KeyVals

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-- the raw key entry with one rest product, as a size bound: at most twice the product plus 2^-99 -/
theorem rawK_single_bd (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4) (d : HD mq)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120)
    (hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0)
    (hkb : ∑ c, |(A11.k (g, d) c).val| ≤ (2:ℝ) ^ 24)
    (c0 : Fin dq) (b : ℕ) (hs : kSpec (g.val * 128 + d.1.val * 64 + d.2.val) = [(c0.val, b)])
    (hc0 : fld TM.Look.vq40 c0.val % 32768 = 0) {A : ℝ} (hA : |(bv b).val * (K.norm A11.n1 y j c0).val| ≤ A)
    (hA2 : A ≤ 2 ^ 100) :
    (rawK K y (g, j) d).fin ∧ |(rawK K y (g, j) d).val| ≤ 2 * A + (2:ℝ) ^ (-99:ℤ) := by
  have hw0 : A11.k (g, d) c0 = bv b := by
    rw [k_row g hg d c0, if_pos hc0, hs, restAt_single, if_pos rfl]
  have hp : ∀ c, c ≠ c0 → (A11.k (g, d) c).val * (K.norm A11.n1 y j c).val = 0 := fun c hc => by
    rw [k_row g hg d c]
    split_ifs with h
    · rw [hs, restAt_single, if_neg (fun h' => hc (Fin.ext h'.symm)), val_zero16, zero_mul]
    · rw [hv c (v40_fld c h), mul_zero]
  have hsum : ∑ c, |(A11.k (g, d) c).val * (K.norm A11.n1 y j c).val| = |(bv b).val * (K.norm A11.n1 y j c0).val| := by
    rw [Finset.sum_eq_single c0 (fun c _ hc => by rw [hp c hc, abs_zero]) (fun h => absurd (Finset.mem_univ c0) h), hw0]
  have hsz : ∑ c, (|(A11.k (g, d) c).val| + |(K.norm A11.n1 y j c).val|) ≤ (2:ℝ) ^ (25:ℤ) := by
    rw [Finset.sum_add_distrib]
    have h2 : ∑ c : Fin dq, |(K.norm A11.n1 y j c).val| ≤ ∑ _c : Fin dq, (5120 : ℝ) := Finset.sum_le_sum fun c _ => hab c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have : ((dq : ℕ) : ℝ) * 5120 = 13107200 := by norm_num [dq]
    rw [this] at h2
    have h25 : (2:ℝ) ^ (25:ℤ) = 33554432 := by norm_num
    rw [h25]; norm_num at hkb; linarith
  obtain ⟨h1, h2⟩ := lin_bd2 hK.toOk2 A11.k (K.norm A11.n1 y) j (g, d) sh_k (k_fin g hg d) ha (by rw [hsum]; exact hA) hA2
    (by norm_num) (by norm_num) hsz
  refine ⟨h1, ?_⟩
  have e : ((25:ℤ) - 124) = -99 := by norm_num
  rw [e] at h2
  exact h2

/-- the key row of group g has total size at most 2^24 (the block check) -/
theorem k_rows_bd (g : Fin Gq) (d : HD mq) : ∑ c, |(A11.k (g, d) c).val| ≤ (2:ℝ) ^ 24 := by
  have hdsz : Sz2 (normLens dq mq) 2560 := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hmsz : Sz2 (normLens dq mq) (2 * 64) := ⟨by norm_num, by simp [normLens, dq, mq]⟩
  have hsq : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 32 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsk : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 8 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hso : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 32 × HD 64) :=
    ⟨by simp [Fintype.card_prod, HD], by simp [shapes, Fintype.card_prod, HD, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsg : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 9728) (Fin 2560) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  have hsd : Sh2 (shapes Vq dq Hq Gq mq Fq) (Fin 2560) (Fin 9728) := ⟨by simp, by simp [shapes, Vq, dq, Hq, Gq, mq, Fq]⟩
  exact (TM.Look.Chk.L11.block_ok hdsz hmsz hsq hsk hso hsg hsd).kb (g, d)

/-- **the normed keys at a record row** (YES or GIVEN with the record of the name n') -/
theorem keyN_rec (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120)
    (hz : ∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0)
    (h10 : 3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5) (n' : Nm)
    (hname : ∀ b < 22, at' (K.norm A11.n1 y j) (cCopy (2 + b)) = if codeBitN n' b then 127 / 2048 else -(127 / 2048))
    (d : HD mq) :
    (keyN K y (g, j) d).fin ∧
      (if 42 ≤ d.2.val then 169 / 100 ≤ sgnB (codeBitN n' (d.2.val - 42)) * (keyN K y (g, j) d).val ∧
          sgnB (codeBitN n' (d.2.val - 42)) * (keyN K y (g, j) d).val ≤ 172 / 100
       else |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (-15:ℤ)) := by
  have hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0 := fun c hc => hz c (Or.inl hc)
  -- the raw keys
  have hraw : ∀ d : HD mq, (rawK K y (g, j) d).fin ∧
      (if 42 ≤ d.2.val then (rawK K y (g, j) d).val = sgnB (codeBitN n' (d.2.val - 42)) * (127 / 128)
       else |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (-17:ℤ) ∧ (d.2.val ≠ 0 → (rawK K y (g, j) d).val = 0)) := by
    intro d
    obtain ⟨h, i⟩ := d
    have hi : i.val < 64 := i.isLt
    have hs := kSpec_at g.val h.val i.val h.isLt hi
    by_cases h42 : 42 ≤ i.val
    · rw [if_pos h42] at hs
      have hb : 2 + (i.val - 42) < 60 := by omega
      set c0 : Fin dq := ⟨cCopy (2 + (i.val - 42)), copy_ltK _ hb⟩
      have hc := hname (i.val - 42) (by omega)
      rw [show cCopy (2 + (i.val - 42)) = c0.val from rfl, L11.at'_fin] at hc
      have r := rawK_one hK y j g hg (h, i) ha hv c0 0x4180 hs (not_v40_copy' _ hb)
        (if codeBitN n' (i.val - 42) then 127 else -127) (-7) (by split_ifs <;> norm_num) (by norm_num) (by norm_num)
        (by rw [val_16.1, hc]; split_ifs <;> norm_num)
        (by right; refine ⟨Or.inr (by rw [val_16.1]; norm_num), Or.inr (by rw [hc]; split_ifs <;> norm_num)⟩)
      refine ⟨r.1, ?_⟩
      show if 42 ≤ i.val then _ else _
      rw [if_pos h42, r.2]; unfold sgnB; split_ifs <;> norm_num
    · show _ ∧ if 42 ≤ i.val then _ else _
      rw [if_neg h42]
      by_cases h37 : 37 ≤ i.val
      · rw [if_neg h42, if_pos h37] at hs
        have r := rawK_one hK y j g hg (h, i) ha hv ⟨17, by decide⟩ 0x3f00 hs not_v40_17 0 0 (by norm_num) (by norm_num)
          (by norm_num) (by rw [hz ⟨17, by decide⟩ (Or.inr rfl)]; norm_num)
          (Or.inl (by rw [hz ⟨17, by decide⟩ (Or.inr rfl), mul_zero]))
        refine ⟨r.1, by rw [r.2]; norm_num, fun _ => by rw [r.2]; norm_num⟩
      · by_cases h0 : i.val = 0
        · rw [if_neg h42, if_neg h37, if_pos h0] at hs
          have h10' : |(K.norm A11.n1 y j ⟨10, by decide⟩).val| ≤ 16 / 5 := by
            rw [← L11.at'_fin]; rw [abs_of_nonneg (by linarith [h10.1])]; exact h10.2
          have r := rawK_single_bd hK y j g hg (h, i) ha hab hv (k_rows_bd g (h, i)) ⟨10, by decide⟩ 0x3580 hs not_v40_10
            (A := (2:ℝ) ^ (-20:ℤ) * (16 / 5))
            (by rw [abs_mul, val_0x3580, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left h10' (by positivity))
            (by norm_num)
          exact ⟨r.1, r.2.trans (by norm_num), fun h' => absurd h0 h'⟩
        · rw [if_neg h42, if_neg h37, if_neg h0] at hs
          have r := rawK_none hK y j g hg (h, i) ha hv hs
          refine ⟨r.1, by rw [r.2]; norm_num, fun _ => r.2⟩
  -- the sum of squares of the raw keys, and the scale
  have hsqv : ∀ d : HD mq, (rawK K y (g, j) d).val ^ 2 =
      (if 42 ≤ d.2.val then (127 / 128 : ℝ) ^ 2 else (rawK K y (g, j) d).val ^ 2) := by
    intro d
    have := (hraw d).2
    split_ifs at this ⊢ with h42
    · rw [this, mul_pow, show sgnB (codeBitN n' (d.2.val - 42)) ^ 2 = 1 by unfold sgnB; split_ifs <;> norm_num, one_mul]
    · rfl
  have hlo : (44 * (127 / 128) ^ 2 : ℝ) ≤ ∑ d, (rawK K y (g, j) d).val ^ 2 := by
    have h1 : ∑ d : HD mq, (if 42 ≤ d.2.val then (127 / 128 : ℝ) ^ 2 else if 37 ≤ d.2.val then 0 else
        if d.2.val = 0 then 0 else 0) ≤ ∑ d, (rawK K y (g, j) d).val ^ 2 := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [hsqv d]
      split_ifs <;> first | exact le_rfl | positivity
    rw [sumHD'] at h1
    linarith
  have hhi : ∑ d, (rawK K y (g, j) d).val ^ 2 ≤ 44 * (127 / 128) ^ 2 + 2 * ((2:ℝ) ^ (-17:ℤ)) ^ 2 := by
    have h1 : ∑ d, (rawK K y (g, j) d).val ^ 2 ≤ ∑ d : HD mq, (if 42 ≤ d.2.val then (127 / 128 : ℝ) ^ 2 else
        if 37 ≤ d.2.val then 0 else if d.2.val = 0 then ((2:ℝ) ^ (-17:ℤ)) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [hsqv d]
      have hr := (hraw d).2
      split_ifs at hr ⊢ with h42 h37 h0
      · exact le_rfl
      · rw [hr.2 (by omega)]; norm_num
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr.1 2
      · rw [hr.2 h0]; norm_num
    rw [sumHD'] at h1
    linarith
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ2 := rho_sq heps (rawK K y (g, j))
  rw [card_HD] at hρ2
  have hρpos := rho_pos heps (rawK K y (g, j))
  set ρ := rho (1 / 1000000) (rawK K y (g, j)) with hρ
  have hL : (5817223 / 10000000 : ℝ) ≤ ρ := by
    have h : (5817223 / 10000000 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  have hU : ρ ≤ 5817224 / 10000000 := by
    have h : ρ ^ 2 ≤ (5817224 / 10000000 : ℝ) ^ 2 := by
      rw [hρ2]
      have : ((2:ℝ) ^ (-17:ℤ)) ^ 2 = 1 / 17179869184 := by norm_num
      rw [this] at hhi; nlinarith
    exact (pow_le_pow_iff_left₀ hρpos.le (by norm_num) two_ne_zero).1 h
  have hrawb : ∀ d, |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d => by
    have hr := (hraw d).2
    split_ifs at hr
    · rw [hr, abs_mul, show |sgnB (codeBitN n' (d.2.val - 42))| = 1 by unfold sgnB; split_ifs <;> norm_num]; norm_num
    · exact hr.1.trans (by norm_num)
  obtain ⟨hk, hnear⟩ := keyN_near hK y j g d (fun d => (hraw d).1) hrawb
  rw [← hρ] at hnear
  refine ⟨hk, ?_⟩
  have hr := (hraw d).2
  split_ifs at hr ⊢ with h42
  · -- content: s k within 1/200 of (127/128) / rho
    set s := sgnB (codeBitN n' (d.2.val - 42))
    have hs1 : |s| = 1 := by unfold s sgnB; split_ifs <;> norm_num
    have hss : s * s = 1 := by unfold s sgnB; split_ifs <;> norm_num
    have hnear' : |s * (keyN K y (g, j) d).val - (127 / 128) / ρ| ≤ |(127 / 128) / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := by
      rw [hr] at hnear
      have e1 : s * (keyN K y (g, j) d).val - (127 / 128) / ρ = s * ((keyN K y (g, j) d).val - s * (127 / 128) / ρ) := by
        calc s * (keyN K y (g, j) d).val - (127 / 128) / ρ = s * (keyN K y (g, j) d).val - (s * s) * (127 / 128) / ρ := by
              rw [hss, one_mul]
          _ = s * ((keyN K y (g, j) d).val - s * (127 / 128) / ρ) := by ring
      rw [e1, abs_mul, hs1, one_mul]
      have e2 : |s * (127 / 128) / ρ| = |(127 / 128) / ρ| := by
        rw [mul_div_assoc, abs_mul, hs1, one_mul]
      rw [← e2]; exact hnear
    obtain ⟨a1, a2⟩ := interval_pos (by norm_num) (by norm_num) hL hU hnear'
    constructor
    · refine le_trans ?_ a1; norm_num
    · refine le_trans a2 ?_; norm_num
  · have hb : |(rawK K y (g, j) d).val / ρ| ≤ (2:ℝ) ^ (-17:ℤ) / (5817223 / 10000000) := by
      rw [abs_div, abs_of_pos hρpos]
      exact div_le_div₀ (by positivity) hr.1 (by norm_num) hL
    have := abs_sub_abs_le_abs_sub (keyN K y (g, j) d).val ((rawK K y (g, j) d).val / ρ)
    have hb2 : (2:ℝ) ^ (-17:ℤ) / (5817223 / 10000000) * (201 / 200) + (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-15:ℤ) := by norm_num
    have h1 : |(keyN K y (g, j) d).val| ≤ |(rawK K y (g, j) d).val / ρ| * (201 / 200) + (2:ℝ) ^ (-134:ℤ) := by
      linarith
    have h2 : |(rawK K y (g, j) d).val / ρ| * (201 / 200) ≤ (2:ℝ) ^ (-17:ℤ) / (5817223 / 10000000) * (201 / 200) :=
      mul_le_mul_of_nonneg_right hb (by norm_num)
    exact h1.trans ((add_le_add h2 le_rfl).trans hb2)

/-- **the normed keys at a YES or GIVEN row without a record**: content and indicator dimensions at most 2^-15, the rest at
most 1/64 (the scale is at least 10^-3, from the norm constant) -/
theorem keyN_norec (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (g : Fin Gq) (hg : g.val < 4)
    (ha : ∀ c, (K.norm A11.n1 y j c).fin) (hab : ∀ c, |(K.norm A11.n1 y j c).val| ≤ 5120)
    (hz : ∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0)
    (h10 : 3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5)
    (hsmall : ∀ i < 60, |at' (K.norm A11.n1 y j) (cCopy i)| ≤ (2:ℝ) ^ (-36:ℤ)) (d : HD mq) :
    (keyN K y (g, j) d).fin ∧
      (if 37 ≤ d.2.val then |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (-15:ℤ) else |(keyN K y (g, j) d).val| ≤ 1 / 64) := by
  have hv : ∀ c : Fin dq, c.val ∈ Q4.v40Cols → (K.norm A11.n1 y j c).val = 0 := fun c hc => hz c (Or.inl hc)
  have hraw : ∀ d : HD mq, (rawK K y (g, j) d).fin ∧
      (if 37 ≤ d.2.val then |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (-30:ℤ)
       else |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (-17:ℤ)) := by
    intro d
    obtain ⟨h, i⟩ := d
    have hi : i.val < 64 := i.isLt
    have hs := kSpec_at g.val h.val i.val h.isLt hi
    show _ ∧ if 37 ≤ i.val then _ else _
    by_cases h42 : 42 ≤ i.val
    · rw [if_pos h42] at hs
      rw [if_pos (by omega)]
      have hb : 2 + (i.val - 42) < 60 := by omega
      set c0 : Fin dq := ⟨cCopy (2 + (i.val - 42)), copy_ltK _ hb⟩
      have hc := hsmall (2 + (i.val - 42)) hb
      rw [show cCopy (2 + (i.val - 42)) = c0.val from rfl, L11.at'_fin] at hc
      have r := rawK_single_bd hK y j g hg (h, i) ha hab hv (k_rows_bd g (h, i)) c0 0x4180 hs (not_v40_copy' _ hb)
        (A := 16 * (2:ℝ) ^ (-36:ℤ))
        (by rw [abs_mul, val_16.1, abs_of_pos (by norm_num : (0:ℝ) < 16)]; exact mul_le_mul_of_nonneg_left hc (by norm_num))
        (by norm_num)
      exact ⟨r.1, r.2.trans (by norm_num)⟩
    · by_cases h37 : 37 ≤ i.val
      · rw [if_neg h42, if_pos h37] at hs
        rw [if_pos h37]
        have r := rawK_one hK y j g hg (h, i) ha hv ⟨17, by decide⟩ 0x3f00 hs not_v40_17 0 0 (by norm_num) (by norm_num)
          (by norm_num) (by rw [hz ⟨17, by decide⟩ (Or.inr rfl)]; norm_num)
          (Or.inl (by rw [hz ⟨17, by decide⟩ (Or.inr rfl), mul_zero]))
        exact ⟨r.1, by rw [r.2]; norm_num⟩
      · rw [if_neg h37]
        by_cases h0 : i.val = 0
        · rw [if_neg h42, if_neg h37, if_pos h0] at hs
          have h10' : |(K.norm A11.n1 y j ⟨10, by decide⟩).val| ≤ 16 / 5 := by
            rw [← L11.at'_fin]; rw [abs_of_nonneg (by linarith [h10.1])]; exact h10.2
          have r := rawK_single_bd hK y j g hg (h, i) ha hab hv (k_rows_bd g (h, i)) ⟨10, by decide⟩ 0x3580 hs not_v40_10
            (A := (2:ℝ) ^ (-20:ℤ) * (16 / 5))
            (by rw [abs_mul, val_0x3580, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left h10' (by positivity))
            (by norm_num)
          exact ⟨r.1, r.2.trans (by norm_num)⟩
        · rw [if_neg h42, if_neg h37, if_neg h0] at hs
          have r := rawK_none hK y j g hg (h, i) ha hv hs
          exact ⟨r.1, by rw [r.2]; norm_num⟩
  have hrawb : ∀ d, |(rawK K y (g, j) d).val| ≤ (2:ℝ) ^ (56:ℤ) := fun d => by
    have hr := (hraw d).2
    split_ifs at hr
    · exact hr.trans (by norm_num)
    · exact hr.trans (by norm_num)
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ2 := rho_sq heps (rawK K y (g, j))
  have hρpos := rho_pos heps (rawK K y (g, j))
  set ρ := rho (1 / 1000000) (rawK K y (g, j)) with hρ
  have hL : (1 / 1000 : ℝ) ≤ ρ := by
    have h0 : 0 ≤ (∑ c, (rawK K y (g, j) c).val ^ 2) / (Fintype.card (HD mq) : ℝ) := by positivity
    have h : (1 / 1000 : ℝ) ^ 2 ≤ ρ ^ 2 := by rw [hρ2]; nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  obtain ⟨hk, hnear⟩ := keyN_near hK y j g d (fun d => (hraw d).1) hrawb
  rw [← hρ] at hnear
  refine ⟨hk, ?_⟩
  have hr := (hraw d).2
  have h1 : |(keyN K y (g, j) d).val| ≤ |(rawK K y (g, j) d).val / ρ| * (201 / 200) + (2:ℝ) ^ (-134:ℤ) := by
    have := abs_sub_abs_le_abs_sub (keyN K y (g, j) d).val ((rawK K y (g, j) d).val / ρ)
    linarith
  split_ifs at hr ⊢
  · have hb : |(rawK K y (g, j) d).val / ρ| ≤ (2:ℝ) ^ (-30:ℤ) / (1 / 1000) := by
      rw [abs_div, abs_of_pos hρpos]; exact div_le_div₀ (by positivity) hr (by norm_num) hL
    have h2 : |(rawK K y (g, j) d).val / ρ| * (201 / 200) ≤ (2:ℝ) ^ (-30:ℤ) / (1 / 1000) * (201 / 200) :=
      mul_le_mul_of_nonneg_right hb (by norm_num)
    have hb2 : (2:ℝ) ^ (-30:ℤ) / (1 / 1000) * (201 / 200) + (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-15:ℤ) := by norm_num
    exact h1.trans ((add_le_add h2 le_rfl).trans hb2)
  · have hb : |(rawK K y (g, j) d).val / ρ| ≤ (2:ℝ) ^ (-17:ℤ) / (1 / 1000) := by
      rw [abs_div, abs_of_pos hρpos]; exact div_le_div₀ (by positivity) hr (by norm_num) hL
    have h2 : |(rawK K y (g, j) d).val / ρ| * (201 / 200) ≤ (2:ℝ) ^ (-17:ℤ) / (1 / 1000) * (201 / 200) :=
      mul_le_mul_of_nonneg_right hb (by norm_num)
    have hb2 : (2:ℝ) ^ (-17:ℤ) / (1 / 1000) * (201 / 200) + (2:ℝ) ^ (-134:ℤ) ≤ 1 / 64 := by norm_num
    exact h1.trans ((add_le_add h2 le_rfl).trans hb2)

end TM.Look.L11
