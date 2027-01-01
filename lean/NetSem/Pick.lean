/-
NetSem.Pick: the marker's query, and the exact copy of one earlier token.
-/
import NetSem.Reads

open scoped BigOperators ComplexConjugate
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {d H G m F T : ℕ}

/-- a key row whose raw entries are all zero stays negligible -/
theorem key_row_zero (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (A : Layer d H G m F) (a : Fin T → Fin d → B16)
    (j : Fin T) (g : Fin G) {gn : ℝ} (hk : ∀ f c, (A.k (g, f) c).fin) (hkn : ∀ f, (A.kn f).fin ∧ (A.kn f).val = gn)
    (ha : ∀ c, (a j c).fin) (h0 : ∀ f c, (A.k (g, f) c).val * (a j c).val = 0) (dszN : Sz Ns d) (mszN : Sz Ns (2 * m)) (skN : Sh Ws (Fin G × HD m) (Fin d))
    (hj : j.val < Pmax) (hgn : 1 ≤ gn) (hgn2 : gn ≤ 2 ^ 10) (i : Fin m) : ‖pr (K.kRows A a g j) i‖ ≤ (2:ℝ) ^ (-100:ℤ) := by
  have msz : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 12 := by
    have : ((2 * m : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast mszN.1
    linarith
  set kl : Fin G × Fin T → HD m → B16 := fun i f => K.lin A.k a i.2 (i.1, f) with hkl
  have hz : ∀ f, (kl (g, j) f).fin ∧ (kl (g, j) f).val = 0 := fun f => lin_zero hK A.k a j (g, f) skN (hk f) ha (h0 f)
  have hbd60 : ∀ f, |(kl (g, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) := fun f => by rw [(hz f).2, abs_zero]; positivity
  have msz13 : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 13 := by linarith
  have h1 := norm_pr hK heps A.kn (by linarith) (by linarith) hkn kl (g, j) (fun f => (hz f).1) hbd60 mszN i
  have e1 : pr (kl (g, j)) i = 0 := by apply Complex.ext <;> simp [pr, (hz _).2]
  rw [e1, mul_zero, sub_zero, _root_.norm_zero, mul_zero, mul_zero, zero_add] at h1
  have hcHD : Sz Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
  have hNb := fun f => norm_bd hK heps A.kn kl (g, j) f (W := 2 ^ 10) (by norm_num) (by norm_num) (hkn f).1
    (by rw [(hkn f).2, abs_of_nonneg (by linarith)]; exact hgn2) (fun f => (hz f).1) hbd60 hcHD
  have hrope := rope_pr hK (fun h p f => K.norm A.kn kl (h, p) f) g j hj (fun f => (hNb f).1)
    (fun f => (hNb f).2.trans (by rw [h40, cardHD]; norm_num at msz ⊢; linarith)) i
  have e0 : K.rope (fun h p f => K.norm A.kn kl (h, p) f) g j = K.kRows A a g j := rfl
  rw [e0] at hrope
  have a1 := norm_sub_norm_le (pr (K.kRows A a g j) i) (pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i * rot (j * theta base m i))
  rw [norm_mul, norm_rot, mul_one] at a1
  have h3 : ‖pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i‖ ≤ 2 * (2:ℝ) ^ (-110:ℤ) := h1
  have hq1 : (2:ℝ) ^ (-100:ℤ) = 1024 * (2:ℝ) ^ (-110:ℤ) := by
    rw [show (-100:ℤ) = 10 + (-110) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  have hq2 : (2:ℝ) ^ (-130:ℤ) ≤ (2:ℝ) ^ (-110:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq0 : (0:ℝ) < (2:ℝ) ^ (-110:ℤ) := by positivity
  rw [hq1]
  generalize (2:ℝ) ^ (-110:ℤ) = q at *
  generalize (2:ℝ) ^ (-130:ℤ) = q' at *
  linarith

/-- **the marker's query row**: the column `Q = A.q (h,·) c0`, scaled by some `lam` and turned by the marker's position -/
theorem query_row (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) (A : Layer d H G m F) (a : Fin T → Fin d → B16)
    (p : Fin T) (h : Fin H) (c0 : Fin d) {α gn : ℝ} (hq : ∀ f c, (A.q (h, f) c).fin) (hqb' : ∀ f c, |(A.q (h, f) c).val| ≤ 2 ^ 20) (hp : p.val < Pmax)
    (hqn : ∀ f, (A.qn f).fin ∧ (A.qn f).val = gn) (ha : ∀ c, (a p c).fin) (hα : 1 ≤ α) (hα2 : α ≤ 2 ^ 12) (ha0 : (a p c0).val = α)
    (haz : ∀ c, c ≠ c0 → (a p c).val = 0) (dszN : Sz Ns d) (hm : 0 < m) (mszN : Sz Ns (2 * m)) (sqN : Sh Ws (Fin H × HD m) (Fin d))
    (hgn : 1 ≤ gn) (hgn2 : gn ≤ 2 ^ 10)
    (hX : ((2 * m : ℕ) : ℝ) ≤ α ^ 2 * ∑ f, (A.q (h, f) c0).val ^ 2) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 2 ^ 23 ∧
      lam ^ 2 * (99 / 100 * ∑ f, (A.q (h, f) c0).val ^ 2) ≤ gn ^ 2 * ((2 * m : ℕ) : ℝ) ∧
      gn ^ 2 * ((2 * m : ℕ) : ℝ) ≤ lam ^ 2 * (101 / 100 * ∑ f, (A.q (h, f) c0).val ^ 2) ∧
      ∀ i : Fin m, ‖pr (K.qRows A a h p) i - (lam : ℂ) * pr (fun f => A.q (h, f) c0) i * rot (p * theta base m i)‖ ≤
        lam * ‖pr (fun f => A.q (h, f) c0) i‖ / 27 + (2:ℝ) ^ (-75:ℤ) := by
  have msz : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 12 := by
    have : ((2 * m : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast mszN.1
    linarith
  have hqb : ∀ f, |(A.q (h, f) c0).val| ≤ 2 ^ 20 := fun f => hqb' f c0
  set ql : Fin H × Fin T → HD m → B16 := fun i f => K.lin A.q a i.2 (i.1, f) with hql
  set Q : HD m → B16 := fun f => A.q (h, f) c0 with hQ
  have hα0 : 0 < α := by linarith
  have dsz : (d:ℝ) ≤ 1024 := by exact_mod_cast dszN.1
  have hprod : ∀ f c, (A.q (h, f) c).val * (a p c).val = if c = c0 then (Q f).val * α else 0 := by
    intro f c; split_ifs with hc
    · rw [hc, ha0]
    · rw [haz c hc, mul_zero]
  have hq130 : (0:ℝ) < (2:ℝ) ^ (34 - 124 : ℤ) := by positivity
  have hQα : ∀ f, |(Q f).val * α| ≤ 2 ^ 32 := fun f => by
    rw [abs_mul, abs_of_pos hα0]
    calc |(Q f).val| * α ≤ 2 ^ 20 * 2 ^ 12 := mul_le_mul (hqb f) hα2 hα0.le (by positivity)
      _ = 2 ^ 32 := by norm_num
  have hraw : ∀ f, (ql (h, p) f).fin ∧ |(ql (h, p) f).val - (Q f).val * α| ≤ |(Q f).val * α| / 220 + (2:ℝ) ^ (34 - 124 : ℤ) := by
    intro f
    have hsum : ∑ c, (A.q (h, f) c).val * (a p c).val = (Q f).val * α := by
      rw [Finset.sum_congr rfl fun c _ => hprod f c]; simp
    have hsa : ∑ c, |(A.q (h, f) c).val * (a p c).val| = |(Q f).val * α| := by
      rw [Finset.sum_congr rfl fun c _ => by rw [hprod f c]]
      rw [Finset.sum_eq_single c0 (fun c _ hc => by simp [hc]) (by simp)]; simp
    obtain ⟨h1, h2⟩ := lin_close hK A.q a p (h, f) (hq f) ha (S := (Q f).val * α) (A := |(Q f).val * α| / 2048) hsum
      (by rw [hsa, Fintype.card_fin]
          have : (d:ℝ) / 8388608 ≤ 1 / 2048 := by linarith
          have := mul_le_mul_of_nonneg_right this (abs_nonneg ((Q f).val * α)); linarith)
      (by rw [hsa]; exact (hQα f).trans (by norm_num)) sqN
      (by have := hQα f; norm_num at this ⊢; linarith) (s := 34) (by norm_num) (by norm_num)
      (size_le _ _ (by rw [Fintype.card_fin]; exact dszN.1) (W := 1024 * 2 ^ 20) (X := 2 ^ 12)
        ((sum_le_card (fun c => (A.q (h, f) c).val) (fun c => hqb' f c)).trans (by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_right dsz (by norm_num)))
        (fun c => by
          by_cases hc : c = c0
          · rw [hc, ha0, abs_of_pos hα0]; exact hα2
          · rw [haz c hc, abs_zero]; norm_num) (by norm_num) (by norm_num))
    refine ⟨h1, h2.trans ?_⟩
    have := abs_nonneg ((Q f).val * α)
    generalize (2:ℝ) ^ (34 - 124 : ℤ) = q at *
    linarith
  have hq1 : (2:ℝ) ^ (34 - 124 : ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  have hbd : ∀ f, |(ql (h, p) f).val| ≤ 2 ^ 33 := fun f => by
    have h1 := abs_le_of_close (hraw f).2
    have key : ∀ y q r : ℝ, y ≤ 2 ^ 32 → q ≤ 1 / 2 → r ≤ y + (y / 220 + q) → r ≤ 2 ^ 33 := by
      intro y q r a b c; norm_num at a ⊢; linarith
    exact key _ _ _ (hQα f) hq1 h1
  have hbd60 : ∀ f, |(ql (h, p) f).val| ≤ (2:ℝ) ^ (56:ℤ) := fun f => (hbd f).trans (by rw [h60]; norm_num)
  set r := rho eps (ql (h, p)) with hr
  have hr0 : 0 < r := rho_pos heps _
  set Qsq := ∑ f, (Q f).val ^ 2 with hQsq
  have h2m : (1:ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
  have hrsq := rho_sq heps (ql (h, p))
  rw [cardHD, ← hr] at hrsq
  -- squares of the raw entries
  have hq2 : (2:ℝ) ^ (34 - 124 : ℤ) ≤ 1 / 2 ^ 60 := by
    calc (2:ℝ) ^ (34 - 124 : ℤ) ≤ (2:ℝ) ^ (-60:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 60 := by norm_num [zpow_neg]
  have hsqb : ∀ f, |(ql (h, p) f).val ^ 2 - ((Q f).val * α) ^ 2| ≤ ((Q f).val * α) ^ 2 / 105 + 1 / 2 ^ 20 := by
    intro f
    have h1 := (hraw f).2
    have h2 := hQα f
    have h3 : |(ql (h, p) f).val + (Q f).val * α| ≤ |(Q f).val * α| * (441 / 220) + (2:ℝ) ^ (34 - 124 : ℤ) := by
      have a1 := abs_le_of_close h1
      have a2 := abs_add_le (ql (h, p) f).val ((Q f).val * α)
      linarith
    have e : (ql (h, p) f).val ^ 2 - ((Q f).val * α) ^ 2 = ((ql (h, p) f).val - (Q f).val * α) * ((ql (h, p) f).val + (Q f).val * α) := by ring
    have hx0 := abs_nonneg ((Q f).val * α)
    rw [e, abs_mul, ← sq_abs ((Q f).val * α)]
    generalize (2:ℝ) ^ (34 - 124 : ℤ) = q at *
    set x := |(Q f).val * α| with hx
    calc _ ≤ (x / 220 + q) * (x * (441 / 220) + q) := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = x ^ 2 * (441 / 48400) + q * (x * (442 / 220) + q) := by ring
      _ ≤ x ^ 2 / 105 + 1 / 2 ^ 20 := by
          have b1 : x * (442 / 220) + q ≤ 2 ^ 34 := by norm_num at h2 ⊢; linarith
          have b2 : q * (x * (442 / 220) + q) ≤ 1 / 2 ^ 60 * 2 ^ 34 := mul_le_mul hq2 b1 (by positivity) (by positivity)
          have b3 : (1:ℝ) / 2 ^ 60 * 2 ^ 34 ≤ 1 / 2 ^ 20 := by norm_num
          nlinarith [sq_nonneg x]
  have hsums : |∑ f, (ql (h, p) f).val ^ 2 - α ^ 2 * Qsq| ≤ α ^ 2 * Qsq / 105 + ((2 * m : ℕ) : ℝ) / 2 ^ 20 := by
    have e : α ^ 2 * Qsq = ∑ f, ((Q f).val * α) ^ 2 := by rw [hQsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun f _ => hsqb f).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, cardHD, nsmul_eq_mul]; ring
  set X := α ^ 2 * Qsq with hXdef
  have hX' : ((2 * m : ℕ) : ℝ) ≤ X := hX
  have hX0 : 0 < X := by linarith
  have h2m0 : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by linarith
  obtain ⟨hs1, hs2⟩ := abs_le.mp hsums
  have hMX : ((2 * m : ℕ) : ℝ) / 2 ^ 20 ≤ X / 100000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    calc ((2 * m : ℕ) : ℝ) * 100000 ≤ X * 100000 := mul_le_mul_of_nonneg_right hX' (by norm_num)
      _ ≤ X * 2 ^ 20 := mul_le_mul_of_nonneg_left (by norm_num) hX0.le
  have hr2lo : 99 / 100 * X ≤ r ^ 2 * ((2 * m : ℕ) : ℝ) := by
    rw [hrsq, add_mul, div_mul_cancel₀ _ h2m0.ne']
    have : 0 ≤ eps * ((2 * m : ℕ) : ℝ) := by positivity
    linarith
  have hr2hi : r ^ 2 * ((2 * m : ℕ) : ℝ) ≤ 101 / 100 * X := by
    rw [hrsq, add_mul, div_mul_cancel₀ _ h2m0.ne']
    have : eps * ((2 * m : ℕ) : ℝ) ≤ 1 / 10 ^ 5 * X := mul_le_mul heps2 hX' h2m0.le (by norm_num)
    have e : (1:ℝ) / 10 ^ 5 = 1 / 100000 := by norm_num
    rw [e] at this
    linarith
  have hr1 : 1 / 2 ≤ r := by
    have h1 : 99 / 100 * ((2 * m : ℕ) : ℝ) ≤ r ^ 2 * ((2 * m : ℕ) : ℝ) := by linarith
    have h2 : 99 / 100 ≤ r ^ 2 := le_of_mul_le_mul_right h1 h2m0
    nlinarith
  refine ⟨gn * α / r, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hr0]
    calc gn * α ≤ 2 ^ 10 * 2 ^ 12 := mul_le_mul hgn2 hα2 hα0.le (by norm_num)
      _ ≤ 2 ^ 23 * r := by norm_num; linarith
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (gn * α) ^ 2 * (99 / 100 * Qsq) = gn ^ 2 * (99 / 100 * X) := by rw [hXdef]; ring
    rw [this]
    calc gn ^ 2 * (99 / 100 * X) ≤ gn ^ 2 * (r ^ 2 * ((2 * m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hr2lo (by positivity)
      _ = _ := by ring
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (gn * α) ^ 2 * (101 / 100 * Qsq) = gn ^ 2 * (101 / 100 * X) := by rw [hXdef]; ring
    rw [this]
    calc gn ^ 2 * ((2 * m : ℕ) : ℝ) * r ^ 2 = gn ^ 2 * (r ^ 2 * ((2 * m : ℕ) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr2hi (by positivity)
  · intro i
    set lam := gn * α / r with hlam
    have hlam0 : 0 < lam := by positivity
    have msz13 : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 13 := by linarith
    have hN := norm_pr hK heps A.qn (by linarith) (by linarith) hqn ql (h, p) (fun f => (hraw f).1) hbd60 mszN i
    set nQ := ‖pr Q i‖ with hnQ
    have hnQ0 : 0 ≤ nQ := norm_nonneg _
    -- raw pair against `α * Q`
    have h1 : ‖pr (ql (h, p)) i - (α : ℂ) * pr Q i‖ ≤ 1 / 220 * (α * nQ) + 2 * (2:ℝ) ^ (34 - 124 : ℤ) := by
      have e : ‖(α : ℂ) * pr Q i‖ = α * nQ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
      rw [← e]
      apply cnorm_le (by norm_num) (by positivity)
      · have := (hraw (0, i)).2
        have a1 : (pr (ql (h, p)) i - (α : ℂ) * pr Q i).re = (ql (h, p) (0, i)).val - (Q (0, i)).val * α := by simp [pr]; ring
        have a2 : ((α : ℂ) * pr Q i).re = (Q (0, i)).val * α := by simp [pr]; ring
        rw [a1, a2]; linarith
      · have := (hraw (1, i)).2
        have a1 : (pr (ql (h, p)) i - (α : ℂ) * pr Q i).im = (ql (h, p) (1, i)).val - (Q (1, i)).val * α := by simp [pr]; ring
        have a2 : ((α : ℂ) * pr Q i).im = (Q (1, i)).val * α := by simp [pr]; ring
        rw [a1, a2]; linarith
    have hs0 : 0 < gn / r := by positivity
    have hsb : gn / r ≤ 2 ^ 11 := by rw [div_le_iff₀ hr0]; norm_num at hgn2 ⊢; linarith
    have h2 : ‖((gn / r : ℝ) : ℂ) * pr (ql (h, p)) i - (lam : ℂ) * pr Q i‖ ≤ 1 / 220 * (lam * nQ) + 2 ^ 11 * (2 * (2:ℝ) ^ (34 - 124 : ℤ)) := by
      have e : ((gn / r : ℝ) : ℂ) * pr (ql (h, p)) i - (lam : ℂ) * pr Q i = ((gn / r : ℝ) : ℂ) * (pr (ql (h, p)) i - (α : ℂ) * pr Q i) := by
        rw [hlam]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      calc gn / r * ‖pr (ql (h, p)) i - (α : ℂ) * pr Q i‖ ≤ gn / r * (1 / 220 * (α * nQ) + 2 * (2:ℝ) ^ (34 - 124 : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 hs0.le
        _ = 1 / 220 * (lam * nQ) + gn / r * (2 * (2:ℝ) ^ (34 - 124 : ℤ)) := by rw [hlam]; ring
        _ ≤ _ := by have := mul_le_mul_of_nonneg_right hsb (show 0 ≤ 2 * (2:ℝ) ^ (34 - 124 : ℤ) by positivity); linarith
    have h3 : gn / r * ‖pr (ql (h, p)) i‖ ≤ lam * nQ * (221 / 220) + 2 ^ 11 * (2 * (2:ℝ) ^ (34 - 124 : ℤ)) := by
      have e : gn / r * ‖pr (ql (h, p)) i‖ = ‖((gn / r : ℝ) : ℂ) * pr (ql (h, p)) i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      have e2 : ‖(lam : ℂ) * pr Q i‖ = lam * nQ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
      have a1 := norm_sub_norm_le (((gn / r : ℝ) : ℂ) * pr (ql (h, p)) i) ((lam : ℂ) * pr Q i)
      rw [e2] at a1; rw [e]; linarith
    have hcHD : Sz Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
    have hNb := fun f => norm_bd hK heps A.qn ql (h, p) f (W := 2 ^ 10) (by norm_num) (by norm_num) (hqn f).1
      (by rw [(hqn f).2, abs_of_nonneg (by linarith)]; exact hgn2) (fun f => (hraw f).1) hbd60 hcHD
    have hrope := rope_pr hK (fun h p f => K.norm A.qn ql (h, p) f) h p hp (fun f => (hNb f).1)
      (fun f => (hNb f).2.trans (by rw [h40, cardHD]; norm_num at msz ⊢; linarith)) i
    have e0 : K.rope (fun h p f => K.norm A.qn ql (h, p) f) h p = K.qRows A a h p := rfl
    rw [e0] at hrope
    have e3 : pr ((fun h p f => K.norm A.qn ql (h, p) f) h p) i = pr (K.norm A.qn ql (h, p)) i := rfl
    rw [e3] at hrope
    have h4 := norm_sub_le_norm_sub_add_norm_sub (pr (K.norm A.qn ql (h, p)) i) (((gn / r : ℝ) : ℂ) * pr (ql (h, p)) i) ((lam : ℂ) * pr Q i)
    have h5 : ‖pr (K.norm A.qn ql (h, p)) i * rot (p * theta base m i) - (lam : ℂ) * pr Q i * rot (p * theta base m i)‖ =
        ‖pr (K.norm A.qn ql (h, p)) i - (lam : ℂ) * pr Q i‖ := by rw [← sub_mul, norm_mul, norm_rot, mul_one]
    have h6 : ‖pr (K.norm A.qn ql (h, p)) i‖ ≤ ‖pr (K.norm A.qn ql (h, p)) i - (lam : ℂ) * pr Q i‖ + lam * nQ := by
      have e2 : ‖(lam : ℂ) * pr Q i‖ = lam * nQ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
      have := norm_sub_norm_le (pr (K.norm A.qn ql (h, p)) i) ((lam : ℂ) * pr Q i)
      rw [e2] at this; linarith
    have h7 := norm_sub_le_norm_sub_add_norm_sub (pr (K.qRows A a h p) i) (pr (K.norm A.qn ql (h, p)) i * rot (p * theta base m i))
      ((lam : ℂ) * pr Q i * rot (p * theta base m i))
    rw [h5] at h7
    have hlnQ : 0 ≤ lam * nQ := by positivity
    have w1 : (2:ℝ) ^ (-75:ℤ) = 2 ^ 15 * (2:ℝ) ^ (34 - 124 : ℤ) := by
      rw [show (-75:ℤ) = 15 + (34 - 124) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    have w2 : (2:ℝ) ^ (-110:ℤ) ≤ (2:ℝ) ^ (34 - 124 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have w3 : (2:ℝ) ^ (-130:ℤ) ≤ (2:ℝ) ^ (34 - 124 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have w4 : (0:ℝ) < (2:ℝ) ^ (34 - 124 : ℤ) := by positivity
    rw [w1]
    generalize (2:ℝ) ^ (34 - 124 : ℤ) = q at *
    generalize (2:ℝ) ^ (-110:ℤ) = q1 at *
    generalize (2:ℝ) ^ (-130:ℤ) = q2 at *
    norm_num at hN h2 h3 h4 h6 h7 hrope ⊢
    linarith

end NetSem
