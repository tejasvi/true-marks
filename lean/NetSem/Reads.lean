/-
NetSem.Reads: attention from the marker copies exactly one chosen earlier token, whatever the other tokens are.
-/
import NetSem.Pairs

open scoped BigOperators ComplexConjugate
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {d H G m F T : ℕ}

/-- a linear layer entry against its exact value -/
theorem lin_close (hK : K.Ok eps base m Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι)
    (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) {S A : ℝ} (hS : ∑ j, (w i j).val * (x p j).val = S)
    (hA : (Fintype.card κ : ℝ) / 8388608 * ∑ j, |(w i j).val * (x p j).val| ≤ A) (hAb : ∑ j, |(w i j).val * (x p j).val| ≤ 2 ^ 100)
    (hnN : Sh Ws ι κ) (hA2 : A ≤ 2 ^ 100) {s : ℤ} (hs : 16 ≤ s) (hs2 : s ≤ 124)
    (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    (K.lin w x p i).fin ∧ |(K.lin w x p i).val - S| ≤ |S| / 256 + A * (257 / 256) + (2:ℝ) ^ (s - 124) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have two : (2:ℝ) ≠ 0 := by norm_num
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hnN hw hx (by rw [h120]; linarith [show (2:ℝ) ^ 100 ≤ 2 ^ 120 by norm_num])
  refine ⟨hr.fin, ?_⟩
  have h2 : |t - S| ≤ A + (2:ℝ) ^ (s - 125) := by
    have := ht.close hnN.1 hs hsz
    rw [hS] at this; exact this.trans (add_le_add hA le_rfl)
  have hSb : |S| ≤ 2 ^ 100 := by rw [← hS]; exact (Finset.abs_sum_le_sum_abs _ _).trans hAb
  have h3 := abs_le_of_close h2
  have hq0 : (0:ℝ) < (2:ℝ) ^ (s - 125) := by positivity
  have hq1 : (2:ℝ) ^ (s - 125) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have e1 : (2:ℝ) ^ (s - 124) = 2 * (2:ℝ) ^ (s - 125) := by
    rw [show s - 124 = 1 + (s - 125) by ring, zpow_add₀ two]; norm_num
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 125) / 4 := by
    have : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2:ℝ) ^ (s - 125) = 4 * (2:ℝ) ^ (s - 127) := by
      rw [show s - 125 = 2 + (s - 127) by ring, zpow_add₀ two]; norm_num
    rw [e, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]; exact this
  have h4 := hr.err (by
    rw [h120]
    have : ∀ q : ℝ, q ≤ 1 → |t| ≤ |S| + (A + q) → |t| ≤ 2 ^ 120 := by
      intro q a1 a2; norm_num at hSb hA2 ⊢; linarith
    exact this _ hq1 h3)
  rw [e1]
  have h5 : |(K.lin w x p i).val - S| ≤ |(K.lin w x p i).val - t| + |t - S| := abs_sub_le _ _ _
  generalize (2:ℝ) ^ (s - 125) = q at *
  generalize (2:ℝ) ^ (-134:ℤ) = q' at *
  linarith

/-- **a key row of an ordinary token**: on the used rotary pairs it is the constant `gn*μ` turned by the token's position -/
theorem key_row (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) (A : Layer d H G m F) (a : Fin T → Fin d → B16)
    (j : Fin T) (g : Fin G) (nf : ℕ) (w : Fin d → ℝ) {S μ gn : ℝ}
    (hk : ∀ f c, (A.k (g, f) c).fin ∧ (A.k (g, f) c).val = if f.1 = 0 ∧ f.2.val < nf then w c else 0)
    (hkn : ∀ f, (A.kn f).fin ∧ (A.kn f).val = gn) (ha : ∀ c, (a j c).fin) (hj : j.val < Pmax) (hWs : ∑ c, |w c| ≤ 2 ^ 30)
    (hab : ∀ c, |(a j c).val| ≤ 2 ^ 13)
    (hS : ∑ c, w c * (a j c).val = S) (hS1 : 16 ≤ S) (hS2 : S ≤ 2 ^ 50) (hSa : ∑ c, |w c * (a j c).val| ≤ 2 ^ 90)
    (hcond : (d:ℝ) / 8388608 * ∑ c, |w c * (a j c).val| ≤ S / 4000)
    (dszN : Sz Ns d) (mszN : Sz Ns (2 * m)) (skN : Sh Ws (Fin G × HD m) (Fin d)) (hnf : 0 < nf) (hnfm : nf ≤ m)
    (hμ : 0 < μ) (hμ2 : μ ^ 2 * nf = ((2 * m : ℕ) : ℝ)) (hμ8 : μ ≤ 8) (hgn : 1 ≤ gn) (hgn2 : gn ≤ 2 ^ 10) (i : Fin m) :
    (i.val < nf → ‖pr (K.kRows A a g j) i - ((gn * μ : ℝ) : ℂ) * rot (j * theta base m i)‖ ≤ gn * μ / 24 + (2:ℝ) ^ (-100:ℤ)) ∧
    (nf ≤ i.val → ‖pr (K.kRows A a g j) i‖ ≤ (2:ℝ) ^ (-100:ℤ)) := by
  have msz : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 12 := by
    have : ((2 * m : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast mszN.1
    linarith
  set kl : Fin G × Fin T → HD m → B16 := fun i f => K.lin A.k a i.2 (i.1, f) with hkl
  have hcd : (Fintype.card (Fin d) : ℝ) = d := by rw [Fintype.card_fin]
  -- the raw keys
  have hused : ∀ f : HD m, f.1 = 0 ∧ f.2.val < nf → (kl (g, j) f).fin ∧ |(kl (g, j) f).val - S| ≤ S / 230 := by
    intro f hf
    have hrow : ∀ c, (A.k (g, f) c).val = w c := fun c => by rw [(hk f c).2, ite_eq_left hf]
    obtain ⟨h1, h2⟩ := lin_close hK A.k a j (g, f) (fun c => (hk f c).1) ha (S := S) (A := S / 4000)
      (by rw [← hS]; exact Finset.sum_congr rfl fun c _ => by rw [hrow c])
      (by rw [hcd]; refine le_trans (le_of_eq ?_) hcond; congr 1; exact Finset.sum_congr rfl fun c _ => by rw [hrow c])
      (by refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => by rw [hrow c])) (hSa.trans (by norm_num)))
      skN (by norm_num at hS2 ⊢; linarith) (s := 34) (by norm_num) (by norm_num)
      (size_le _ _ (by rw [Fintype.card_fin]; exact dszN.1) (W := 2 ^ 30) (le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => by rw [hrow c])) hWs)
        hab (by norm_num) (by norm_num))
    refine ⟨h1, h2.trans ?_⟩
    rw [abs_of_nonneg (by linarith)]
    have : ∀ q : ℝ, q ≤ 1 / 1000 → S / 256 + S / 4000 * (257 / 256) + q ≤ S / 230 := by intro q hq; linarith
    exact this _ (by
      calc (2:ℝ) ^ (34 - 124 : ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ 1 / 1000 := by norm_num [zpow_neg])
  have hunused : ∀ f : HD m, ¬ (f.1 = 0 ∧ f.2.val < nf) → (kl (g, j) f).fin ∧ (kl (g, j) f).val = 0 := by
    intro f hf
    exact lin_zero hK A.k a j (g, f) skN (fun c => (hk f c).1) ha (fun c => by rw [(hk f c).2, ite_eq_right hf, zero_mul])
  have hfin : ∀ f, (kl (g, j) f).fin := fun f => by
    by_cases hf : f.1 = 0 ∧ f.2.val < nf
    · exact (hused f hf).1
    · exact (hunused f hf).1
  have hbd : ∀ f, |(kl (g, j) f).val| ≤ 2 * S := fun f => by
    by_cases hf : f.1 = 0 ∧ f.2.val < nf
    · have := abs_le_of_close (hused f hf).2; rw [abs_of_nonneg (show 0 ≤ S by linarith)] at this; linarith
    · rw [(hunused f hf).2, abs_zero]; linarith
  have hbd60 : ∀ f, |(kl (g, j) f).val| ≤ (2:ℝ) ^ (56:ℤ) := fun f => (hbd f).trans (by rw [h60]; norm_num at hS2 ⊢; linarith)
  -- the exact scale of the row
  set ρ := rho eps (kl (g, j)) with hρ
  have hρ0 : 0 < ρ := rho_pos heps _
  have hnf0 : (0:ℝ) < nf := by exact_mod_cast hnf
  have h2m : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by rw [← hμ2]; positivity
  have hsum : ∑ f, (kl (g, j) f).val ^ 2 = ∑ i : Fin m, if i.val < nf then (kl (g, j) (0, i)).val ^ 2 else 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have z1 : ∑ i : Fin m, (kl (g, j) (1, i)).val ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [(hunused (1, i) (by simp)).2]; norm_num
    rw [z1, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [(hunused (0, i) (by simp [h])).2]; norm_num
  have hcount : ∑ i : Fin m, (if i.val < nf then (1:ℝ) else 0) = nf := by
    rw [Finset.sum_boole]
    congr 1
    rw [show (Finset.univ.filter fun i : Fin m => i.val < nf) = (Finset.univ.filter fun i : Fin m => i.val < nf) from rfl]
    rw [Fin.card_filter_val_lt]; omega
  have hlo : nf * (S * (229 / 230)) ^ 2 ≤ ∑ f, (kl (g, j) f).val ^ 2 := by
    rw [hsum, ← hcount, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have h1 := (abs_le.mp (hused (0, i) ⟨rfl, h⟩).2).1
      rw [one_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · simp
  have hhi : ∑ f, (kl (g, j) f).val ^ 2 ≤ nf * (S * (231 / 230)) ^ 2 := by
    rw [hsum, ← hcount, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have h1 := (abs_le.mp (hused (0, i) ⟨rfl, h⟩).2)
      rw [one_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · simp
  have hsq := rho_sq heps (kl (g, j))
  rw [cardHD, ← hρ] at hsq
  have hμsq : 0 < μ ^ 2 := by positivity
  have hρlo : S * (229 / 230) ≤ ρ * μ := by
    have h1 : (S * (229 / 230)) ^ 2 ≤ (ρ * μ) ^ 2 := by
      rw [mul_pow ρ, hsq, add_mul, div_mul_eq_mul_div, ← hμ2]
      have e1 : (∑ f, (kl (g, j) f).val ^ 2) * μ ^ 2 / (μ ^ 2 * nf) = (∑ f, (kl (g, j) f).val ^ 2) / nf := by field_simp
      rw [e1]
      have h2 : (S * (229 / 230)) ^ 2 ≤ (∑ f, (kl (g, j) f).val ^ 2) / nf := by rw [le_div_iff₀ hnf0]; linarith
      have h3 : 0 ≤ eps * μ ^ 2 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by norm_num)).mp h1
  have hρhi : ρ * μ ≤ S * (231 / 230 + 1 / 20000) := by
    have h1 : (ρ * μ) ^ 2 ≤ (S * (231 / 230 + 1 / 20000)) ^ 2 := by
      rw [mul_pow ρ, hsq, add_mul, div_mul_eq_mul_div, ← hμ2]
      have e1 : (∑ f, (kl (g, j) f).val ^ 2) * μ ^ 2 / (μ ^ 2 * nf) = (∑ f, (kl (g, j) f).val ^ 2) / nf := by field_simp
      rw [e1]
      have h2 : (∑ f, (kl (g, j) f).val ^ 2) / nf ≤ (S * (231 / 230)) ^ 2 := by rw [div_le_iff₀ hnf0]; linarith
      have h3 : eps * μ ^ 2 ≤ 1 / 10 ^ 5 * 64 := mul_le_mul heps2 (by nlinarith) (by positivity) (by norm_num)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by nlinarith) (by norm_num)).mp h1
  -- the normalised keys
  have hratio : ∀ i : Fin m, i.val < nf → |(kl (g, j) (0, i)).val / ρ - μ| ≤ μ / 110 := by
    intro i h
    have h1 := abs_le.mp (hused (0, i) ⟨rfl, h⟩).2
    rw [abs_le]; constructor
    · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hρ0]
      nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hρ0]
      nlinarith
  have hgμ : 0 < gn * μ := by positivity
  have hgμb : gn * μ ≤ 2 ^ 13 := by
    calc gn * μ ≤ 2 ^ 10 * 8 := mul_le_mul hgn2 hμ8 hμ.le (by norm_num)
      _ = 2 ^ 13 := by norm_num
  have msz13 : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 13 := by linarith
  have hN := norm_pr hK heps A.kn (by linarith) (by linarith) hkn kl (g, j) hfin hbd60 mszN
  have hn1 : ∀ i : Fin m, i.val < nf → ‖pr (K.norm A.kn kl (g, j)) i - ((gn * μ : ℝ) : ℂ)‖ ≤ gn * μ / 57 + 2 * (2:ℝ) ^ (-110:ℤ) := by
    intro i h
    have h1 := hN i
    have e1 : pr (kl (g, j)) i = (((kl (g, j) (0, i)).val : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [pr, (hunused (1, i) (by simp)).2]
    have e2 : ((gn / ρ : ℝ) : ℂ) * pr (kl (g, j)) i = ((gn * ((kl (g, j) (0, i)).val / ρ) : ℝ) : ℂ) := by
      rw [e1, ← Complex.ofReal_mul]; congr 1; ring
    have h2 := hratio i h
    have h3 : ‖((gn * ((kl (g, j) (0, i)).val / ρ) : ℝ) : ℂ) - ((gn * μ : ℝ) : ℂ)‖ ≤ gn * μ / 110 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (show 0 < gn by linarith)]
      calc gn * |(kl (g, j) (0, i)).val / ρ - μ| ≤ gn * (μ / 110) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = _ := by ring
    have h4 : gn / ρ * ‖pr (kl (g, j)) i‖ ≤ gn * μ * (111 / 110) := by
      have : gn / ρ * ‖pr (kl (g, j)) i‖ = ‖((gn / ρ : ℝ) : ℂ) * pr (kl (g, j)) i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [this, e2]
      have a1 := norm_sub_norm_le ((gn * ((kl (g, j) (0, i)).val / ρ) : ℝ) : ℂ) ((gn * μ : ℝ) : ℂ)
      rw [Complex.norm_real (gn * μ), Real.norm_of_nonneg hgμ.le] at a1
      linarith
    rw [e2] at h1
    have h5 := norm_sub_le_norm_sub_add_norm_sub (pr (K.norm A.kn kl (g, j)) i) ((gn * ((kl (g, j) (0, i)).val / ρ) : ℝ) : ℂ) ((gn * μ : ℝ) : ℂ)
    linarith
  have hn2 : ∀ i : Fin m, nf ≤ i.val → ‖pr (K.norm A.kn kl (g, j)) i‖ ≤ 2 * (2:ℝ) ^ (-110:ℤ) := by
    intro i h
    have h1 := hN i
    have e1 : pr (kl (g, j)) i = 0 := by
      apply Complex.ext <;> simp [pr, (hunused (1, i) (by simp)).2, (hunused (0, i) (by simp [h])).2]
    rw [e1, mul_zero, sub_zero, _root_.norm_zero, mul_zero, mul_zero, zero_add] at h1
    exact h1
  -- the rotation
  have hcHD : Sz Ns (Fintype.card (HD m)) := by rw [cardHD]; exact mszN
  have hNb := fun f => norm_bd hK heps A.kn kl (g, j) f (W := 2 ^ 10) (by norm_num) (by norm_num) (hkn f).1
    (by rw [(hkn f).2, abs_of_nonneg (by linarith)]; exact hgn2) hfin hbd60 hcHD
  have hrope := rope_pr hK (fun h p f => K.norm A.kn kl (h, p) f) g j hj (fun f => (hNb f).1)
    (fun f => (hNb f).2.trans (by rw [h40, cardHD]; norm_num at msz ⊢; linarith)) i
  have e0 : K.rope (fun h p f => K.norm A.kn kl (h, p) f) g j = K.kRows A a g j := rfl
  rw [e0] at hrope
  have hq1 : (2:ℝ) ^ (-100:ℤ) = 1024 * (2:ℝ) ^ (-110:ℤ) := by
    rw [show (-100:ℤ) = 10 + (-110) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  have hq2 : (2:ℝ) ^ (-130:ℤ) ≤ (2:ℝ) ^ (-110:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq0 : (0:ℝ) < (2:ℝ) ^ (-110:ℤ) := by positivity
  rw [hq1]
  generalize (2:ℝ) ^ (-110:ℤ) = q at *
  generalize (2:ℝ) ^ (-130:ℤ) = q' at *
  constructor
  · intro h
    have h1 := hn1 i h
    have h2 : ‖pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i * rot (j * theta base m i) - ((gn * μ : ℝ) : ℂ) * rot (j * theta base m i)‖ ≤
        gn * μ / 57 + 2 * q := by
      rw [← sub_mul, norm_mul, norm_rot, mul_one]; exact h1
    have h3 : ‖pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i‖ ≤ gn * μ * (58 / 57) + 2 * q := by
      have a1 := norm_sub_norm_le (pr (K.norm A.kn kl (g, j)) i) ((gn * μ : ℝ) : ℂ)
      rw [Complex.norm_real (gn * μ), Real.norm_of_nonneg hgμ.le] at a1
      show ‖pr (K.norm A.kn kl (g, j)) i‖ ≤ _
      linarith
    have h4 := norm_sub_le_norm_sub_add_norm_sub (pr (K.kRows A a g j) i)
      (pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i * rot (j * theta base m i)) (((gn * μ : ℝ) : ℂ) * rot (j * theta base m i))
    linarith
  · intro h
    have h1 := hn2 i h
    have h3 : ‖pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i‖ ≤ 2 * q := h1
    have a1 := norm_sub_norm_le (pr (K.kRows A a g j) i) (pr ((fun h p f => K.norm A.kn kl (h, p) f) g j) i * rot (j * theta base m i))
    rw [norm_mul, norm_rot, mul_one] at a1
    linarith

end NetSem
