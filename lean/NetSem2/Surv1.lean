/-
NetSem2.Surv1: sharper consequences of contract v2 (`Kernel.Ok2`), for the original layers of a real model and for its output head.
* A row read after a norm is bounded by Cauchy-Schwarz: the squares of a normalised row add up to at most its length, so
  `sum_c |w_c a_c| <= (101/100) * sqrt(sum_c (w_c n_c)^2) * sqrt(d)` up to 2^-60, where `n` is the norm's weight.
* The norm and the matrix products are bounded with their true relative errors (1/100 for the norm, (257/256)^2 for a product
  with its final rounding) instead of a factor 2.
* For certificates: the sums of squares and of sizes that the conditions use are whole numbers times a power of two.
-/
import NetSem2.Bounds2

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the squares of a normalised row add up to at most its length -/
theorem sum_sq_div_rho (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) :
    ∑ c, ((x c).val / rho eps x) ^ 2 ≤ Fintype.card κ := by
  have hr := rho_pos heps x
  have h2 := rho_sq heps x
  have e : ∑ c, ((x c).val / rho eps x) ^ 2 = (∑ c, (x c).val ^ 2) / rho eps x ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => div_pow _ _ 2
  rw [e, div_le_iff₀ (by positivity)]
  have hS : 0 ≤ ∑ c, (x c).val ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn : (0:ℝ) < Fintype.card κ := by exact_mod_cast h0
    have hn0 : (Fintype.card κ : ℝ) ≠ 0 := hn.ne'
    have e2 : (Fintype.card κ : ℝ) * ((∑ c, (x c).val ^ 2) / Fintype.card κ) = ∑ c, (x c).val ^ 2 := by
      field_simp
    rw [h2, mul_add, e2]
    nlinarith

/-- the sizes of a normalised row add up to at most its length -/
theorem sum_abs_div_rho (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) :
    ∑ c, |(x c).val / rho eps x| ≤ Fintype.card κ := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => |(x c).val / rho eps x|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := sum_sq_div_rho heps x
  have h3 : (∑ c, |(x c).val / rho eps x|) ^ 2 ≤ (Fintype.card κ : ℝ) ^ 2 := by
    calc _ ≤ (∑ c, ((x c).val / rho eps x) ^ 2) * Fintype.card κ := h1
      _ ≤ Fintype.card κ * Fintype.card κ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity) (by norm_num)).mp h3

/-- Cauchy-Schwarz, with bounds in place of square roots -/
theorem cs_le {κ : Type} [Fintype κ] (a b : κ → ℝ) {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (ha : ∑ c, a c ^ 2 ≤ R ^ 2) (hb : ∑ c, b c ^ 2 ≤ D ^ 2) : ∑ c, |a c| * |b c| ≤ R * D := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => |a c|) (fun c => |b c|)
  simp only [sq_abs] at h1
  have h2 : (∑ c, |a c| * |b c|) ^ 2 ≤ (R * D) ^ 2 := by
    calc _ ≤ (∑ c, a c ^ 2) * ∑ c, b c ^ 2 := h1
      _ ≤ R ^ 2 * D ^ 2 := mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (R * D) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity) (by norm_num)).mp h2

/-- the weighted norm against its exact value `w_c * x_c / rho`: relative error 1/100, plus 2^-100
(the norm's own error 2^-10 and two roundings) -/
theorem norm_close2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16)
    (i : I) (c : κ) (hw : (w c).fin) (hwb : |(w c).val| ≤ 2 ^ 20) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧
      |(K.norm w x i c).val - (w c).val * ((x i c).val / rho eps (x i))| ≤
        |(w c).val * ((x i c).val / rho eps (x i))| / 100 + (2:ℝ) ^ (-100:ℤ) := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hn hx hxb c
  set y := (x i c).val / rho eps (x i) with hy
  have hyb : |y| ≤ 2 ^ 16 := (div_rho_le heps (x i) c).trans hn.real
  have h10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
  rw [h10] at ht
  have hy0 := abs_nonneg y
  have htb : |t| ≤ |y| * (1 + 1 / 1024) := by have := abs_le_of_close ht; linarith
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have e1 := hr.err (by rw [h120]; nlinarith)
  have hq0 : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
  have hq1 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  -- the rounded norm without its weight
  have hry : |(K.rms x i c).val - y| ≤ 1281 / 262144 * |y| + (2:ℝ) ^ (-134:ℤ) := by
    have h3 := abs_sub_le (K.rms x i c).val t y
    have h4 : |t| / 256 ≤ 1025 / 262144 * |y| := by linarith
    linarith
  have hrb : |(K.rms x i c).val| ≤ 263425 / 262144 * |y| + (2:ℝ) ^ (-134:ℤ) := by
    have := abs_le_of_close hry; linarith
  have hrb2 : |(K.rms x i c).val| ≤ 2 ^ 18 := by nlinarith
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw hr.fin (by
    show |(w c).val * (K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [abs_mul, h120]
    calc |(w c).val| * |(K.rms x i c).val| ≤ 2 ^ 20 * 2 ^ 18 := mul_le_mul hwb hrb2 (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 120 := by norm_num)
  have hm' : IsRound ((w c).val * (K.rms x i c).val) (K.norm w x i c) := hm
  refine ⟨hm'.fin, ?_⟩
  have hwr : |(w c).val * (K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [abs_mul, h120]
    calc |(w c).val| * |(K.rms x i c).val| ≤ 2 ^ 20 * 2 ^ 18 := mul_le_mul hwb hrb2 (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 120 := by norm_num
  have e2 := hm'.err hwr
  have hW0 := abs_nonneg (w c).val
  have k1 : |(w c).val * (K.rms x i c).val - (w c).val * y| ≤
      1281 / 262144 * (|(w c).val| * |y|) + |(w c).val| * (2:ℝ) ^ (-134:ℤ) := by
    rw [← mul_sub, abs_mul]
    calc |(w c).val| * |(K.rms x i c).val - y| ≤ |(w c).val| * (1281 / 262144 * |y| + (2:ℝ) ^ (-134:ℤ)) :=
          mul_le_mul_of_nonneg_left hry hW0
      _ = _ := by ring
  have k2 : |(w c).val * (K.rms x i c).val| ≤ 263425 / 262144 * (|(w c).val| * |y|) + |(w c).val| * (2:ℝ) ^ (-134:ℤ) := by
    rw [abs_mul]
    calc |(w c).val| * |(K.rms x i c).val| ≤ |(w c).val| * (263425 / 262144 * |y| + (2:ℝ) ^ (-134:ℤ)) :=
          mul_le_mul_of_nonneg_left hrb hW0
      _ = _ := by ring
  have k3 : |(w c).val * y| = |(w c).val| * |y| := abs_mul _ _
  have k4 : |(w c).val| * (2:ℝ) ^ (-134:ℤ) ≤ 2 ^ 20 * (2:ℝ) ^ (-134:ℤ) := mul_le_mul_of_nonneg_right hwb hq0.le
  have k5 : (2:ℝ) ^ 20 * (2:ℝ) ^ (-134:ℤ) = (2:ℝ) ^ (-114:ℤ) := by
    rw [show (2:ℝ) ^ 20 = (2:ℝ) ^ (20:ℤ) by norm_num, ← zpow_add₀ two_ne']; norm_num
  have k6 : (2:ℝ) ^ (-114:ℤ) ≤ (2:ℝ) ^ (-100:ℤ) / 4 := by
    rw [show (2:ℝ) ^ (-100:ℤ) = (2:ℝ) ^ (-114:ℤ) * 2 ^ 14 by
      rw [show (2:ℝ) ^ 14 = (2:ℝ) ^ (14:ℤ) by norm_num, ← zpow_add₀ two_ne']; norm_num]
    have : (0:ℝ) < (2:ℝ) ^ (-114:ℤ) := by positivity
    nlinarith
  have k7 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-114:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tri := abs_sub_le (K.norm w x i c).val ((w c).val * (K.rms x i c).val) ((w c).val * y)
  rw [k3]
  have hWy := mul_nonneg hW0 hy0
  linarith

/-- the weighted norm, size: finite and at most `(101/100) |w_c| |x_c / rho| + 2^-100` -/
theorem norm_le2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16)
    (i : I) (c : κ) (hw : (w c).fin) (hwb : |(w c).val| ≤ 2 ^ 20) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧
      |(K.norm w x i c).val| ≤ 101 / 100 * (|(w c).val| * |(x i c).val / rho eps (x i)|) + (2:ℝ) ^ (-100:ℤ) := by
  obtain ⟨h1, h2⟩ := norm_close2 hK heps w x i c hw hwb hx hxb hn
  refine ⟨h1, ?_⟩
  have h3 := abs_le_of_close h2
  rw [abs_mul] at h3
  linarith

/-- the weighted norm, crude size: at most 2^37 -/
theorem norm_le37 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16)
    (i : I) (c : κ) (hw : (w c).fin) (hwb : |(w c).val| ≤ 2 ^ 20) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ |(K.norm w x i c).val| ≤ 2 ^ 37 := by
  obtain ⟨h1, h2⟩ := norm_le2 hK heps w x i c hw hwb hx hxb hn
  refine ⟨h1, h2.trans ?_⟩
  have hyb : |(x i c).val / rho eps (x i)| ≤ 2 ^ 16 := (div_rho_le heps (x i) c).trans hn.real
  have h3 : |(w c).val| * |(x i c).val / rho eps (x i)| ≤ 2 ^ 20 * 2 ^ 16 :=
    mul_le_mul hwb hyb (abs_nonneg _) (by positivity)
  have h4 : (2:ℝ) ^ (-100:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  linarith

/-- one entry of a matrix product read after a norm with weight `n`, against the exact normalised row `y = x / rho`:
the sum of the sizes of the products is at most `(101/100) sum_c |W_c n_c| |y_c|`, plus 2^-60 -/
theorem row_sum2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {T : ℕ} {κ : Type} [Fintype κ] (W n : κ → B16)
    (x : Fin T → κ → B16) (j : Fin T) (hW : ∀ c, |(W c).val| ≤ 2 ^ 20) (hn : ∀ c, (n c).fin ∧ |(n c).val| ≤ 2 ^ 20)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hN : Sz2 Ns (Fintype.card κ)) :
    ∑ c, |(W c).val * (K.norm n x j c).val| ≤
      101 / 100 * ∑ c, |(W c).val * (n c).val| * |(x j c).val / rho eps (x j)| + (2:ℝ) ^ (-60:ℤ) := by
  have h1 : ∀ c, |(W c).val * (K.norm n x j c).val| ≤
      101 / 100 * (|(W c).val * (n c).val| * |(x j c).val / rho eps (x j)|) + 2 ^ 20 * (2:ℝ) ^ (-100:ℤ) := by
    intro c
    have h2 := (norm_le2 hK heps n x j c (hn c).1 (hn c).2 (fun c => (hx c).1) (fun c => (hx c).2) hN).2
    rw [abs_mul, abs_mul (W c).val]
    have hW0 := abs_nonneg (W c).val
    calc |(W c).val| * |(K.norm n x j c).val| ≤
          |(W c).val| * (101 / 100 * (|(n c).val| * |(x j c).val / rho eps (x j)|) + (2:ℝ) ^ (-100:ℤ)) :=
          mul_le_mul_of_nonneg_left h2 hW0
      _ = 101 / 100 * (|(W c).val| * |(n c).val| * |(x j c).val / rho eps (x j)|) + |(W c).val| * (2:ℝ) ^ (-100:ℤ) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hW c) (show (0:ℝ) ≤ (2:ℝ) ^ (-100:ℤ) by positivity))
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card κ : ℝ) ≤ 2 ^ 16 := hN.real
  have h3 : (Fintype.card κ : ℝ) * (2 ^ 20 * (2:ℝ) ^ (-100:ℤ)) ≤ (2:ℝ) ^ (-60:ℤ) := by
    have e : (2:ℝ) ^ (-60:ℤ) = 2 ^ 16 * (2 ^ 20 * (2:ℝ) ^ (-100:ℤ)) * 2 ^ 4 := by
      rw [show (2:ℝ) ^ 16 = (2:ℝ) ^ (16:ℤ) by norm_num, show (2:ℝ) ^ 20 = (2:ℝ) ^ (20:ℤ) by norm_num,
        show (2:ℝ) ^ 4 = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne', ← zpow_add₀ two_ne', ← zpow_add₀ two_ne']
      norm_num
    rw [e]
    have h4 : (0:ℝ) ≤ 2 ^ 20 * (2:ℝ) ^ (-100:ℤ) := by positivity
    have h5 := mul_le_mul_of_nonneg_right hc h4
    nlinarith
  linarith

/-- the same with a bound `R` on the root of the sum of squares of `W_c n_c` and `sqrt (length) <= D` (Cauchy-Schwarz) -/
theorem row_l2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {T : ℕ} {κ : Type} [Fintype κ] (W n : κ → B16)
    (x : Fin T → κ → B16) (j : Fin T) (hW : ∀ c, |(W c).val| ≤ 2 ^ 20) (hn : ∀ c, (n c).fin ∧ |(n c).val| ≤ 2 ^ 20)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hN : Sz2 Ns (Fintype.card κ)) {R D : ℝ} (hR0 : 0 ≤ R) (hD0 : 0 ≤ D)
    (hR : ∑ c, ((W c).val * (n c).val) ^ 2 ≤ R ^ 2) (hD : (Fintype.card κ : ℝ) ≤ D ^ 2) :
    ∑ c, |(W c).val * (K.norm n x j c).val| ≤ 101 / 100 * (R * D) + (2:ℝ) ^ (-60:ℤ) := by
  have h1 := row_sum2 hK heps W n x j hW hn hx hN
  have h2 := cs_le (fun c => (W c).val * (n c).val) (fun c => (x j c).val / rho eps (x j)) hR0 hD0 hR
    ((sum_sq_div_rho heps (x j)).trans hD)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 101 / 100 by norm_num)
  linarith

/-- the same with entries `|W_c| <= 2^14` only: at most `(101/100) 2^34 length + 2^-60` -/
theorem row_crude (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {T : ℕ} {κ : Type} [Fintype κ] (W n : κ → B16)
    (x : Fin T → κ → B16) (j : Fin T) (hW : ∀ c, |(W c).val| ≤ 2 ^ 14) (hn : ∀ c, (n c).fin ∧ |(n c).val| ≤ 2 ^ 20)
    (hx : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hN : Sz2 Ns (Fintype.card κ)) :
    ∑ c, |(W c).val * (K.norm n x j c).val| ≤ 101 / 100 * (2 ^ 34 * Fintype.card κ) + (2:ℝ) ^ (-60:ℤ) := by
  have h1 := row_sum2 hK heps W n x j (fun c => (hW c).trans (by norm_num)) hn hx hN
  have h2 : ∑ c, |(W c).val * (n c).val| * |(x j c).val / rho eps (x j)| ≤ ∑ c, 2 ^ 34 * |(x j c).val / rho eps (x j)| := by
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul]
    calc |(W c).val| * |(n c).val| ≤ 2 ^ 14 * 2 ^ 20 := mul_le_mul (hW c) (hn c).2 (abs_nonneg _) (by positivity)
      _ = 2 ^ 34 := by norm_num
  rw [← Finset.mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_abs_div_rho heps (x j)) (show (0:ℝ) ≤ 2 ^ 34 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (show (0:ℝ) ≤ 101 / 100 by norm_num)
  linarith

/-- one entry of a matrix product, with the true error factor `(257/256)^2` (sum within 2^-8, then one rounding) -/
theorem lin_le2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hn : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) {A : ℝ}
    (hA : ∑ j, |(w i j).val * (x p j).val| ≤ A) (hA2 : A ≤ 2 ^ 100) {s : ℤ} (hs : 0 ≤ s) (hs2 : s ≤ 100)
    (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    (K.lin w x p i).fin ∧ |(K.lin w x p i).val| ≤ (257 / 256) ^ 2 * A + (2:ℝ) ^ (-20:ℤ) := by
  obtain ⟨t, hr, ht⟩ := lin_err2 hK w x p i hn hw hx (hA.trans hA2) hs hsz
  refine ⟨hr.fin, ?_⟩
  have h3 : |∑ j, (w i j).val * (x p j).val| ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.abs_sum_le_sum_abs _ _
  have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  rw [h8] at ht
  have hq : (2:ℝ) ^ (s - 125) ≤ (2:ℝ) ^ (-25:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hq25 : (2:ℝ) ^ (-25:ℤ) = 1 / 33554432 := by norm_num [zpow_neg]
  have hS : 0 ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htb : |t| ≤ 257 / 256 * A + 1 / 33554432 := by
    have h4 := abs_le_of_close ht
    have h5 : (2:ℝ) ^ (s - 125) ≤ 1 / 33554432 := hq.trans hq25.le
    generalize (2:ℝ) ^ (s - 125) = q at h4 h5
    linarith
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have e := hr.err (by rw [h120]; linarith)
  have h6 := abs_le_of_close e
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 33554432 := by
    rw [← hq25]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h20 : (2:ℝ) ^ (-20:ℤ) = 1 / 1048576 := by norm_num [zpow_neg]
  rw [h20]
  nlinarith [abs_nonneg t]

/-! ### for certificates: the conditions in whole units -/

/-- a sum of squares of products of stored numbers is a whole number of units 2^-532 -/
theorem sum_sq_units {κ : Type} [Fintype κ] (w n : κ → B16) :
    ∑ c, ((w c).val * (n c).val) ^ 2 = ((∑ c, ((w c).ival * (n c).ival) ^ 2 : ℤ) : ℝ) * (2:ℝ) ^ (-532:ℤ) := by
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold B16.val
  have e : (2:ℝ) ^ (-532:ℤ) = ((2:ℝ) ^ (-133:ℤ)) ^ 4 := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [e]; ring

/-- a sum of sizes of stored numbers is a whole number of units 2^-133 -/
theorem sum_abs_units {κ : Type} [Fintype κ] (w : κ → B16) :
    ∑ c, |(w c).val| = ((∑ c, (w c).mag : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold B16.val
  rw [abs_mul, abs_of_pos unit_pos]
  congr 1
  have := abs_ival (w c)
  rw [← Int.cast_abs, this]; push_cast; rfl

end NetSem2
