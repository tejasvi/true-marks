/-
NetSem.Copy: the attention score of the marker against every earlier token, and the exact copy of the token at distance `δ`.
-/
import NetSem.Pick

open scoped BigOperators ComplexConjugate
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- exact score profile of a query `Q` as a function of the distance `n`, over the first `nf` rotary pairs -/
noncomputable def Cfun (base : ℝ) {m : ℕ} (Q : HD m → B16) (nf : ℕ) (n : ℝ) : ℝ :=
  ∑ i : Fin m, if i.val < nf then (pr Q i * rot (n * theta base m i)).re else 0

/-- total size of a query over the first `nf` rotary pairs -/
noncomputable def Bsum {m : ℕ} (Q : HD m → B16) (nf : ℕ) : ℝ := ∑ i : Fin m, if i.val < nf then ‖pr Q i‖ else 0

theorem Bsum_nonneg {m : ℕ} (Q : HD m → B16) (nf : ℕ) : 0 ≤ Bsum Q nf :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

theorem Cfun_le {m : ℕ} (Q : HD m → B16) (nf : ℕ) (n : ℝ) : |Cfun base Q nf n| ≤ Bsum Q nf := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_rot, mul_one]
  · simp

/-- sums over the pairs of a rotated query and a rotated constant key -/
theorem score_near {m : ℕ} (u v : Fin m → ℂ) (Q : HD m → B16) (nf : ℕ) {lam g p j t : ℝ} (hlam : 0 < lam) (hg : 0 < g) (ht : 0 ≤ t)
    (ht2 : t ≤ (2:ℝ) ^ (-75:ℤ)) (hm : (m:ℝ) ≤ 2 ^ 11) (hg2 : g ≤ 2 ^ 13) (hQ : ∀ i, lam * ‖pr Q i‖ ≤ 2 ^ 45)
    (hu : ∀ i, ‖u i - (lam : ℂ) * pr Q i * rot (p * theta base m i)‖ ≤ lam * ‖pr Q i‖ / 27 + t)
    (hv1 : ∀ i, i.val < nf → ‖v i - (g : ℂ) * rot (j * theta base m i)‖ ≤ g / 24 + t)
    (hv2 : ∀ i, nf ≤ i.val → ‖v i‖ ≤ t) :
    |∑ i, (u i * conj (v i)).re - lam * g * Cfun base Q nf (p - j)| ≤ lam * g * (Bsum Q nf / 12) + 1 / 1000 := by
  have ht3 : t ≤ 1 / 2 ^ 70 := ht2.trans (by
    calc (2:ℝ) ^ (-75:ℤ) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 70 := by norm_num [zpow_neg])
  have small : ∀ y : ℝ, 0 ≤ y → y ≤ 2 ^ 46 → t * y ≤ 1 / 2 ^ 24 := by
    intro y hy0 hy
    calc t * y ≤ 1 / 2 ^ 70 * 2 ^ 46 := mul_le_mul ht3 hy hy0 (by positivity)
      _ = 1 / 2 ^ 24 := by norm_num
  have hterm : ∀ i, |(u i * conj (v i)).re - lam * g * (if i.val < nf then (pr Q i * rot ((p - j) * theta base m i)).re else 0)| ≤
      lam * g * ((if i.val < nf then ‖pr Q i‖ else 0) / 12) + 1 / 2 ^ 22 := by
    intro i
    set nQ := ‖pr Q i‖ with hnQ
    have hnQ0 : 0 ≤ nQ := norm_nonneg _
    have hLQ : 0 ≤ lam * nQ := by positivity
    have hu' : ‖u i‖ ≤ lam * nQ * (28 / 27) + t := by
      have a1 := norm_sub_norm_le (u i) ((lam : ℂ) * pr Q i * rot (p * theta base m i))
      rw [norm_mul, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le] at a1
      have := hu i; linarith
    have hQi := hQ i
    split_ifs with h
    · have h1 := hv1 i h
      have h2 := hu i
      set U := (lam : ℂ) * pr Q i * rot (p * theta base m i) with hU
      set W := (g : ℂ) * rot (j * theta base m i) with hW
      have nU : ‖U‖ = lam * nQ := by rw [hU, norm_mul, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have nW : ‖W‖ = g := by rw [hW, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hg.le]
      have e1 : U * conj W = ((lam * g : ℝ) : ℂ) * (pr Q i * rot ((p - j) * theta base m i)) := by
        rw [hU, hW, map_mul, Complex.conj_ofReal, sub_mul, ← rot_mul_conj]; push_cast; ring
      have e2 : (U * conj W).re = lam * g * (pr Q i * rot ((p - j) * theta base m i)).re := by
        rw [e1, Complex.re_ofReal_mul]
      have e3 : u i * conj (v i) - U * conj W = (u i - U) * conj (v i) + U * conj (v i - W) := by rw [map_sub]; ring
      have nv : ‖v i‖ ≤ g * (25 / 24) + t := by
        have a1 := norm_sub_norm_le (v i) W; rw [nW] at a1; linarith
      rw [← e2, ← Complex.sub_re, e3]
      refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, nU]
      have b1 : ‖u i - U‖ * ‖v i‖ ≤ (lam * nQ / 27 + t) * (g * (25 / 24) + t) := mul_le_mul h2 nv (norm_nonneg _) (by positivity)
      have b2 : lam * nQ * ‖v i - W‖ ≤ lam * nQ * (g / 24 + t) := mul_le_mul_of_nonneg_left h1 hLQ
      have c1 := small (g * (25 / 24)) (by positivity) (by norm_num at hg2 ⊢; linarith)
      have c2 := small t ht (ht3.trans (by norm_num))
      have c3 := small (lam * nQ) hLQ (by norm_num at hQi ⊢; linarith)
      have e4 : (lam * nQ / 27 + t) * (g * (25 / 24) + t) + lam * nQ * (g / 24 + t) =
          lam * nQ * g * (25 / 648 + 1 / 24) + (t * (g * (25 / 24)) + t * t + t * (lam * nQ) * (28 / 27)) := by ring
      have e5 : 0 ≤ lam * nQ * g := by positivity
      have e6 : (1:ℝ) / 2 ^ 22 = 4 * (1 / 2 ^ 24) := by norm_num
      rw [e6]
      calc _ ≤ (lam * nQ / 27 + t) * (g * (25 / 24) + t) + lam * nQ * (g / 24 + t) := add_le_add b1 b2
        _ = _ := e4
        _ ≤ lam * g * (nQ / 12) + 4 * (1 / 2 ^ 24) := by
            have e7 : lam * g * (nQ / 12) = lam * nQ * g * (1 / 12) := by ring
            rw [e7]; linarith
    · rw [mul_zero, sub_zero, zero_div, mul_zero, zero_add]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      have h1 := hv2 i (not_lt.mp h)
      have b1 : ‖u i‖ * ‖v i‖ ≤ (lam * nQ * (28 / 27) + t) * t := mul_le_mul hu' h1 (norm_nonneg _) (by positivity)
      have c2 := small t ht (ht3.trans (by norm_num))
      have c3 := small (lam * nQ) hLQ (by norm_num at hQi ⊢; linarith)
      have e6 : (1:ℝ) / 2 ^ 22 = 4 * (1 / 2 ^ 24) := by norm_num
      rw [e6]
      calc _ ≤ (lam * nQ * (28 / 27) + t) * t := b1
        _ = t * (lam * nQ) * (28 / 27) + t * t := by ring
        _ ≤ _ := by linarith
  have e : ∑ i, (u i * conj (v i)).re - lam * g * Cfun base Q nf (p - j) =
      ∑ i, ((u i * conj (v i)).re - lam * g * (if i.val < nf then (pr Q i * rot ((p - j) * theta base m i)).re else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m:ℝ) * (1 / 2 ^ 22) ≤ 1 / 1000 := by
    calc (m:ℝ) * (1 / 2 ^ 22) ≤ 2 ^ 11 * (1 / 2 ^ 22) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ 1 / 1000 := by norm_num
  exact add_le_add le_rfl this

/-- under the same conditions the single products add up to little more than the scale of the score: nothing large cancels -/
theorem score_abs {m : ℕ} (u v : Fin m → ℂ) (Q : HD m → B16) (nf : ℕ) {lam g p j t : ℝ} (hlam : 0 < lam) (hg : 0 < g) (ht : 0 ≤ t)
    (ht2 : t ≤ (2:ℝ) ^ (-75:ℤ)) (hm : (m:ℝ) ≤ 2 ^ 11) (hg2 : g ≤ 2 ^ 13) (hQ : ∀ i, lam * ‖pr Q i‖ ≤ 2 ^ 45)
    (hu : ∀ i, ‖u i - (lam : ℂ) * pr Q i * rot (p * theta base m i)‖ ≤ lam * ‖pr Q i‖ / 27 + t)
    (hv1 : ∀ i, i.val < nf → ‖v i - (g : ℂ) * rot (j * theta base m i)‖ ≤ g / 24 + t)
    (hv2 : ∀ i, nf ≤ i.val → ‖v i‖ ≤ t) :
    ∑ i, ‖u i‖ * ‖v i‖ ≤ lam * g * (Bsum Q nf * (13 / 12)) + 1 / 1000 := by
  have ht3 : t ≤ 1 / 2 ^ 70 := ht2.trans (by
    calc (2:ℝ) ^ (-75:ℤ) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 70 := by norm_num [zpow_neg])
  have small : ∀ y : ℝ, 0 ≤ y → y ≤ 2 ^ 46 → t * y ≤ 1 / 2 ^ 24 := by
    intro y hy0 hy
    calc t * y ≤ 1 / 2 ^ 70 * 2 ^ 46 := mul_le_mul ht3 hy hy0 (by positivity)
      _ = 1 / 2 ^ 24 := by norm_num
  have hterm : ∀ i, ‖u i‖ * ‖v i‖ ≤ lam * g * ((if i.val < nf then ‖pr Q i‖ else 0) * (13 / 12)) + 1 / 2 ^ 22 := by
    intro i
    set nQ := ‖pr Q i‖ with hnQ
    have hnQ0 : 0 ≤ nQ := norm_nonneg _
    have hLQ : 0 ≤ lam * nQ := by positivity
    have hu' : ‖u i‖ ≤ lam * nQ * (28 / 27) + t := by
      have a1 := norm_sub_norm_le (u i) ((lam : ℂ) * pr Q i * rot (p * theta base m i))
      rw [norm_mul, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hlam.le] at a1
      have := hu i; linarith
    have hQi := hQ i
    have c2 := small t ht (ht3.trans (by norm_num))
    have c3 := small (lam * nQ) hLQ (by norm_num at hQi ⊢; linarith)
    have e6 : (1:ℝ) / 2 ^ 22 = 4 * (1 / 2 ^ 24) := by norm_num
    split_ifs with h
    · have h1 := hv1 i h
      have nv : ‖v i‖ ≤ g * (25 / 24) + t := by
        have a1 := norm_sub_norm_le (v i) ((g : ℂ) * rot (j * theta base m i))
        rw [norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_of_nonneg hg.le] at a1; linarith
      have b1 : ‖u i‖ * ‖v i‖ ≤ (lam * nQ * (28 / 27) + t) * (g * (25 / 24) + t) := mul_le_mul hu' nv (norm_nonneg _) (by positivity)
      have c1 := small (g * (25 / 24)) (by positivity) (by norm_num at hg2 ⊢; linarith)
      have e4 : (lam * nQ * (28 / 27) + t) * (g * (25 / 24) + t) =
          lam * nQ * g * (700 / 648) + (t * (g * (25 / 24)) + t * t + t * (lam * nQ) * (28 / 27)) := by ring
      have e5 : 0 ≤ lam * nQ * g := by positivity
      have e7 : lam * g * (nQ * (13 / 12)) = lam * nQ * g * (13 / 12) := by ring
      rw [e4] at b1
      rw [e6, e7]; linarith
    · have h1 := hv2 i (not_lt.mp h)
      have b1 : ‖u i‖ * ‖v i‖ ≤ (lam * nQ * (28 / 27) + t) * t := mul_le_mul hu' h1 (norm_nonneg _) (by positivity)
      have e4 : (lam * nQ * (28 / 27) + t) * t = t * (lam * nQ) * (28 / 27) + t * t := by ring
      rw [e4] at b1
      rw [zero_mul, mul_zero, zero_add, e6]; linarith
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m:ℝ) * (1 / 2 ^ 22) ≤ 1 / 1000 := by
    calc (m:ℝ) * (1 / 2 ^ 22) ≤ 2 ^ 11 * (1 / 2 ^ 22) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ 1 / 1000 := by norm_num
  exact add_le_add le_rfl this

/-- the sum of the sizes of all products of two stored vectors, pair by pair -/
theorem abs_sum_pairs {m : ℕ} (q k : HD m → B16) : ∑ f, |(q f).val * (k f).val| ≤ ∑ i, ‖pr q i‖ * ‖pr k i‖ := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hz : ∀ x : HD m → B16, ‖pr x i‖ ^ 2 = |(x (0, i)).val| ^ 2 + |(x (1, i)).val| ^ 2 := by
    intro x; rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; simp only [pr]; ring
  rw [abs_mul, abs_mul]
  have h1 := hz q; have h2 := hz k
  have a0 := abs_nonneg (q (0, i)).val; have a1 := abs_nonneg (q (1, i)).val
  have b0 := abs_nonneg (k (0, i)).val; have b1 := abs_nonneg (k (1, i)).val
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, h1, h2]
  nlinarith [sq_nonneg (|(q (0, i)).val| * |(k (1, i)).val| - |(q (1, i)).val| * |(k (0, i)).val|)]

/-- the conditions on the key rows: on the used pairs they are one functional `w`, positive on every ordinary token -/
structure KeySpec (A : Layer d H G m F) (E : Fin V → Fin d → B16) (M : Fin V) (c0 : Fin d) (eps gn μ : ℝ) (nf : ℕ) (w : Fin d → ℝ) :
    Prop where
  k : ∀ g f c, (A.k (g, f) c).fin ∧ (A.k (g, f) c).val = if f.1 = 0 ∧ f.2.val < nf then w c else 0
  kn : ∀ f, (A.kn f).fin ∧ (A.kn f).val = gn
  qn : ∀ f, (A.qn f).fin ∧ (A.qn f).val = gn
  w0 : w c0 = 0
  wsum : ∑ c, |w c| ≤ 2 ^ 30
  pos : ∀ t, t ≠ M → 17 * rho eps (E t) ≤ ∑ c, w c * (E t c).val - (∑ c, |w c * (E t c).val|) / 100
  cond : ∀ t, t ≠ M → (d:ℝ) / 8388608 * ∑ c, |w c * (E t c).val| ≤ (∑ c, w c * (E t c).val - (∑ c, |w c * (E t c).val|) / 100) / 5000
  gn1 : 1 ≤ gn
  gn2 : gn ≤ 2 ^ 10
  μ0 : 0 < μ
  μ2 : μ ^ 2 * nf = ((2 * m : ℕ) : ℝ)
  μ8 : μ ≤ 8
  nf0 : 0 < nf
  nfm : nf ≤ m

/-- the conditions on one reading head: its score profile has its maximum at distance `δ`, with a clear lead -/
structure ReadSpec (A : Layer d H G m F) (c0 : Fin d) (α base gn μ : ℝ) (nf Tmax : ℕ) (h : Fin H) (δ : ℕ) (slo shi : ℝ) : Prop where
  gap : ∀ n : ℕ, 1 ≤ n → n < Tmax → n ≠ δ →
    201 ≤ slo * (Cfun base (fun f => A.q (h, f) c0) nf δ - Cfun base (fun f => A.q (h, f) c0) nf n - Bsum (fun f => A.q (h, f) c0) nf / 6)
  self : 201 ≤ slo * (Cfun base (fun f => A.q (h, f) c0) nf δ - Bsum (fun f => A.q (h, f) c0) nf / 12)
  cap : shi * (Bsum (fun f => A.q (h, f) c0) nf * (13 / 12)) ≤ 4000
  slo0 : 0 < slo
  shi0 : 0 < shi
  lo : slo ^ 2 * (101 / 100 * ∑ f, (A.q (h, f) c0).val ^ 2) ≤ gn ^ 4 * μ ^ 2
  hi : gn ^ 4 * μ ^ 2 ≤ shi ^ 2 * (99 / 100 * ∑ f, (A.q (h, f) c0).val ^ 2)
  X : ((2 * m : ℕ) : ℝ) ≤ α ^ 2 * ∑ f, (A.q (h, f) c0).val ^ 2

/-- the sum `S` of a key functional over a normalised ordinary row -/
theorem key_sum (heps : 0 < eps) {A : Layer d H G m F} {E : Fin V → Fin d → B16} {M : Fin V} {c0 : Fin d} {gn μ : ℝ} {nf : ℕ}
    {w : Fin d → ℝ} (hS : KeySpec A E M c0 eps gn μ nf w) (hEb : ∀ t, t ≠ M → ∀ c, |(E t c).val| ≤ 2 ^ 20) (dszN : d ≤ 1024)
    (b : Fin d → B16) (t : Fin V) (ht : t ≠ M)
    (hb : ∀ c, |(b c).val - (E t c).val / rho eps (E t)| ≤ |(E t c).val / rho eps (E t)| / 125 + (2:ℝ) ^ (-110:ℤ)) :
    16 ≤ ∑ c, w c * (b c).val ∧ ∑ c, w c * (b c).val ≤ 2 ^ 50 ∧ ∑ c, |w c * (b c).val| ≤ 2 ^ 90 ∧
      (d:ℝ) / 8388608 * ∑ c, |w c * (b c).val| ≤ (∑ c, w c * (b c).val) / 4000 := by
  set r := rho eps (E t) with hr
  have hr0 : 0 < r := rho_pos heps _
  have hq0 : (0:ℝ) < (2:ℝ) ^ (-110:ℤ) := by positivity
  have hq1 : (2:ℝ) ^ (-110:ℤ) ≤ 1 / 2 ^ 80 := by
    calc (2:ℝ) ^ (-110:ℤ) ≤ (2:ℝ) ^ (-80:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 80 := by norm_num [zpow_neg]
  set q := (2:ℝ) ^ (-110:ℤ) with hq
  set P := ∑ c, w c * (E t c).val with hP
  set D := ∑ c, |w c * (E t c).val| with hD
  have hW0 : 0 ≤ ∑ c, |w c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : ∀ c, |w c * (b c).val - w c * (E t c).val / r| ≤ |w c * (E t c).val| / r / 125 + |w c| * q := by
    intro c
    rw [mul_div_assoc, ← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb c) (abs_nonneg _)).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hr0, abs_mul]; ring
  have hWq : (∑ c, |w c|) * q ≤ 1 / 2 ^ 50 := by
    calc (∑ c, |w c|) * q ≤ 2 ^ 30 * (1 / 2 ^ 80) := mul_le_mul hS.wsum hq1 hq0.le (by positivity)
      _ = 1 / 2 ^ 50 := by norm_num
  have h5 : |∑ c, w c * (b c).val - P / r| ≤ D / r / 125 + 1 / 2 ^ 50 := by
    rw [hP, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => h3 c).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul]
    exact add_le_add le_rfl hWq
  have h6 : ∑ c, |w c * (b c).val| ≤ D / r * (126 / 125) + 1 / 2 ^ 50 := by
    have h7 : ∀ c, |w c * (b c).val| ≤ |w c * (E t c).val| / r * (126 / 125) + |w c| * q := by
      intro c
      have := abs_le_of_close (h3 c)
      rw [abs_div, abs_of_pos hr0] at this
      linarith
    refine (Finset.sum_le_sum fun c _ => h7 c).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
    exact add_le_add le_rfl hWq
  have hpos := hS.pos t ht
  have hcond := hS.cond t ht
  have hDr0 : 0 ≤ D / r := by positivity
  -- divide the certificate by the scale
  have c1 : 17 ≤ P / r - D / r / 100 := by
    have : P / r - D / r / 100 = (P - D / 100) / r := by ring
    rw [this, le_div_iff₀ hr0]; exact hpos
  have c2 : (d:ℝ) / 8388608 * (D / r) ≤ (P / r - D / r / 100) / 5000 := by
    have e1 : (d:ℝ) / 8388608 * (D / r) = (d:ℝ) / 8388608 * D / r := by ring
    have e2 : (P / r - D / r / 100) / 5000 = (P - D / 100) / 5000 / r := by ring
    rw [e1, e2]; exact div_le_div_of_nonneg_right hcond hr0.le
  have hdr : (d:ℝ) / 8388608 ≤ 1 / 8192 := by have : (d:ℝ) ≤ 1024 := by exact_mod_cast dszN
                                              linarith
  have hd0 : 0 ≤ (d:ℝ) / 8388608 := by positivity
  -- crude size of the entries
  have hsz : D / r ≤ 2 ^ 30 * 2 ^ 11 := by
    have h8 : ∀ c, |w c * (E t c).val| / r ≤ |w c| * 2 ^ 11 := by
      intro c
      rw [abs_mul, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := div_rho_le heps (E t) c
      rw [abs_div, abs_of_pos hr0, Fintype.card_fin] at this
      have hdd : (d:ℝ) ≤ 1024 := by exact_mod_cast dszN
      linarith
    rw [hD, Finset.sum_div]
    refine (Finset.sum_le_sum fun c _ => h8 c).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hS.wsum (by positivity)
  have hPD : P / r ≤ D / r := div_le_div_of_nonneg_right ((le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)) hr0.le
  obtain ⟨a1, a2⟩ := abs_le.mp h5
  have t1 : (1:ℝ) / 2 ^ 50 ≤ 1 / 1000 := by norm_num
  refine ⟨by linarith, by norm_num at hsz ⊢; linarith, h6.trans (by norm_num at hsz ⊢; linarith), ?_⟩
  have h9 : (d:ℝ) / 8388608 * ∑ c, |w c * (b c).val| ≤ (d:ℝ) / 8388608 * (D / r) * (126 / 125) + 1 / 8192 * (1 / 1000) := by
    calc _ ≤ (d:ℝ) / 8388608 * (D / r * (126 / 125) + 1 / 2 ^ 50) := mul_le_mul_of_nonneg_left h6 hd0
      _ = (d:ℝ) / 8388608 * (D / r) * (126 / 125) + (d:ℝ) / 8388608 * (1 / 2 ^ 50) := by ring
      _ ≤ _ := by
          have := mul_le_mul hdr t1 (by positivity) (by norm_num)
          linarith
  linarith

/-- **Exact copy.**  In a context whose earlier tokens are all ordinary, the reading head at the marker's position `p` returns exactly the
value row of the token at distance `δ`. -/
theorem pick (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) {grp : Fin H → Fin G} {A : Layer d H G m F}
    {E : Fin V → Fin d → B16} {M : Fin V} {β : ℝ} (hQ : Quiet Ws Ns grp A E M eps β) {c0 : Fin d} {α gn μ : ℝ} {nf Tmax : ℕ} {w : Fin d → ℝ}
    (hS : KeySpec A E M c0 eps gn μ nf w) {h : Fin H} {δ : ℕ} {slo shi : ℝ} (hR : ReadSpec A c0 α base gn μ nf Tmax h δ slo shi)
    (a : Fin T → Fin d → B16) (ts : Fin T → Fin V) (p js : Fin T) (hδ : 1 ≤ δ) (hjs : js.val + δ = p.val)
    (hlast : ∀ j : Fin T, j ≤ p) (hT : p.val < Tmax) (hTm : Tmax ≤ Pmax) (hTm2 : Tmax ≤ 262144)
    (hord : ∀ j < p, ts j ≠ M ∧ ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * d ∧
      |(a j c).val - (E (ts j) c).val / rho eps (E (ts j))| ≤ |(E (ts j) c).val / rho eps (E (ts j))| / 125 + (2:ℝ) ^ (-110:ℤ))
    (hα : 1 ≤ α) (hα2 : α ≤ d) (hMf : ∀ c, (a p c).fin) (hM0 : (a p c0).val = α) (hMz : ∀ c, c ≠ c0 → (a p c).val = 0) (f : HD m)
    (hnr : Nrm (K.vRows grp A a h js f)) :
    (K.heads grp A a h p f).fin ∧ (K.heads grp A a h p f).val = (K.vRows grp A a h js f).val := by
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have mszN := hQ.msz
  have mszN1 := hQ.msz.1
  have mR : ((2 * m : ℕ) : ℝ) ≤ 1024 := by exact_mod_cast mszN.1
  have msz12 : ((2 * m : ℕ) : ℝ) ≤ 2 ^ 12 := by linarith
  have hjp : js < p := by rw [Fin.lt_def]; omega
  -- every row up to `p` is finite and at most `2*d`
  have hrow : ∀ j ≤ p, ∀ c, (a j c).fin ∧ |(a j c).val| ≤ 2 * d := by
    intro j hj c
    rcases lt_or_eq_of_le hj with h1 | h1
    · exact ⟨((hord j h1).2 c).1, ((hord j h1).2 c).2.1⟩
    · rw [h1]; refine ⟨hMf c, ?_⟩
      by_cases hc : c = c0
      · rw [hc, hM0, abs_of_nonneg (by linarith)]; linarith
      · rw [hMz c hc, abs_zero]; positivity
  have hin := fun j (hj : j ≤ p) => inner_bd hK heps A hQ.dsz hQ.msz hQ.sq hQ.sk (W := 2 ^ 20) (by norm_num) le_rfl hQ.q hQ.k hQ.qn hQ.kn
    a j (fun c => ⟨(hrow j hj c).1, (hrow j hj c).2.trans (by norm_num; linarith)⟩)
  have hTT : T ≤ 262144 := by
    have h1 := p.isLt
    have h2 := Fin.le_def.mp (hlast ⟨T - 1, by omega⟩)
    simp only at h2; omega
  have hvf : ∀ h j f, (K.vRows grp A a h j f).fin ∧ |(K.vRows grp A a h j f).val| ≤ (2:ℝ) ^ (100:ℤ) := by
    intro h j f
    have hj := hlast j
    have h1 : ∑ c, |(A.v (grp h, f) c).val * (a j c).val| ≤ β :=
      (sum_abs_mul_le (fun c => (A.v (grp h, f) c).val) (fun c => (a j c).val) (fun c => (hrow j hj c).2)).trans (hQ.vb _)
    have h2 := lin_bd hK A.v a j (grp h, f) (fun c => hQ.v _ c) (fun c => (hrow j hj c).1) h1
      (by have := hQ.βhi; linarith [show (2:ℝ) ^ 30 ≤ 2 ^ 100 by norm_num]) hQ.sk (s := 34) (by norm_num)
      (by norm_num) (hQ.vsize (grp h, f) (a j) (fun c => (hrow j hj c).2))
    refine ⟨h2.1, h2.2.trans ?_⟩
    have h3 : ∀ q : ℝ, q ≤ 1 / 2 → 2 * β + q ≤ (2:ℝ) ^ 100 := by
      intro q hq; have := hQ.βhi; norm_num at this ⊢; linarith
    rw [show (2:ℝ) ^ (100:ℤ) = 2 ^ 100 by norm_num]; exact h3 _ (two_zpow_small (by norm_num))
  -- the query
  set Q : HD m → B16 := fun f => A.q (h, f) c0 with hQd
  obtain ⟨lam, hl0, hl1, hl2, hl3, hu⟩ := query_row hK heps heps2 A a p h c0 (fun f c => (hQ.q (h, f) c).1) (fun f c => (hQ.q (h, f) c).2)
    (hT.trans_le hTm) hS.qn hMf hα (by linarith) hM0 hMz hQ.dsz hQ.mpos hQ.msz hQ.sq hS.gn1 hS.gn2 hR.X
  have hg : 0 < gn * μ := mul_pos (by linarith [hS.gn1]) hS.μ0
  have hg2 : gn * μ ≤ 2 ^ 13 := by
    calc gn * μ ≤ 2 ^ 10 * 8 := mul_le_mul hS.gn2 hS.μ8 hS.μ0.le (by norm_num)
      _ = 2 ^ 13 := by norm_num
  have hQb : ∀ i, lam * ‖pr Q i‖ ≤ 2 ^ 45 := by
    intro i
    have h1 : ‖pr Q i‖ ≤ 2 * 2 ^ 20 := by
      have h2 := Complex.norm_le_abs_re_add_abs_im (pr Q i)
      have h3 := (hQ.q (h, (0, i)) c0).2; have h4 := (hQ.q (h, (1, i)) c0).2
      have e1 : (pr Q i).re = (A.q (h, (0, i)) c0).val := rfl
      have e2 : (pr Q i).im = (A.q (h, (1, i)) c0).val := rfl
      rw [e1, e2] at h2; linarith
    calc lam * ‖pr Q i‖ ≤ 2 ^ 23 * (2 * 2 ^ 20) := mul_le_mul hl1 h1 (norm_nonneg _) (by positivity)
      _ ≤ 2 ^ 45 := by norm_num
  have hm11 : (m:ℝ) ≤ 2 ^ 11 := by
    have : (m:ℝ) ≤ 1024 := by exact_mod_cast (by omega : m ≤ 1024)
    linarith
  have hsq1 : 1 ≤ Real.sqrt ((2 * m : ℕ) : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by have := hQ.mpos; omega : 1 ≤ 2 * m)
  set sq := Real.sqrt ((2 * m : ℕ) : ℝ) with hsq
  have hsq0 : 0 < sq := by linarith
  have hsqsq : sq ^ 2 = ((2 * m : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  set s0 := lam * (gn * μ) / sq with hs0
  have hs00 : 0 < s0 := by positivity
  set B := Bsum Q nf with hB
  have hB0 : 0 ≤ B := Bsum_nonneg Q nf
  have h175 : (2:ℝ) ^ (-100:ℤ) ≤ (2:ℝ) ^ (-75:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  -- scores against ordinary tokens
  have hnear2 : ∀ j < p, |score (K.qRows A a h p) (K.kRows A a (grp h) j) - s0 * Cfun base Q nf ((p.val:ℝ) - j.val)| ≤ s0 * (B / 12) + 1 / 1000 ∧
      ∑ f, |(K.qRows A a h p f).val * (K.kRows A a (grp h) j f).val| ≤ s0 * (B * (13 / 12)) * sq + 1 / 1000 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hord j hj
    obtain ⟨k1, k2, k3, k4⟩ := key_sum heps hS (fun t ht c => (hQ.emb t ht c).2.2) hQ.dsz.1 (a j) (ts j) h1 (fun c => (h2 c).2.2)
    have hkey := fun i => key_row hK heps heps2 A a j (grp h) nf w (hS.k (grp h)) hS.kn (fun c => (h2 c).1)
      (by have := Fin.lt_def.mp hj; omega) hS.wsum (fun c => (h2 c).2.1.trans (by norm_num; linarith)) rfl k1 k2 k3 k4 hQ.dsz hQ.msz hQ.sk
      hS.nf0 hS.nfm hS.μ0 hS.μ2 hS.μ8 hS.gn1 hS.gn2 i
    have h3 := score_near (base := base) (fun i => pr (K.qRows A a h p) i) (fun i => pr (K.kRows A a (grp h) j) i) Q nf (p := p.val) (j := j.val)
      hl0 hg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-75:ℤ)) le_rfl hm11 hg2 hQb hu (fun i hi => ((hkey i).1 hi).trans (add_le_add le_rfl h175)) (fun i hi => ((hkey i).2 hi).trans h175)
    have h4 := score_abs (base := base) (fun i => pr (K.qRows A a h p) i) (fun i => pr (K.kRows A a (grp h) j) i) Q nf (p := p.val) (j := j.val)
      hl0 hg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-75:ℤ)) le_rfl hm11 hg2 hQb hu (fun i hi => ((hkey i).1 hi).trans (add_le_add le_rfl h175)) (fun i hi => ((hkey i).2 hi).trans h175)
    refine ⟨?_, (abs_sum_pairs _ _).trans (h4.trans (le_of_eq (by rw [hs0, hB]; field_simp)))⟩
    rw [score_eq, ← hsq]
    have e : (∑ f, (pr (K.qRows A a h p) f * conj (pr (K.kRows A a (grp h) j) f)).re) / sq - s0 * Cfun base Q nf ((p.val:ℝ) - j.val) =
        (∑ f, (pr (K.qRows A a h p) f * conj (pr (K.kRows A a (grp h) j) f)).re - lam * (gn * μ) * Cfun base Q nf ((p.val:ℝ) - j.val)) / sq := by
      rw [hs0]; ring
    rw [e, abs_div, abs_of_pos hsq0, div_le_iff₀ hsq0]
    refine h3.trans ?_
    have e2 : (s0 * (B / 12) + 1 / 1000) * sq = lam * (gn * μ) * (B / 12) + 1 / 1000 * sq := by rw [hs0]; field_simp
    rw [e2]; linarith
  have hnear := fun j hj => (hnear2 j hj).1
  -- score against the marker itself
  have hself2 : |score (K.qRows A a h p) (K.kRows A a (grp h) p)| ≤ 1 / 1000 ∧
      ∑ f, |(K.qRows A a h p f).val * (K.kRows A a (grp h) p f).val| ≤ 1 / 1000 := by
    have hkz := key_row_zero hK heps A a p (grp h) (fun f c => (hS.k (grp h) f c).1) hS.kn hMf (fun f c => by
      by_cases hc : c = c0
      · rw [(hS.k (grp h) f c).2, hc, hS.w0]; simp
      · rw [hMz c hc, mul_zero]) hQ.dsz hQ.msz hQ.sk (by omega) hS.gn1 hS.gn2
    have h3 := score_near (base := base) (fun i => pr (K.qRows A a h p) i) (fun i => pr (K.kRows A a (grp h) p) i) Q 0 (p := p.val) (j := p.val)
      hl0 hg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-75:ℤ)) le_rfl hm11 hg2 hQb hu (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i _ => (hkz i).trans h175)
    have z1 : Cfun base Q 0 ((p.val:ℝ) - p.val) = 0 := by simp [Cfun]
    have z2 : Bsum Q 0 = 0 := by simp [Bsum]
    have h4 := score_abs (base := base) (fun i => pr (K.qRows A a h p) i) (fun i => pr (K.kRows A a (grp h) p) i) Q 0 (p := p.val) (j := p.val)
      hl0 hg (by positivity : (0:ℝ) ≤ (2:ℝ) ^ (-75:ℤ)) le_rfl hm11 hg2 hQb hu (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i _ => (hkz i).trans h175)
    rw [z2, zero_mul, mul_zero, zero_add] at h4
    refine ⟨?_, (abs_sum_pairs _ _).trans h4⟩
    rw [z1, z2, mul_zero, sub_zero, zero_div, mul_zero, zero_add] at h3
    rw [score_eq, ← hsq, abs_div, abs_of_pos hsq0, div_le_iff₀ hsq0]
    nlinarith
  have hself := hself2.1
  -- the scale `s0` lies between the certified bounds
  set Qsq := ∑ f, (A.q (h, f) c0).val ^ 2 with hQsq
  have h2m0 : (0:ℝ) < ((2 * m : ℕ) : ℝ) := by rw [← hsqsq]; positivity
  have hQsq0 : 0 < Qsq := by
    have h1 := hR.X
    have : 0 < α ^ 2 * Qsq := lt_of_lt_of_le h2m0 h1
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  have hs0sq : s0 ^ 2 * ((2 * m : ℕ) : ℝ) = lam ^ 2 * (gn ^ 2 * μ ^ 2) := by
    rw [hs0, div_pow, hsqsq]; field_simp
  have hslo : slo ≤ s0 := by
    have h1 : slo ^ 2 * (101 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) ≤ s0 ^ 2 * (101 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) := by
      calc slo ^ 2 * (101 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) ≤ gn ^ 4 * μ ^ 2 * ((2 * m : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hR.lo h2m0.le
        _ = gn ^ 2 * μ ^ 2 * (gn ^ 2 * ((2 * m : ℕ) : ℝ)) := by ring
        _ ≤ gn ^ 2 * μ ^ 2 * (lam ^ 2 * (101 / 100 * Qsq)) := mul_le_mul_of_nonneg_left hl3 (by positivity)
        _ = s0 ^ 2 * ((2 * m : ℕ) : ℝ) * (101 / 100 * Qsq) := by rw [hs0sq]; ring
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right (le_of_mul_le_mul_right h1 h2m0) (by positivity)
    exact (pow_le_pow_iff_left₀ hR.slo0.le hs00.le (by norm_num)).mp h2
  have hshi : s0 ≤ shi := by
    have h1 : s0 ^ 2 * (99 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) ≤ shi ^ 2 * (99 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) := by
      calc s0 ^ 2 * (99 / 100 * Qsq) * ((2 * m : ℕ) : ℝ) = gn ^ 2 * μ ^ 2 * (lam ^ 2 * (99 / 100 * Qsq)) := by
            rw [mul_right_comm, hs0sq]; ring
        _ ≤ gn ^ 2 * μ ^ 2 * (gn ^ 2 * ((2 * m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = gn ^ 4 * μ ^ 2 * ((2 * m : ℕ) : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hR.hi h2m0.le
    have h2 := le_of_mul_le_mul_right (le_of_mul_le_mul_right h1 h2m0) (by positivity)
    exact (pow_le_pow_iff_left₀ hs00.le hR.shi0.le (by norm_num)).mp h2
  -- the target
  have htar := abs_le.mp (hnear js hjp)
  have ejs : ((p.val:ℝ) - js.val) = (δ:ℝ) := by rw [← hjs]; push_cast; ring
  rw [ejs] at htar
  have scale : ∀ y : ℝ, 201 ≤ slo * y → 201 ≤ s0 * y := by
    intro y hy
    have hy0 : 0 ≤ y := by
      by_contra hneg; rw [not_le] at hneg
      have := mul_neg_of_pos_of_neg hR.slo0 hneg; linarith
    exact hy.trans (mul_le_mul_of_nonneg_right hslo hy0)
  refine hK.attn_pick (K.qRows A a) (fun h => K.kRows A a (grp h)) (K.vRows grp A a) (cardHD m) (by rw [cardHD]; exact mszN1) hTT
    (fun a' j f => ⟨((hin j (hlast j)).1 a' f).1, ((hin j (hlast j)).1 a' f).2.trans (by rw [h40]; norm_num)⟩)
    (fun a' j f => ⟨((hin j (hlast j)).2 (grp a') f).1, ((hin j (hlast j)).2 (grp a') f).2.trans (by rw [h40]; norm_num)⟩) hvf h p js hjp.le ?_ ?_ f hnr
  · intro j hj
    rw [cardHD, ← hsq]
    show ∑ f, |(K.qRows A a h p f).val * (K.kRows A a (grp h) j f).val| ≤ 4096 * sq
    rcases lt_or_eq_of_le hj with h1 | h1
    · have h5 : s0 * (B * (13 / 12)) ≤ 4000 := (mul_le_mul_of_nonneg_right hshi (by positivity)).trans hR.cap
      have h6 := mul_le_mul_of_nonneg_right h5 hsq0.le
      have h7 := (hnear2 j h1).2
      linarith
    · rw [h1]; exact hself2.2.trans (by linarith)
  · intro j hj hne
    show score (K.qRows A a h p) (K.kRows A a (grp h) j) + 200 ≤ score (K.qRows A a h p) (K.kRows A a (grp h) js)
    rcases lt_or_eq_of_le hj with h1 | h1
    · have h2 := abs_le.mp (hnear j h1)
      have hn1 : 1 ≤ p.val - j.val := by have := Fin.lt_def.mp h1; omega
      have hn2 : p.val - j.val < Tmax := by omega
      have hn3 : p.val - j.val ≠ δ := by
        intro hh; apply hne; apply Fin.ext; have := Fin.lt_def.mp h1; omega
      have h3 := scale _ (hR.gap _ hn1 hn2 hn3)
      have e : (((p.val - j.val : ℕ)) : ℝ) = (p.val:ℝ) - j.val := by
        rw [Nat.cast_sub (by have := Fin.lt_def.mp h1; omega)]
      rw [e] at h3
      have e2 : s0 * (Cfun base Q nf δ - Cfun base Q nf ((p.val:ℝ) - j.val) - B / 6) =
          s0 * Cfun base Q nf δ - s0 * Cfun base Q nf ((p.val:ℝ) - j.val) - 2 * (s0 * (B / 12)) := by ring
      rw [e2] at h3
      linarith [htar.1, h2.2]
    · rw [h1]
      have h2 := abs_le.mp hself
      have h3 := scale _ hR.self
      have e2 : s0 * (Cfun base Q nf δ - B / 12) = s0 * Cfun base Q nf δ - s0 * (B / 12) := by ring
      rw [e2] at h3
      linarith [htar.1, h2.2]

end NetSem
