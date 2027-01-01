/-
TM.Look.L11Score: the scores of layer 11's look-up heads, from the QK-normed queries and keys before the rotation.
Contract v3's rotation clause (3/128 per pair, `rope_pr3`) puts the score of the rotated rows within an error of the exact
profile at the distance p - j (`pairs_near`); a query whose pairs are multiples of (1, 1) has the profile
sum_i q_i ((K_i.re + K_i.im) cos(n theta_i) - (K_i.re - K_i.im) sin(n theta_i)) (`profile_q11`).
-/
import TM.Look.L11KeyVals
import TM.Look.Score

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

variable {K : Kernel}

/-- the profile of a query whose pairs are multiples of (1, 1) -/
theorem profile_q11 (base : ℝ) {m : ℕ} (qv : Fin m → ℝ) (Kk : Fin m → ℂ) (n : ℝ) :
    profile base (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk n =
      ∑ i, (qv i * ((Kk i).re + (Kk i).im) * Real.cos (n * theta base m i) -
        qv i * ((Kk i).re - (Kk i).im) * Real.sin (n * theta base m i)) := by
  unfold profile
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rot, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- the pair of a row whose two halves agree -/
theorem pr_q11 {m : ℕ} (x : HD m → B16) (qv : Fin m → ℝ) (h0 : ∀ i, (x (0, i)).val = qv i) (h1 : ∀ i, (x (1, i)).val = qv i)
    (i : Fin m) : pr x i = (qv i : ℂ) * ⟨1, 1⟩ := by
  apply Complex.ext
  · simp [pr, h0 i]
  · simp [pr, h1 i]

/-- the sizes of the products of two rows are at most the sum of the products of the pair norms -/
theorem sum_abs_le_pairs (q k : HD mq → B16) :
    ∑ f, |(q f).val * (k f).val| ≤ ∑ i, ‖pr q i‖ * ‖pr k i‖ := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq : ‖pr q i‖ = Real.sqrt ((q (0, i)).val ^ 2 + (q (1, i)).val ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [pr]; ring_nf
  have hk : ‖pr k i‖ = Real.sqrt ((k (0, i)).val ^ 2 + (k (1, i)).val ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [pr]; ring_nf
  rw [hq, hk, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [abs_mul, abs_mul]
  nlinarith [sq_nonneg (|(q (0, i)).val| * |(k (1, i)).val| - |(q (1, i)).val| * |(k (0, i)).val|),
    sq_abs (q (0, i)).val, sq_abs (q (1, i)).val, sq_abs (k (0, i)).val, sq_abs (k (1, i)).val,
    abs_nonneg (q (0, i)).val, abs_nonneg (q (1, i)).val, abs_nonneg (k (0, i)).val, abs_nonneg (k (1, i)).val]

/-- the rotation error of the pairs of two rows, as in `pairs_near` with e = 3/128 and t = 2 2^-130 -/
noncomputable def errP (Q Kk : Fin mq → ℂ) : ℝ :=
  ∑ i, ((3 / 128 * ‖Q i‖ + 2 * (2:ℝ) ^ (-130:ℤ)) * ((1 + 3 / 128) * ‖Kk i‖ + 2 * (2:ℝ) ^ (-130:ℤ)) +
    ‖Q i‖ * (3 / 128 * ‖Kk i‖ + 2 * (2:ℝ) ^ (-130:ℤ)))

/-- the sizes of the products of the rotated pairs, as in `pairs_abs` -/
noncomputable def sizeP (Q Kk : Fin mq → ℂ) : ℝ :=
  ∑ i, ((1 + 3 / 128) * ‖Q i‖ + 2 * (2:ℝ) ^ (-130:ℤ)) * ((1 + 3 / 128) * ‖Kk i‖ + 2 * (2:ℝ) ^ (-130:ℤ))

/-- **the score of layer 11's head h at p against group g at j**: within errP / sqrt 128 of the exact profile at the distance
p - j over sqrt 128, and its products at most sizeP in size -/
theorem score_near (hK : KR3 K) {T : ℕ} (hT : T ≤ 4096) (y : Fin T → Fin dq → B16) (h : Fin Hq) (g : Fin Gq) (p j : Fin T)
    (hq : ∀ d, (qryN K y (h, p) d).fin ∧ |(qryN K y (h, p) d).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hk : ∀ d, (keyN K y (g, j) d).fin ∧ |(keyN K y (g, j) d).val| ≤ (2:ℝ) ^ (40:ℤ)) :
    |score (K.qRows A11 (K.norm A11.n1 y) h p) (K.kRows A11 (K.norm A11.n1 y) g j) -
        profile 1000000 (pr (qryN K y (h, p))) (pr (keyN K y (g, j))) ((p.val : ℝ) - j.val) / Real.sqrt 128| ≤
      errP (pr (qryN K y (h, p))) (pr (keyN K y (g, j))) / Real.sqrt 128 ∧
    ∑ f, |(K.qRows A11 (K.norm A11.n1 y) h p f).val * (K.kRows A11 (K.norm A11.n1 y) g j f).val| ≤
      sizeP (pr (qryN K y (h, p))) (pr (keyN K y (g, j))) := by
  set X : Fin Hq → Fin T → HD mq → B16 := fun h p f => qryN K y (h, p) f with hX
  set Y : Fin Gq → Fin T → HD mq → B16 := fun g j f => keyN K y (g, j) f with hY
  have eq1 : K.qRows A11 (K.norm A11.n1 y) h p = K.rope X h p := rfl
  have eq2 : K.kRows A11 (K.norm A11.n1 y) g j = K.rope Y g j := rfl
  have hp : p.val < 4096 := lt_of_lt_of_le p.isLt hT
  have hj : j.val < 4096 := lt_of_lt_of_le j.isLt hT
  have hu := fun i => rope_pr3 hK X h p hp (fun f => (hq f).1) (fun f => (hq f).2) i
  have hw := fun i => rope_pr3 hK Y g j hj (fun f => (hk f).1) (fun f => (hk f).2) i
  have hnear := pairs_near 1000000 (pr (K.rope X h p)) (pr (K.rope Y g j)) (pr (X h p)) (pr (Y g j)) p.val j.val
    (3 / 128) (2 * (2:ℝ) ^ (-130:ℤ)) (by norm_num) (by positivity) hu hw
  have habs := pairs_abs 1000000 (pr (K.rope X h p)) (pr (K.rope Y g j)) (pr (X h p)) (pr (Y g j)) p.val j.val
    (3 / 128) (2 * (2:ℝ) ^ (-130:ℤ)) (by norm_num) (by positivity) hu hw
  have hs128 : Real.sqrt ((2 * mq : ℕ) : ℝ) = Real.sqrt 128 := by norm_num [mq]
  have hsq : 0 < Real.sqrt 128 := by positivity
  rw [eq1, eq2, score_eq, hs128]
  constructor
  · rw [← sub_div, abs_div, abs_of_pos hsq]
    exact div_le_div_of_nonneg_right hnear hsq.le
  · exact (sum_abs_le_pairs _ _).trans habs

/-! ## Profiles from bounds on the key pairs -/

/-- **the profile from the key pairs**: if every key pair's sum of halves is within r_i of m_i and its difference at most w_i,
the profile of a (1, 1)-query is within sum |q_i| (r_i + w_i) of sum q_i m_i cos(n theta_i) -/
theorem profile_bound (base : ℝ) (qv : Fin mq → ℝ) (Kk : Fin mq → ℂ) (m r w : Fin mq → ℝ) (n : ℝ)
    (hs : ∀ i, |(Kk i).re + (Kk i).im - m i| ≤ r i) (hd : ∀ i, |(Kk i).re - (Kk i).im| ≤ w i) :
    |profile base (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk n - ∑ i, qv i * m i * Real.cos (n * theta base mq i)| ≤
      ∑ i, |qv i| * (r i + w i) := by
  rw [profile_q11, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  set c := Real.cos (n * theta base mq i)
  set s := Real.sin (n * theta base mq i)
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
  have e : qv i * ((Kk i).re + (Kk i).im) * c - qv i * ((Kk i).re - (Kk i).im) * s - qv i * m i * c =
      qv i * (((Kk i).re + (Kk i).im - m i) * c - ((Kk i).re - (Kk i).im) * s) := by ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |((Kk i).re + (Kk i).im - m i) * c - ((Kk i).re - (Kk i).im) * s|
      ≤ |((Kk i).re + (Kk i).im - m i) * c| + |((Kk i).re - (Kk i).im) * s| := abs_sub _ _
    _ = |(Kk i).re + (Kk i).im - m i| * |c| + |(Kk i).re - (Kk i).im| * |s| := by rw [abs_mul, abs_mul]
    _ ≤ r i * 1 + w i * 1 := add_le_add (mul_le_mul (hs i) hc (abs_nonneg _) ((abs_nonneg _).trans (hs i)))
          (mul_le_mul (hd i) hs1 (abs_nonneg _) ((abs_nonneg _).trans (hd i)))
    _ = r i + w i := by ring

/-- the norm of a pair from its sum and difference -/
theorem norm_pair_le (z : ℂ) {m r w : ℝ} (hs : |z.re + z.im - m| ≤ r) (hd : |z.re - z.im| ≤ w) :
    ‖z‖ ≤ 3 / 4 * (|m| + r + w) := by
  have h1 : |z.re + z.im| ≤ |m| + r := by
    have := abs_sub_abs_le_abs_sub (z.re + z.im) m; linarith [abs_nonneg m]
  have hsq : ‖z‖ ^ 2 = ((z.re + z.im) ^ 2 + (z.re - z.im) ^ 2) / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hA : 0 ≤ |m| + r + w := by linarith [abs_nonneg (z.re - z.im), abs_nonneg m, abs_nonneg (z.re + z.im - m)]
  have h2 : ‖z‖ ^ 2 ≤ (3 / 4 * (|m| + r + w)) ^ 2 := by
    rw [hsq]
    have a1 : (z.re + z.im) ^ 2 ≤ (|m| + r) ^ 2 := by
      rw [← sq_abs (z.re + z.im)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have a2 : (z.re - z.im) ^ 2 ≤ w ^ 2 := by
      rw [← sq_abs (z.re - z.im)]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hr0 : 0 ≤ |m| + r := by linarith [abs_nonneg (z.re + z.im)]
    have hw0 : 0 ≤ w := (abs_nonneg _).trans hd
    nlinarith [sq_nonneg (|m| + r - w)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- the norm of a (1, 1)-query pair -/
theorem norm_q11 (q : ℝ) : ‖(q : ℂ) * ⟨1, 1⟩‖ ≤ 3 / 2 * |q| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have : ‖(⟨1, 1⟩ : ℂ)‖ ≤ 3 / 2 := by
    have h : ‖(⟨1, 1⟩ : ℂ)‖ ^ 2 = 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have h2 : ‖(⟨1, 1⟩ : ℂ)‖ ^ 2 ≤ (3 / 2) ^ 2 := by rw [h]; norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
  calc |q| * ‖(⟨1, 1⟩ : ℂ)‖ ≤ |q| * (3 / 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = 3 / 2 * |q| := by ring

/-- **the rotation error from the key pairs** -/
theorem errP_bound (qv : Fin mq → ℝ) (Kk : Fin mq → ℂ) (m r w : Fin mq → ℝ)
    (hs : ∀ i, |(Kk i).re + (Kk i).im - m i| ≤ r i) (hd : ∀ i, |(Kk i).re - (Kk i).im| ≤ w i) :
    errP (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk ≤
      ∑ i, ((3 / 128 * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ)) *
          ((1 + 3 / 128) * (3 / 4 * (|m i| + r i + w i)) + 2 * (2:ℝ) ^ (-130:ℤ)) +
        3 / 2 * |qv i| * (3 / 128 * (3 / 4 * (|m i| + r i + w i)) + 2 * (2:ℝ) ^ (-130:ℤ))) := by
  unfold errP
  refine Finset.sum_le_sum fun i _ => ?_
  have hQ := norm_q11 (qv i)
  have hK := norm_pair_le (Kk i) (hs i) (hd i)
  have ht : (0:ℝ) ≤ 2 * (2:ℝ) ^ (-130:ℤ) := by positivity
  have hQ0 := norm_nonneg ((qv i : ℂ) * ⟨1, 1⟩)
  have hK0 := norm_nonneg (Kk i)
  have a1 : 3 / 128 * ‖(qv i : ℂ) * ⟨1, 1⟩‖ + 2 * (2:ℝ) ^ (-130:ℤ) ≤ 3 / 128 * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ) := by
    linarith
  have a2 : (1 + 3 / 128) * ‖Kk i‖ + 2 * (2:ℝ) ^ (-130:ℤ) ≤
      (1 + 3 / 128) * (3 / 4 * (|m i| + r i + w i)) + 2 * (2:ℝ) ^ (-130:ℤ) := by linarith
  have a3 : 3 / 128 * ‖Kk i‖ + 2 * (2:ℝ) ^ (-130:ℤ) ≤ 3 / 128 * (3 / 4 * (|m i| + r i + w i)) + 2 * (2:ℝ) ^ (-130:ℤ) := by
    linarith
  exact add_le_add (mul_le_mul a1 a2 (by positivity) (by positivity))
    (mul_le_mul hQ a3 (by positivity) (by positivity))

/-- **the size of the products from the key pairs** -/
theorem sizeP_bound (qv : Fin mq → ℝ) (Kk : Fin mq → ℂ) (m r w : Fin mq → ℝ)
    (hs : ∀ i, |(Kk i).re + (Kk i).im - m i| ≤ r i) (hd : ∀ i, |(Kk i).re - (Kk i).im| ≤ w i) :
    sizeP (fun i => (qv i : ℂ) * ⟨1, 1⟩) Kk ≤
      ∑ i, ((1 + 3 / 128) * (3 / 2 * |qv i|) + 2 * (2:ℝ) ^ (-130:ℤ)) *
        ((1 + 3 / 128) * (3 / 4 * (|m i| + r i + w i)) + 2 * (2:ℝ) ^ (-130:ℤ)) := by
  unfold sizeP
  refine Finset.sum_le_sum fun i _ => ?_
  have hQ := norm_q11 (qv i)
  have hK := norm_pair_le (Kk i) (hs i) (hd i)
  have ht : (0:ℝ) ≤ 2 * (2:ℝ) ^ (-130:ℤ) := by positivity
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

end TM.Look.L11
