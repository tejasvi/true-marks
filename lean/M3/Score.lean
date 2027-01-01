/-
M3.Score: the dot product of a rotated query and a rotated key against the exact rotation, under contract v3 (`rope_ok`, 3/256 of
|x0| + |x1| per coordinate).  `exDot` is the exactly rotated dot product of two vectors at distance n; `rot_dot_close` bounds the
difference by sigma * sum_i (|x0|+|x1|)(|y0|+|y1|) plus a negligible term, and `rot_dot_size` bounds the sum of the sizes of the
products (the precondition of the attention clauses).
-/
import NetSem2.Contract3

open scoped BigOperators
open B16 NetSem

namespace NetSem2.M3

variable {K : Kernel} {eps base : ℝ} {m Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the exactly rotated dot product of two vectors at distance n -/
noncomputable def exDot (base : ℝ) {m : ℕ} (x y : HD m → ℝ) (n : ℝ) : ℝ :=
  ∑ i : Fin m, ((x (0, i) * y (0, i) + x (1, i) * y (1, i)) * Real.cos (n * theta base m i) +
    (x (0, i) * y (1, i) - x (1, i) * y (0, i)) * Real.sin (n * theta base m i))

/-- size of a pair: |x0| + |x1| -/
noncomputable def psz {m : ℕ} (x : HD m → ℝ) (i : Fin m) : ℝ := |x (0, i)| + |x (1, i)|

/-- the slope of the rotation error: 3/128 * 99/70 + 2 * (3/256)^2 -/
noncomputable def sig : ℝ := 3 / 128 * (99 / 70) + 9 / 32768

theorem sum_HD {m : ℕ} (F : HD m → ℝ) : ∑ f, F f = ∑ i : Fin m, (F (0, i) + F (1, i)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]

theorem ropeR_fst (base : ℝ) {m : ℕ} (z : HD m → ℝ) (r : ℕ) (i : Fin m) :
    ropeR base z r (0, i) = z (0, i) * Real.cos (r * theta base m i) - z (1, i) * Real.sin (r * theta base m i) := by
  simp [ropeR]

theorem ropeR_snd (base : ℝ) {m : ℕ} (z : HD m → ℝ) (r : ℕ) (i : Fin m) :
    ropeR base z r (1, i) = z (1, i) * Real.cos (r * theta base m i) + z (0, i) * Real.sin (r * theta base m i) := by
  simp [ropeR]

/-- the exact rotations multiply out to the rotation by the distance -/
theorem ropeR_dot (base : ℝ) {m : ℕ} (x y : HD m → ℝ) (p j : ℕ) :
    ∑ f, ropeR base x p f * ropeR base y j f = exDot base x y ((p:ℝ) - j) := by
  rw [sum_HD]
  unfold exDot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_mul, Real.cos_sub, Real.sin_sub, ropeR_fst, ropeR_fst, ropeR_snd, ropeR_snd]
  ring

/-- the exact rotation keeps the squared length of a pair -/
theorem ropeR_len (base : ℝ) {m : ℕ} (z : HD m → ℝ) (r : ℕ) (i : Fin m) :
    ropeR base z r (0, i) ^ 2 + ropeR base z r (1, i) ^ 2 = z (0, i) ^ 2 + z (1, i) ^ 2 := by
  rw [ropeR_fst, ropeR_snd]
  have hc := Real.cos_sq_add_sin_sq ((r:ℝ) * theta base m i)
  have e : (z (0, i) * Real.cos (↑r * theta base m i) - z (1, i) * Real.sin (↑r * theta base m i)) ^ 2 +
      (z (1, i) * Real.cos (↑r * theta base m i) + z (0, i) * Real.sin (↑r * theta base m i)) ^ 2 =
      (z (0, i) ^ 2 + z (1, i) ^ 2) * (Real.cos (↑r * theta base m i) ^ 2 + Real.sin (↑r * theta base m i) ^ 2) := by ring
  rw [e, hc, mul_one]

/-- a rotated pair keeps its size up to sqrt 2 < 99/70 -/
theorem ropeR_pair (base : ℝ) {m : ℕ} (x : HD m → ℝ) (p : ℕ) (i : Fin m) :
    |ropeR base x p (0, i)| + |ropeR base x p (1, i)| ≤ 99 / 70 * psz x i := by
  have hsq := ropeR_len base x p i
  unfold psz
  set u := ropeR base x p (0, i)
  set w := ropeR base x p (1, i)
  set a := x (0, i)
  set b := x (1, i)
  have h1 : (|u| + |w|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    rw [← hsq]
    nlinarith [sq_nonneg (|u| - |w|), sq_abs u, sq_abs w]
  have h2 : 2 * (a ^ 2 + b ^ 2) ≤ (99 / 70 * (|a| + |b|)) ^ 2 := by
    have : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
      nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    nlinarith [sq_nonneg (|a| + |b|)]
  have h3 : 0 ≤ 99 / 70 * (|a| + |b|) := by positivity
  exact (pow_le_pow_iff_left₀ (by positivity) h3 two_ne_zero).mp (h1.trans h2)

/-- one pair of products against the exact ones: errors a, b on the factors, sizes of the exact factors bounded by A, B -/
theorem pair_err {q0 q1 k0 k1 r0 r1 s0 s1 a b A B : ℝ} (hq0 : |q0 - r0| ≤ a) (hq1 : |q1 - r1| ≤ a) (hk0 : |k0 - s0| ≤ b)
    (hk1 : |k1 - s1| ≤ b) (hA : |r0| + |r1| ≤ A) (hB : |s0| + |s1| ≤ B) :
    |(q0 * k0 + q1 * k1) - (r0 * s0 + r1 * s1)| ≤ a * B + b * A + 2 * a * b := by
  have e : (q0 * k0 + q1 * k1) - (r0 * s0 + r1 * s1) =
      ((q0 - r0) * s0 + r0 * (k0 - s0) + (q0 - r0) * (k0 - s0)) + ((q1 - r1) * s1 + r1 * (k1 - s1) + (q1 - r1) * (k1 - s1)) := by ring
  rw [e]
  have ha : 0 ≤ a := (abs_nonneg _).trans hq0
  have hb : 0 ≤ b := (abs_nonneg _).trans hk0
  have t1 : |(q0 - r0) * s0| ≤ a * |s0| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq0 (abs_nonneg _)
  have t2 : |r0 * (k0 - s0)| ≤ |r0| * b := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk0 (abs_nonneg _)
  have t3 : |(q0 - r0) * (k0 - s0)| ≤ a * b := by rw [abs_mul]; exact mul_le_mul hq0 hk0 (abs_nonneg _) ha
  have t4 : |(q1 - r1) * s1| ≤ a * |s1| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
  have t5 : |r1 * (k1 - s1)| ≤ |r1| * b := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hk1 (abs_nonneg _)
  have t6 : |(q1 - r1) * (k1 - s1)| ≤ a * b := by rw [abs_mul]; exact mul_le_mul hq1 hk1 (abs_nonneg _) ha
  have u1 := abs_add_le ((q0 - r0) * s0 + r0 * (k0 - s0)) ((q0 - r0) * (k0 - s0))
  have u2 := abs_add_le ((q0 - r0) * s0) (r0 * (k0 - s0))
  have u3 := abs_add_le ((q1 - r1) * s1 + r1 * (k1 - s1)) ((q1 - r1) * (k1 - s1))
  have u4 := abs_add_le ((q1 - r1) * s1) (r1 * (k1 - s1))
  have u5 := abs_add_le ((q0 - r0) * s0 + r0 * (k0 - s0) + (q0 - r0) * (k0 - s0)) ((q1 - r1) * s1 + r1 * (k1 - s1) + (q1 - r1) * (k1 - s1))
  have v1 : a * |s0| + a * |s1| ≤ a * B := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hB ha
  have v2 : |r0| * b + |r1| * b ≤ b * A := by rw [← add_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hA hb
  linarith

/-- sizes of one pair of products: Cauchy-Schwarz with bounds on the squared lengths -/
theorem pair_size {q0 q1 k0 k1 r0 r1 s0 s1 a b A B NA NB : ℝ} (hq0 : |q0 - r0| ≤ a) (hq1 : |q1 - r1| ≤ a) (hk0 : |k0 - s0| ≤ b)
    (hk1 : |k1 - s1| ≤ b) (hA : |r0| + |r1| ≤ A) (hB : |s0| + |s1| ≤ B) (hNA : 0 ≤ NA) (hNB : 0 ≤ NB)
    (hNA2 : r0 ^ 2 + r1 ^ 2 ≤ NA ^ 2) (hNB2 : s0 ^ 2 + s1 ^ 2 ≤ NB ^ 2) :
    |q0 * k0| + |q1 * k1| ≤ NA * NB + (a * B + b * A + 2 * a * b) := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hq0
  have hb : 0 ≤ b := (abs_nonneg _).trans hk0
  have cs : |r0| * |s0| + |r1| * |s1| ≤ NA * NB := by
    have e1 : (|r0| * |s0| + |r1| * |s1|) ^ 2 + (|r0| * |s1| - |r1| * |s0|) ^ 2 =
        (|r0| ^ 2 + |r1| ^ 2) * (|s0| ^ 2 + |s1| ^ 2) := by ring
    simp only [sq_abs] at e1
    have e2 : (r0 ^ 2 + r1 ^ 2) * (s0 ^ 2 + s1 ^ 2) ≤ NA ^ 2 * NB ^ 2 :=
      mul_le_mul hNA2 hNB2 (by positivity) (by positivity)
    have h1 : (|r0| * |s0| + |r1| * |s1|) ^ 2 ≤ (NA * NB) ^ 2 := by
      nlinarith [sq_nonneg (|r0| * |s1| - |r1| * |s0|)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  have b0 : |q0| ≤ |r0| + a := by have := abs_sub_abs_le_abs_sub q0 r0; linarith
  have b1 : |q1| ≤ |r1| + a := by have := abs_sub_abs_le_abs_sub q1 r1; linarith
  have c0 : |k0| ≤ |s0| + b := by have := abs_sub_abs_le_abs_sub k0 s0; linarith
  have c1 : |k1| ≤ |s1| + b := by have := abs_sub_abs_le_abs_sub k1 s1; linarith
  have d0 : |q0 * k0| ≤ (|r0| + a) * (|s0| + b) := by rw [abs_mul]; exact mul_le_mul b0 c0 (abs_nonneg _) (by positivity)
  have d1 : |q1 * k1| ≤ (|r1| + a) * (|s1| + b) := by rw [abs_mul]; exact mul_le_mul b1 c1 (abs_nonneg _) (by positivity)
  have v1 : a * |s0| + a * |s1| ≤ a * B := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hB ha
  have v2 : |r0| * b + |r1| * b ≤ b * A := by rw [← add_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hA hb
  nlinarith

/-- the negligible part of the rotation error of one pair -/
theorem tiny_part {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ 2 ^ 41) (hy : y ≤ 2 ^ 41) :
    (3 / 256 * x + (2:ℝ) ^ (-130:ℤ)) * (99 / 70 * y) + (3 / 256 * y + (2:ℝ) ^ (-130:ℤ)) * (99 / 70 * x) +
      2 * (3 / 256 * x + (2:ℝ) ^ (-130:ℤ)) * (3 / 256 * y + (2:ℝ) ^ (-130:ℤ)) ≤ sig * (x * y) + (2:ℝ) ^ (-80:ℤ) := by
  have e2 : (3 / 256 * x + (2:ℝ) ^ (-130:ℤ)) * (99 / 70 * y) + (3 / 256 * y + (2:ℝ) ^ (-130:ℤ)) * (99 / 70 * x) +
      2 * (3 / 256 * x + (2:ℝ) ^ (-130:ℤ)) * (3 / 256 * y + (2:ℝ) ^ (-130:ℤ)) =
      sig * (x * y) + ((2:ℝ) ^ (-130:ℤ) * (99 / 70 + 3 / 128) * (x + y) + 2 * (2:ℝ) ^ (-130:ℤ) * (2:ℝ) ^ (-130:ℤ)) := by
    unfold sig; ring
  rw [e2]
  have h1 : (2:ℝ) ^ (-130:ℤ) = 1 / 2 ^ 130 := by norm_num [zpow_neg]
  have h2 : (2:ℝ) ^ (-80:ℤ) = 1 / 2 ^ 80 := by norm_num [zpow_neg]
  rw [h1, h2]
  have : (99 / 70 + 3 / 128 : ℝ) * (x + y) ≤ 2 * 2 ^ 42 := by nlinarith
  have h3 : (1 / 2 ^ 130 : ℝ) * (99 / 70 + 3 / 128) * (x + y) ≤ 1 / 2 ^ 130 * (2 * 2 ^ 42) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have h4 : (1 / 2 ^ 130 : ℝ) * (2 * 2 ^ 42) + 2 * (1 / 2 ^ 130) * (1 / 2 ^ 130) ≤ 1 / 2 ^ 80 := by norm_num
  linarith

theorem psz_le {m : ℕ} (x : HD m → B16) (hb : ∀ f, |(x f).val| ≤ (2:ℝ) ^ (40:ℤ)) (i : Fin m) :
    0 ≤ psz (fun f => (x f).val) i ∧ psz (fun f => (x f).val) i ≤ 2 ^ 41 := by
  have a1 := hb (0, i); have a2 := hb (1, i)
  have : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
  unfold psz
  refine ⟨by positivity, ?_⟩
  simp only
  linarith

/-- **rotated dot product against the exact one** -/
theorem rot_dot_close (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) {T H G : ℕ} (X : Fin H → Fin T → HD m → B16)
    (Y : Fin G → Fin T → HD m → B16) (h : Fin H) (g : Fin G) (p j : Fin T) (hp : p.val < Pmax) (hj : j.val < Pmax)
    (hX : ∀ f, (X h p f).fin) (hXb : ∀ f, |(X h p f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hY : ∀ f, (Y g j f).fin) (hYb : ∀ f, |(Y g j f).val| ≤ (2:ℝ) ^ (40:ℤ)) :
    |∑ f, (K.rope X h p f).val * (K.rope Y g j f).val -
        exDot base (fun f => (X h p f).val) (fun f => (Y g j f).val) ((p.val:ℝ) - j.val)| ≤
      sig * ∑ i, psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i + m * (2:ℝ) ^ (-80:ℤ) := by
  rw [← ropeR_dot base _ _ p.val j.val, ← Finset.sum_sub_distrib, sum_HD]
  have hq := hK.rope_ok X h p hp hX hXb
  have hk := hK.rope_ok Y g j hj hY hYb
  have hpair : ∀ i : Fin m,
      |(K.rope X h p (0, i)).val * (K.rope Y g j (0, i)).val -
          ropeR base (fun f => (X h p f).val) p.val (0, i) * ropeR base (fun f => (Y g j f).val) j.val (0, i) +
        ((K.rope X h p (1, i)).val * (K.rope Y g j (1, i)).val -
          ropeR base (fun f => (X h p f).val) p.val (1, i) * ropeR base (fun f => (Y g j f).val) j.val (1, i))| ≤
      sig * (psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i) + (2:ℝ) ^ (-80:ℤ) := by
    intro i
    obtain ⟨sx0, sx⟩ := psz_le (X h p) hXb i
    obtain ⟨sy0, sy⟩ := psz_le (Y g j) hYb i
    have h1 := pair_err (hq (0, i)) (hq (1, i)) (hk (0, i)) (hk (1, i))
      (ropeR_pair base (fun f => (X h p f).val) p.val i) (ropeR_pair base (fun f => (Y g j f).val) j.val i)
    have e : ∀ a b c d e f g h : ℝ, a * b - c * d + (e * f - g * h) = (a * b + e * f) - (c * d + g * h) := by intros; ring
    rw [e]
    exact h1.trans (tiny_part sx0 sy0 sx sy)
  calc _ ≤ ∑ i : Fin m, (sig * (psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i) + (2:ℝ) ^ (-80:ℤ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hpair i)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **sizes of the products** of a rotated query and a rotated key -/
theorem rot_dot_size (hK : K.Ok3 eps base m Tmax Pmax Ws Ns) {T H G : ℕ} (X : Fin H → Fin T → HD m → B16)
    (Y : Fin G → Fin T → HD m → B16) (h : Fin H) (g : Fin G) (p j : Fin T) (hp : p.val < Pmax) (hj : j.val < Pmax)
    (hX : ∀ f, (X h p f).fin) (hXb : ∀ f, |(X h p f).val| ≤ (2:ℝ) ^ (40:ℤ))
    (hY : ∀ f, (Y g j f).fin) (hYb : ∀ f, |(Y g j f).val| ≤ (2:ℝ) ^ (40:ℤ)) (NX NY : Fin m → ℝ)
    (hNX : ∀ i, 0 ≤ NX i) (hNY : ∀ i, 0 ≤ NY i)
    (hNX2 : ∀ i, (X h p (0, i)).val ^ 2 + (X h p (1, i)).val ^ 2 ≤ NX i ^ 2)
    (hNY2 : ∀ i, (Y g j (0, i)).val ^ 2 + (Y g j (1, i)).val ^ 2 ≤ NY i ^ 2) :
    ∑ f, |(K.rope X h p f).val * (K.rope Y g j f).val| ≤
      ∑ i, NX i * NY i + sig * ∑ i, psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i + m * (2:ℝ) ^ (-80:ℤ) := by
  rw [sum_HD]
  have hq := hK.rope_ok X h p hp hX hXb
  have hk := hK.rope_ok Y g j hj hY hYb
  have hpair : ∀ i : Fin m, |(K.rope X h p (0, i)).val * (K.rope Y g j (0, i)).val| +
      |(K.rope X h p (1, i)).val * (K.rope Y g j (1, i)).val| ≤
      NX i * NY i + (sig * (psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i) + (2:ℝ) ^ (-80:ℤ)) := by
    intro i
    obtain ⟨sx0, sx⟩ := psz_le (X h p) hXb i
    obtain ⟨sy0, sy⟩ := psz_le (Y g j) hYb i
    have h1 := pair_size (hq (0, i)) (hq (1, i)) (hk (0, i)) (hk (1, i))
      (ropeR_pair base (fun f => (X h p f).val) p.val i) (ropeR_pair base (fun f => (Y g j f).val) j.val i) (hNX i) (hNY i)
      (by rw [ropeR_len]; exact hNX2 i) (by rw [ropeR_len]; exact hNY2 i)
    exact h1.trans (add_le_add le_rfl (tiny_part sx0 sy0 sx sy))
  calc _ ≤ ∑ i : Fin m, (NX i * NY i + (sig * (psz (fun f => (X h p f).val) i * psz (fun f => (Y g j f).val) i) + (2:ℝ) ^ (-80:ℤ))) :=
        Finset.sum_le_sum fun i _ => hpair i
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, add_assoc]

end NetSem2.M3
