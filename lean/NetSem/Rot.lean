/-
NetSem.Rot: certified numerical values of cos and sin.  A unit complex number is stored as two whole numbers over 2^60; its powers are
computed with whole numbers only, and the error of every power is bounded once and for all.
-/
import NetSem.Answer

open scoped BigOperators
open B16

namespace NetSem

/-- a pair of whole numbers read as a complex number with unit 2^-60 -/
noncomputable def toC (z : ℤ × ℤ) : ℂ := ⟨(z.1 : ℝ) / 2 ^ 60, (z.2 : ℝ) / 2 ^ 60⟩

/-- product, rounded down to whole numbers -/
def zmul (a b : ℤ × ℤ) : ℤ × ℤ := ((a.1 * b.1 - a.2 * b.2) / 2 ^ 60, (a.1 * b.2 + a.2 * b.1) / 2 ^ 60)

/-- `n`-th power -/
def zpw (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (2 ^ 60, 0)
  | n + 1 => zmul (zpw z n) z

/-- repeated squaring -/
def zsq (z : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => z
  | n + 1 => zmul (zsq z n) (zsq z n)

theorem cnorm_le_two {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (h1 : |z.re| ≤ t) (h2 : |z.im| ≤ t) : ‖z‖ ≤ 2 * t := by
  have := cnorm_le (z := z) (w := 0) (ε := 0) (t := t) le_rfl ht (by simpa using h1) (by simpa using h2)
  simpa using this

theorem floor_err (x : ℤ) : |((x / 2 ^ 60 : ℤ) : ℝ) / 2 ^ 60 - (x : ℝ) / 2 ^ 120| ≤ 1 / 2 ^ 60 := by
  have h1 := Int.emod_add_mul_ediv x (2 ^ 60)
  have h2 := Int.emod_nonneg x (show (2 ^ 60 : ℤ) ≠ 0 by norm_num)
  have h3 := Int.emod_lt_of_pos x (show (0:ℤ) < 2 ^ 60 by norm_num)
  have e : (x : ℝ) = ((x % 2 ^ 60 : ℤ) : ℝ) + 2 ^ 60 * ((x / 2 ^ 60 : ℤ) : ℝ) := by exact_mod_cast h1.symm
  have h2' : (0:ℝ) ≤ ((x % 2 ^ 60 : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % 2 ^ 60 : ℤ) : ℝ) < 2 ^ 60 := by exact_mod_cast h3
  have e2 : ((x / 2 ^ 60 : ℤ) : ℝ) / 2 ^ 60 - (x : ℝ) / 2 ^ 120 = -(((x % 2 ^ 60 : ℤ) : ℝ) / 2 ^ 120) := by
    rw [e]; field_simp; ring
  rw [e2, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem zmul_err (a b : ℤ × ℤ) : ‖toC (zmul a b) - toC a * toC b‖ ≤ 2 / 2 ^ 60 := by
  have := cnorm_le_two (z := toC (zmul a b) - toC a * toC b) (t := 1 / 2 ^ 60) (by positivity) (by
    have h := floor_err (a.1 * b.1 - a.2 * b.2)
    have e : (toC (zmul a b) - toC a * toC b).re = (((a.1 * b.1 - a.2 * b.2) / 2 ^ 60 : ℤ) : ℝ) / 2 ^ 60 - ((a.1 * b.1 - a.2 * b.2 : ℤ) : ℝ) / 2 ^ 120 := by
      simp only [toC, zmul, Complex.sub_re, Complex.mul_re]; push_cast; ring
    rw [e]; exact h) (by
    have h := floor_err (a.1 * b.2 + a.2 * b.1)
    have e : (toC (zmul a b) - toC a * toC b).im = (((a.1 * b.2 + a.2 * b.1) / 2 ^ 60 : ℤ) : ℝ) / 2 ^ 60 - ((a.1 * b.2 + a.2 * b.1 : ℤ) : ℝ) / 2 ^ 120 := by
      simp only [toC, zmul, Complex.sub_im, Complex.mul_im]; push_cast; ring
    rw [e]; exact h)
  linarith

theorem rot_add (a b : ℝ) : rot a * rot b = rot (a + b) := by
  apply Complex.ext
  · simp [rot, Real.cos_add]
  · simp [rot, Real.sin_add]; ring

theorem prod_err {a b : ℤ × ℤ} {x y ε ε' : ℝ} (h1 : ‖toC a - rot x‖ ≤ ε) (h2 : ‖toC b - rot y‖ ≤ ε') :
    ‖toC (zmul a b) - rot (x + y)‖ ≤ 2 / 2 ^ 60 + ε * (1 + ε') + ε' := by
  have h3 := zmul_err a b
  have h4 : ‖toC b‖ ≤ 1 + ε' := by have := norm_sub_norm_le (toC b) (rot y); rw [norm_rot] at this; linarith
  have h0 : 0 ≤ ε := (norm_nonneg _).trans h1
  have e : toC (zmul a b) - rot (x + y) = (toC (zmul a b) - toC a * toC b) + ((toC a - rot x) * toC b + rot x * (toC b - rot y)) := by
    rw [← rot_add]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h5 : ‖(toC a - rot x) * toC b + rot x * (toC b - rot y)‖ ≤ ε * (1 + ε') + ε' := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_rot, one_mul]
    exact add_le_add (mul_le_mul h1 h4 (norm_nonneg _) h0) h2
  linarith

/-- powers: the error grows only linearly -/
theorem zpw_err {z : ℤ × ℤ} {x ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 1000) (h : ‖toC z - rot x‖ ≤ ε) (n : ℕ) (hn : n ≤ 100) :
    ‖toC (zpw z n) - rot (n * x)‖ ≤ n * (2 * (ε + 2 / 2 ^ 60)) := by
  induction n with
  | zero =>
    have : toC (zpw z 0) = rot ((0:ℕ) * x) := by
      apply Complex.ext
      · simp [zpw, toC, rot]; norm_num
      · simp [zpw, toC, rot]
    rw [this]; simp
  | succ n ih =>
    have h1 := prod_err (ih (by omega)) h
    have e : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    rw [e]
    refine h1.trans ?_
    have hn' : (n:ℝ) ≤ 100 := by exact_mod_cast (by omega : n ≤ 100)
    have hn0 : (0:ℝ) ≤ n := by positivity
    push_cast
    set δ := (2:ℝ) / 2 ^ 60 with hδ
    have hδ0 : 0 < δ := by positivity
    have h3 : (n:ℝ) * (2 * (ε + δ)) * ε ≤ 100 * (2 * (ε + δ)) * (1 / 1000) := by
      apply mul_le_mul _ hε2 hε (by positivity)
      exact mul_le_mul_of_nonneg_right hn' (by positivity)
    nlinarith

theorem zsq_err {z : ℤ × ℤ} {x ε : ℝ} (hε : 0 ≤ ε) (h : ‖toC z - rot x‖ ≤ ε) (n : ℕ) (hs : 4 ^ n * (ε + 2 / 2 ^ 60) ≤ 1) :
    ‖toC (zsq z n) - rot (2 ^ n * x)‖ ≤ 3 ^ n * (ε + 2 / 2 ^ 60) := by
  have main : ‖toC (zsq z n) - rot (2 ^ n * x)‖ ≤ 3 ^ n * (ε + 2 / 2 ^ 60) - 2 / 2 ^ 60 := by
    induction n with
    | zero => simp only [zsq, pow_zero, one_mul]; linarith
    | succ n ih =>
      have e4 : (4:ℝ) ^ (n + 1) * (ε + 2 / 2 ^ 60) = 4 * (4 ^ n * (ε + 2 / 2 ^ 60)) := by ring
      rw [e4] at hs
      have h0 := ih (by linarith)
      have h1 := prod_err h0 h0
      have e : (2:ℝ) ^ (n + 1) * x = 2 ^ n * x + 2 ^ n * x := by rw [pow_succ]; ring
      rw [e]
      refine h1.trans ?_
      have hy1 : (3:ℝ) ^ n * (ε + 2 / 2 ^ 60) ≤ 4 ^ n * (ε + 2 / 2 ^ 60) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)
      have hy3 : (2:ℝ) / 2 ^ 60 ≤ 3 ^ n * (ε + 2 / 2 ^ 60) := by
        have h3 : (1:ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
        have h4 : (2:ℝ) / 2 ^ 60 ≤ ε + 2 / 2 ^ 60 := by linarith
        calc (2:ℝ) / 2 ^ 60 ≤ 1 * (ε + 2 / 2 ^ 60) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
      have e2 : (3:ℝ) ^ (n + 1) * (ε + 2 / 2 ^ 60) = 3 * (3 ^ n * (ε + 2 / 2 ^ 60)) := by ring
      rw [e2]
      have hδ0 : (0:ℝ) < 2 / 2 ^ 60 := by positivity
      generalize (3:ℝ) ^ n * (ε + 2 / 2 ^ 60) = y at *
      generalize (2:ℝ) / 2 ^ 60 = δ at *
      nlinarith
  have hδ0 : (0:ℝ) < 2 / 2 ^ 60 := by positivity
  linarith

/-- start value for a small angle: two terms of each series -/
theorem rot_small {x x' : ℝ} (hx0 : 0 ≤ x') (hx1 : x' ≤ 1 / 1024) {η : ℝ} (hη : |x - x'| ≤ η) {z : ℤ × ℤ}
    (h1 : |(z.1:ℝ) / 2 ^ 60 - (1 - x' ^ 2 / 2)| ≤ 1 / 2 ^ 58) (h2 : |(z.2:ℝ) / 2 ^ 60 - (x' - x' ^ 3 / 6)| ≤ 1 / 2 ^ 58) :
    ‖toC z - rot x‖ ≤ 2 * (1 / 2 ^ 58 + 1 / 2 ^ 44 + η) := by
  have habs : |x'| = x' := abs_of_nonneg hx0
  have hc := Real.cos_bound (x := x') (by rw [habs]; linarith)
  have hs := Real.sin_bound (x := x') (by rw [habs]; linarith)
  have h4 : |x'| ^ 4 * (5 / 96) ≤ 1 / 2 ^ 44 := by
    rw [habs]
    calc x' ^ 4 * (5 / 96) ≤ (1 / 1024) ^ 4 * (5 / 96) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 4) (by norm_num)
      _ ≤ 1 / 2 ^ 44 := by norm_num
  have h5 : |x'| ^ 5 / 100 ≤ 1 / 2 ^ 44 := by
    rw [habs]
    calc x' ^ 5 / 100 ≤ (1 / 1024) ^ 5 / 100 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 5) (by norm_num)
      _ ≤ 1 / 2 ^ 44 := by norm_num
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  apply cnorm_le_two (by positivity)
  · have a1 : (toC z - rot x).re = (z.1:ℝ) / 2 ^ 60 - Real.cos x := by simp [toC, rot]
    have a2 : |Real.cos x' - Real.cos x| ≤ η := by
      have := Real.abs_cos_sub_cos_le x' x
      rw [abs_sub_comm x' x] at this; exact this.trans hη
    rw [a1]
    have a3 : (z.1:ℝ) / 2 ^ 60 - Real.cos x = ((z.1:ℝ) / 2 ^ 60 - (1 - x' ^ 2 / 2)) - (Real.cos x' - (1 - x' ^ 2 / 2)) + (Real.cos x' - Real.cos x) := by ring
    rw [a3]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 (hc.trans h4))) a2)
  · have a1 : (toC z - rot x).im = (z.2:ℝ) / 2 ^ 60 - Real.sin x := by simp [toC, rot]
    have a2 : |Real.sin x' - Real.sin x| ≤ η := by
      have := Real.abs_sin_sub_sin_le x' x
      rw [abs_sub_comm x' x] at this; exact this.trans hη
    rw [a1]
    have a3 : (z.2:ℝ) / 2 ^ 60 - Real.sin x = ((z.2:ℝ) / 2 ^ 60 - (x' - x' ^ 3 / 6)) - (Real.sin x' - (x' - x' ^ 3 / 6)) + (Real.sin x' - Real.sin x) := by ring
    rw [a3]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h2 (hs.trans h5))) a2)

/-- a rotary frequency between two rational numbers, from its `m`-th power -/
theorem theta_mem {base : ℝ} (hb : 0 < base) {m : ℕ} (hm : 0 < m) (f : Fin m) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ m * base ^ f.val ≤ 1) (h2 : 1 ≤ hi ^ m * base ^ f.val) : lo ≤ theta base m f ∧ theta base m f ≤ hi := by
  have ht0 : 0 < theta base m f := Real.rpow_pos_of_pos hb _
  have hbf : 0 < base ^ f.val := by positivity
  have hpow : theta base m f ^ m * base ^ f.val = 1 := by
    unfold theta
    rw [← Real.rpow_natCast (base ^ (-((f.val:ℝ) / m))) m, ← Real.rpow_mul hb.le, ← Real.rpow_natCast base f.val, ← Real.rpow_add hb]
    have : -((f.val:ℝ) / m) * m + f.val = 0 := by
      have : (m:ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [this, Real.rpow_zero]
  constructor
  · have : lo ^ m ≤ theta base m f ^ m := by
      apply le_of_mul_le_mul_right _ hbf; rw [hpow]; exact h1
    exact (pow_le_pow_iff_left₀ hlo ht0.le (by omega)).mp this
  · have : theta base m f ^ m ≤ hi ^ m := by
      apply le_of_mul_le_mul_right _ hbf; rw [hpow]; exact h2
    exact (pow_le_pow_iff_left₀ ht0.le hhi (by omega)).mp this

end NetSem
