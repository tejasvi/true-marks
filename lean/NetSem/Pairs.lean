/-
NetSem.Pairs: one rotary pair of a head as a complex number.  The rotation is a multiplication by a unit, so error bounds do not grow.
-/
import NetSem.Blank

open scoped BigOperators ComplexConjugate
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {m0 Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- rotary pair `f` of a stored vector, as a complex number -/
noncomputable def pr {m : ℕ} (x : HD m → B16) (f : Fin m) : ℂ := ⟨(x (0, f)).val, (x (1, f)).val⟩

/-- the unit complex number with angle `φ` -/
noncomputable def rot (φ : ℝ) : ℂ := ⟨Real.cos φ, Real.sin φ⟩

theorem norm_rot (φ : ℝ) : ‖rot φ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk]
  rw [show rot φ = ⟨Real.cos φ, Real.sin φ⟩ from rfl] at *
  have := Real.cos_sq_add_sin_sq φ
  rw [← sq, ← sq, this, Real.sqrt_one]

theorem rot_mul_conj (a b : ℝ) : rot a * conj (rot b) = rot (a - b) := by
  apply Complex.ext
  · simp [rot, Real.cos_sub]
  · simp [rot, Real.sin_sub]; ring

theorem cnorm_le {z w : ℂ} {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (h1 : |z.re| ≤ ε * |w.re| + t) (h2 : |z.im| ≤ ε * |w.im| + t) :
    ‖z‖ ≤ ε * ‖w‖ + 2 * t := by
  have hr := Complex.abs_re_le_norm w
  have hi := Complex.abs_im_le_norm w
  have hn := norm_nonneg w
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  have e1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have e2 : ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have a1 : |z.re| ^ 2 ≤ (ε * |w.re| + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : |z.im| ^ 2 ≤ (ε * |w.im| + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have a3 : ε * t * |w.re| ≤ ε * t * ‖w‖ := mul_le_mul_of_nonneg_left hr (by positivity)
  have a4 : ε * t * |w.im| ≤ ε * t * ‖w‖ := mul_le_mul_of_nonneg_left hi (by positivity)
  have e3 : (ε * ‖w‖ + 2 * t) ^ 2 = ε ^ 2 * ‖w‖ ^ 2 + 4 * (ε * t * ‖w‖) + 4 * t ^ 2 := by ring
  rw [e1, e3, e2]
  nlinarith [sq_nonneg t]

theorem score_eq {m : ℕ} (q k : HD m → B16) :
    score q k = (∑ f, (pr q f * conj (pr k f)).re) / Real.sqrt ((2 * m : ℕ) : ℝ) := by
  unfold score
  rw [cardHD]
  congr 1
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [pr]

theorem rope_pr {m : ℕ} (hK : K.Ok eps base m Pmax Ws Ns) {T H : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T) (hp : p.val < Pmax)
    (hx : ∀ f, (x a p f).fin) (hxb : ∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) (f : Fin m) :
    ‖pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m f)‖ ≤ 3 / 128 * ‖pr (x a p) f‖ + 2 * (2:ℝ) ^ (-130:ℤ) := by
  have h0 := hK.rope_ok x a p hp hx hxb (0, f)
  have h1 := hK.rope_ok x a p hp hx hxb (1, f)
  have hr := Complex.abs_re_le_norm (pr (x a p) f)
  have hi := Complex.abs_im_le_norm (pr (x a p) f)
  have hre : (pr (x a p) f).re = (x a p (0, f)).val := rfl
  have him : (pr (x a p) f).im = (x a p (1, f)).val := rfl
  rw [hre] at hr; rw [him] at hi
  set n := ‖pr (x a p) f‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hsq : (|(x a p (0, f)).val| + |(x a p (1, f)).val|) ^ 2 ≤ 2 * n ^ 2 := by
    have e : n ^ 2 = |(x a p (0, f)).val| ^ 2 + |(x a p (1, f)).val| ^ 2 := by
      rw [hn, Complex.sq_norm, Complex.normSq_apply, hre, him, sq_abs, sq_abs]; ring
    rw [e]; nlinarith [sq_nonneg (|(x a p (0, f)).val| - |(x a p (1, f)).val|)]
  have key : ∀ z : ℂ, |z.re| ≤ 3 / 256 * (|(x a p (0, f)).val| + |(x a p (1, f)).val|) + (2:ℝ) ^ (-130:ℤ) →
      |z.im| ≤ 3 / 256 * (|(x a p (0, f)).val| + |(x a p (1, f)).val|) + (2:ℝ) ^ (-130:ℤ) → ‖z‖ ≤ 3 / 128 * n + 2 * (2:ℝ) ^ (-130:ℤ) := by
    intro z a1 a2
    have ht : (0:ℝ) < (2:ℝ) ^ (-130:ℤ) := by positivity
    generalize (2:ℝ) ^ (-130:ℤ) = t at a1 a2 ht ⊢
    set s := |(x a p (0, f)).val| + |(x a p (1, f)).val| with hs
    have hs0 : 0 ≤ s := by positivity
    have hs2 : s ≤ 2 * n := by linarith
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have e1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have b1 : |z.re| ^ 2 ≤ (3 / 256 * s + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 : |z.im| ^ 2 ≤ (3 / 256 * s + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
    have b3 : s * t ≤ 2 * n * t := mul_le_mul_of_nonneg_right hs2 ht.le
    rw [e1]
    nlinarith [sq_nonneg t]
  apply key
  · have : (pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m f)).re =
        (K.rope x a p (0, f)).val - ropeR base (fun f => (x a p f).val) p (0, f) := by
      simp [pr, rot, ropeR]
    rw [this]; exact h0
  · have : (pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m f)).im =
        (K.rope x a p (1, f)).val - ropeR base (fun f => (x a p f).val) p (1, f) := by
      simp [pr, rot, ropeR]; ring
    rw [this]; exact h1

/-- the weighted norm on a pair, when the weight is the constant `gn` -/
theorem norm_pr (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I : Type} {m : ℕ} (w : HD m → B16) {gn : ℝ} (hgn : 0 ≤ gn) (hgn2 : gn ≤ 2 ^ 20)
    (hw : ∀ f, (w f).fin ∧ (w f).val = gn) (x : I → HD m → B16) (i : I) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz Ns (2 * m)) (f : Fin m) :
    ‖pr (K.norm w x i) f - ((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f‖ ≤
      1 / 125 * (gn / rho eps (x i) * ‖pr (x i) f‖) + 2 * (2:ℝ) ^ (-110:ℤ) := by
  have hc : Sz Ns (Fintype.card (HD m)) := by rw [cardHD]; exact hn
  have hr := rho_pos heps (x i)
  have hs : 0 ≤ gn / rho eps (x i) := div_nonneg hgn hr.le
  have h := fun c => (norm_spec hK heps w x i c (hw c).1 (by rw [(hw c).2, abs_of_nonneg hgn]; exact hgn2) hx hxb hc).2
  have e : ‖((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f‖ = gn / rho eps (x i) * ‖pr (x i) f‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  rw [← e]
  apply cnorm_le (by norm_num) (by positivity)
  · have h0 := h (0, f)
    rw [(hw (0, f)).2] at h0
    have a1 : (pr (K.norm w x i) f - ((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f).re =
        (K.norm w x i (0, f)).val - gn * ((x i (0, f)).val / rho eps (x i)) := by simp [pr]; ring
    have a2 : (((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f).re = gn * ((x i (0, f)).val / rho eps (x i)) := by simp [pr]; ring
    rw [a1, a2]; linarith
  · have h0 := h (1, f)
    rw [(hw (1, f)).2] at h0
    have a1 : (pr (K.norm w x i) f - ((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f).im =
        (K.norm w x i (1, f)).val - gn * ((x i (1, f)).val / rho eps (x i)) := by simp [pr]; ring
    have a2 : (((gn / rho eps (x i) : ℝ) : ℂ) * pr (x i) f).im = gn * ((x i (1, f)).val / rho eps (x i)) := by simp [pr]; ring
    rw [a1, a2]; linarith

end NetSem
