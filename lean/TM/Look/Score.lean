/-
TM.Look.Score: the score of a look-up head between the MARK p and an earlier position j, against the exact profile of the
pair products, under the machine contract (`Kernel.Ok3`).

* `rope_pr3`: contract v3's rotation clause, pair by pair (the joint paper's `NetSem.rope_pr`, which is stated for contract v1):
  a rotated pair is within 3/128 of its size (plus 2^-129) of the exactly rotated pair.
* `profile`: the exact score profile of query pairs Q against key pairs Kk at the distance n, the sum over the pairs of
  Re(Q_i conj(Kk_i) rot(n theta_i)).  For pairs that are multiples of (1, 1), as in the design, it is the sum of
  2 a_i b_i cos(n theta_i) (`profile_real`).
* `pairs_near`: rotated pairs u, w within e (relative) and t (absolute) of the exactly rotated Q and Kk give a sum of products
  within the sum over the pairs of (e |Q_i| + t)((1 + e)|Kk_i| + t) + |Q_i| (e |Kk_i| + t) of the profile at the distance p - j.
* `pairs_abs`: the sizes of the products under the same conditions (for the contract's size clause).
-/
import NetSem.Pairs
import NetSem2.Contract3

open scoped BigOperators ComplexConjugate
open B16 NetSem

namespace TM.Look

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- contract v3's rotation clause for one rotary pair -/
theorem rope_pr3 (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T H : ℕ} (x : Fin H → Fin T → HD m0 → B16) (a : Fin H)
    (p : Fin T) (hp : p.val < Pmax) (hx : ∀ f, (x a p f).fin) (hxb : ∀ f, |(x a p f).val| ≤ (2:ℝ) ^ (40:ℤ)) (f : Fin m0) :
    ‖pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m0 f)‖ ≤
      3 / 128 * ‖pr (x a p) f‖ + 2 * (2:ℝ) ^ (-130:ℤ) := by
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
      |z.im| ≤ 3 / 256 * (|(x a p (0, f)).val| + |(x a p (1, f)).val|) + (2:ℝ) ^ (-130:ℤ) →
      ‖z‖ ≤ 3 / 128 * n + 2 * (2:ℝ) ^ (-130:ℤ) := by
    intro z a1 a2
    have ht : (0:ℝ) < (2:ℝ) ^ (-130:ℤ) := by positivity
    generalize (2:ℝ) ^ (-130:ℤ) = t at a1 a2 ht ⊢
    set s := |(x a p (0, f)).val| + |(x a p (1, f)).val| with hs
    have hs0 : 0 ≤ s := by positivity
    have hs2 : s ≤ 2 * n := by linarith
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    have e1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have b1 : |z.re| ^ 2 ≤ (3 / 256 * s + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 : |z.im| ^ 2 ≤ (3 / 256 * s + t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a2 2
    have b3 : s * t ≤ 2 * n * t := mul_le_mul_of_nonneg_right hs2 ht.le
    rw [e1]
    nlinarith [sq_nonneg t]
  apply key
  · have : (pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m0 f)).re =
        (K.rope x a p (0, f)).val - ropeR base (fun f => (x a p f).val) p (0, f) := by
      simp [pr, rot, ropeR]
    rw [this]; exact h0
  · have : (pr (K.rope x a p) f - pr (x a p) f * rot (p * theta base m0 f)).im =
        (K.rope x a p (1, f)).val - ropeR base (fun f => (x a p f).val) p (1, f) := by
      simp [pr, rot, ropeR]; ring
    rw [this]; exact h1

/-- the exact score profile: query pairs Q against key pairs Kk at the distance n -/
noncomputable def profile (base : ℝ) {m : ℕ} (Q Kk : Fin m → ℂ) (n : ℝ) : ℝ :=
  ∑ i, (Q i * conj (Kk i) * rot (n * theta base m i)).re

/-- pairs that are multiples of (1, 1): the profile is the sum of 2 a_i b_i cos(n theta_i) -/
theorem profile_real (base : ℝ) {m : ℕ} (a b : Fin m → ℝ) (n : ℝ) :
    profile base (fun i => (a i : ℂ) * ⟨1, 1⟩) (fun i => (b i : ℂ) * ⟨1, 1⟩) n =
      ∑ i, 2 * a i * b i * Real.cos (n * theta base m i) := by
  unfold profile
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (a i : ℂ) * ⟨1, 1⟩ * conj ((b i : ℂ) * ⟨1, 1⟩) = ((2 * a i * b i : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [e]
  simp [rot, Complex.mul_re]

/-- one pair: rotated u, w near the exactly rotated Q, Kk -/
theorem pair_near (base : ℝ) {m : ℕ} (i : Fin m) (u w Q Kk : ℂ) (p j e t : ℝ) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hu : ‖u - Q * rot (p * theta base m i)‖ ≤ e * ‖Q‖ + t)
    (hw : ‖w - Kk * rot (j * theta base m i)‖ ≤ e * ‖Kk‖ + t) :
    |(u * conj w).re - (Q * conj Kk * rot ((p - j) * theta base m i)).re| ≤
      (e * ‖Q‖ + t) * ((1 + e) * ‖Kk‖ + t) + ‖Q‖ * (e * ‖Kk‖ + t) := by
  set A := Q * rot (p * theta base m i) with hA
  set B := Kk * rot (j * theta base m i) with hB
  have hAB : A * conj B = Q * conj Kk * rot ((p - j) * theta base m i) := by
    rw [hA, hB, map_mul, show (p - j) * theta base m i = p * theta base m i - j * theta base m i by ring,
      ← rot_mul_conj]
    ring
  have hnA : ‖A‖ = ‖Q‖ := by rw [hA, norm_mul, norm_rot, mul_one]
  have hnB : ‖B‖ = ‖Kk‖ := by rw [hB, norm_mul, norm_rot, mul_one]
  have hsplit : u * conj w - A * conj B = (u - A) * conj w + A * conj (w - B) := by
    rw [map_sub]; ring
  have hw' : ‖w‖ ≤ (1 + e) * ‖Kk‖ + t := by
    have := norm_le_insert' w B
    calc ‖w‖ ≤ ‖B‖ + ‖w - B‖ := by
            have h := norm_add_le B (w - B); rw [add_sub_cancel] at h; exact h
      _ ≤ ‖Kk‖ + (e * ‖Kk‖ + t) := by rw [hnB]; linarith
      _ = (1 + e) * ‖Kk‖ + t := by ring
  rw [← hAB]
  calc |(u * conj w).re - (A * conj B).re| = |(u * conj w - A * conj B).re| := by rw [Complex.sub_re]
    _ ≤ ‖u * conj w - A * conj B‖ := Complex.abs_re_le_norm _
    _ = ‖(u - A) * conj w + A * conj (w - B)‖ := by rw [hsplit]
    _ ≤ ‖(u - A) * conj w‖ + ‖A * conj (w - B)‖ := norm_add_le _ _
    _ = ‖u - A‖ * ‖w‖ + ‖A‖ * ‖w - B‖ := by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    _ ≤ (e * ‖Q‖ + t) * ((1 + e) * ‖Kk‖ + t) + ‖Q‖ * (e * ‖Kk‖ + t) := by
        rw [hnA]
        exact add_le_add (mul_le_mul hu hw' (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

/-- all pairs: the sum of the products of the rotated pairs against the exact profile at the distance p - j -/
theorem pairs_near (base : ℝ) {m : ℕ} (u w Q Kk : Fin m → ℂ) (p j e t : ℝ) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hu : ∀ i, ‖u i - Q i * rot (p * theta base m i)‖ ≤ e * ‖Q i‖ + t)
    (hw : ∀ i, ‖w i - Kk i * rot (j * theta base m i)‖ ≤ e * ‖Kk i‖ + t) :
    |∑ i, (u i * conj (w i)).re - profile base Q Kk (p - j)| ≤
      ∑ i, ((e * ‖Q i‖ + t) * ((1 + e) * ‖Kk i‖ + t) + ‖Q i‖ * (e * ‖Kk i‖ + t)) := by
  unfold profile
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact pair_near base i (u i) (w i) (Q i) (Kk i) p j e t he ht (hu i) (hw i)

/-- the sizes of the products of the rotated pairs -/
theorem pairs_abs (base : ℝ) {m : ℕ} (u w Q Kk : Fin m → ℂ) (p j e t : ℝ) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hu : ∀ i, ‖u i - Q i * rot (p * theta base m i)‖ ≤ e * ‖Q i‖ + t)
    (hw : ∀ i, ‖w i - Kk i * rot (j * theta base m i)‖ ≤ e * ‖Kk i‖ + t) :
    ∑ i, ‖u i‖ * ‖w i‖ ≤ ∑ i, ((1 + e) * ‖Q i‖ + t) * ((1 + e) * ‖Kk i‖ + t) := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : ∀ (z c : ℂ) (φ : ℝ), ‖z - c * rot φ‖ ≤ e * ‖c‖ + t → ‖z‖ ≤ (1 + e) * ‖c‖ + t := by
    intro z c φ h
    have h2 := norm_add_le (c * rot φ) (z - c * rot φ)
    rw [add_sub_cancel, norm_mul, norm_rot, mul_one] at h2
    linarith
  exact mul_le_mul (hn _ _ _ (hu i)) (hn _ _ _ (hw i)) (norm_nonneg _) (by positivity)

end TM.Look
