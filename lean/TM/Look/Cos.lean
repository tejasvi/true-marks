/-
TM.Look.Cos: cosines of the rotary frequencies of Qwen3 (base 10^6, 64 pairs) at every distance below 4,097, as whole numbers
with a certified error, and a kernel-run check over the distances that sees the powers of every pair.

* `cz f n`: the n-th power of the certified unit of pair f (NetSem2.RotQwen3.WL), formed one product (`zmul`) per step, in
  units of 2^-60.
* `cz_err`, `cos_near`, `sin_near`: for n ≤ 4096 the power is within eN = 4096 * 2 * (10^-10 + 2^-59) of rot(n theta_f); so its
  parts are within eN of cos(n theta_f) and sin(n theta_f) (the joint paper's W_err and zpw_errL).
* `runC W cond k n cur`: checks `cond n' cur'` at n' = n, ..., n + k - 1, where cur' is the list of the powers at n' (computed
  once per step); `runC_spec` says what a `true` proves.
* `sum_ge_thr`: a lower bound for the sum over any k indices of a family, from any threshold t: k t minus the sum of the
  shortfalls max(0, t - c_i).  With t the k-th smallest value it is the sum of the k smallest values, and no sorting enters
  the proof.
-/
import NetSem2.RotQwen3
import TM.Look.Score

open scoped BigOperators
open NetSem NetSem2

namespace TM.Look

/-- the certified unit of rotary pair f of Qwen3 -/
def wq (f : ℕ) : ℤ × ℤ := RotQwen3.WL.getD f (0, 0)

/-- its n-th power, one product per step, in units of 2^-60 -/
def cz (f n : ℕ) : ℤ × ℤ := zpw (wq f) n

/-- the error of every power up to the 4096-th -/
noncomputable def eN : ℝ := 4096 * (2 * (1 / 10 ^ 10 + 2 / 2 ^ 60))

theorem eN_pos : 0 < eN := by unfold eN; positivity

theorem eN_le : eN ≤ 1 / 1000000 := by unfold eN; norm_num

/-- the frequencies of Qwen3: theta_f = (10^6)^(-f/64) -/
noncomputable def thQ (f : Fin 64) : ℝ := theta ((1000000 : ℕ) : ℝ) 64 f

theorem cz_err (f : Fin 64) (n : ℕ) (hn : n ≤ 4096) :
    ‖toC (cz f n) - rot (n * thQ f)‖ ≤ eN := by
  have h := zpw_errL (by norm_num) (RotQwen3.W_err f) (N := 4096) (by norm_num) n hn
  calc ‖toC (cz f n) - rot (n * thQ f)‖ ≤ n * (2 * (1 / 10 ^ 10 + 2 / 2 ^ 60)) := h
    _ ≤ eN := by
      unfold eN
      have : (n : ℝ) ≤ 4096 := by exact_mod_cast hn
      have h0 : (0:ℝ) ≤ 2 * (1 / 10 ^ 10 + 2 / 2 ^ 60) := by positivity
      exact mul_le_mul_of_nonneg_right this h0

theorem cos_near (f : Fin 64) (n : ℕ) (hn : n ≤ 4096) :
    |Real.cos (n * thQ f) - ((cz f n).1 : ℝ) / 2 ^ 60| ≤ eN := by
  have h := cz_err f n hn
  have hre := Complex.abs_re_le_norm (toC (cz f n) - rot (n * thQ f))
  have e : (toC (cz f n) - rot (n * thQ f)).re = ((cz f n).1 : ℝ) / 2 ^ 60 - Real.cos (n * thQ f) := by
    simp [toC, rot]
  rw [e, abs_sub_comm] at hre
  linarith

theorem sin_near (f : Fin 64) (n : ℕ) (hn : n ≤ 4096) :
    |Real.sin (n * thQ f) - ((cz f n).2 : ℝ) / 2 ^ 60| ≤ eN := by
  have h := cz_err f n hn
  have him := Complex.abs_im_le_norm (toC (cz f n) - rot (n * thQ f))
  have e : (toC (cz f n) - rot (n * thQ f)).im = ((cz f n).2 : ℝ) / 2 ^ 60 - Real.sin (n * thQ f) := by
    simp [toC, rot]
  rw [e, abs_sub_comm] at him
  linarith

/-! ### A check over the distances that sees every power -/

/-- check `cond n cur` for n = n0, ..., n0 + k - 1, where cur holds the powers at n (one product per pair and step) -/
def runC (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) : ℕ → ℕ → List (ℤ × ℤ) → Bool
  | 0, _, _ => true
  | k + 1, n, cur => cond n cur && runC W cond k (n + 1) (NetSem2.stepL cur W)

theorem runC_spec (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) :
    ∀ k n, runC W cond k n (W.map fun w => zpw w n) = true →
      ∀ j < k, cond (n + j) (W.map fun w => zpw w (n + j)) = true := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [runC, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have h2 := ih (n + 1) (by rw [← NetSem2.stepL_map]; exact h.2) j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at h2

/-- the powers at n of a list of pairs, as the check sees them -/
theorem powers_getD (fs : List ℕ) (n i : ℕ) (hi : i < fs.length) :
    ((fs.map wq).map fun w => zpw w n).getD i (0, 0) = cz (fs.getD i 0) n := by
  rw [List.map_map, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]
  rfl

/-! ### The sum over any k indices, from a threshold -/

/-- for any threshold t, the sum of c over a set D of k indices is at least k t minus the sum over all indices of the
shortfalls max(0, t - c_i) -/
theorem sum_ge_thr {ι : Type} (s D : Finset ι) (hD : D ⊆ s) (c : ι → ℝ) (t : ℝ) :
    (D.card : ℝ) * t - ∑ i ∈ s, max 0 (t - c i) ≤ ∑ i ∈ D, c i := by
  have h1 : ∑ i ∈ D, max 0 (t - c i) ≤ ∑ i ∈ s, max 0 (t - c i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hD fun i _ _ => le_max_left _ _
  have h2 : (D.card : ℝ) * t - ∑ i ∈ D, max 0 (t - c i) ≤ ∑ i ∈ D, c i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by linarith [le_max_right 0 (t - c i)]
  linarith

end TM.Look
