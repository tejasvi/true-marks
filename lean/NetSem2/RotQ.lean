/-
NetSem2.RotQ: certified rotary scores for long texts (stage one's NetSem.Rot handled 32 positions of a toy).
* `zpw_errL`: powers of a certified unit complex number keep a linear error bound for every n ≤ N with N * eps ≤ 1/4;
* `rot_small14`: a sharper start value for angles at most 2^-14 (then squaring 14 times reaches angles up to 1);
* `runL`: a kernel-run check of a score profile at every distance n < L that computes each power once (O(L * pairs) products),
  with `runL_spec` saying what it proves;
* `prof_near`: the real score profile (exact cos and sin) against its whole-number value.
-/
import NetSem.Rot

open scoped BigOperators ComplexConjugate

namespace NetSem2

open NetSem

/-- powers: the error grows only linearly, for as many steps as N * eps ≤ 1/4 allows -/
theorem zpw_errL {z : ℤ × ℤ} {x ε : ℝ} (hε : 0 ≤ ε) (h : ‖toC z - rot x‖ ≤ ε) {N : ℕ} (hN : (N : ℝ) * ε ≤ 1 / 4) :
    ∀ n ≤ N, ‖toC (zpw z n) - rot (n * x)‖ ≤ n * (2 * (ε + 2 / 2 ^ 60)) := by
  intro n hn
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
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hn' : (n : ℝ) * ε ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_right hnN hε) hN
    have hδ0 : (0:ℝ) < 2 / 2 ^ 60 := by positivity
    generalize (2:ℝ) / 2 ^ 60 = δ at *
    have h3 : (n : ℝ) * (2 * (ε + δ)) * ε ≤ (ε + δ) / 2 := by
      have : (n : ℝ) * (2 * (ε + δ)) * ε = 2 * (ε + δ) * (n * ε) := by ring
      rw [this]
      have h4 : 2 * (ε + δ) * (n * ε) ≤ 2 * (ε + δ) * (1 / 4) := mul_le_mul_of_nonneg_left hn' (by positivity)
      linarith
    push_cast
    nlinarith

/-- start value for an angle of at most 2^-14: two terms of each series, error about 2^-57 -/
theorem rot_small14 {x x' : ℝ} (hx0 : 0 ≤ x') (hx1 : x' ≤ 1 / 16384) {η : ℝ} (hη : |x - x'| ≤ η) {z : ℤ × ℤ}
    (h1 : |(z.1:ℝ) / 2 ^ 60 - (1 - x' ^ 2 / 2)| ≤ 1 / 2 ^ 58) (h2 : |(z.2:ℝ) / 2 ^ 60 - (x' - x' ^ 3 / 6)| ≤ 1 / 2 ^ 58) :
    ‖toC z - rot x‖ ≤ 2 * (1 / 2 ^ 58 + 1 / 2 ^ 60 + η) := by
  have habs : |x'| = x' := abs_of_nonneg hx0
  have hc := Real.cos_bound (x := x') (by rw [habs]; linarith)
  have hs := Real.sin_bound (x := x') (by rw [habs]; linarith)
  have h4 : |x'| ^ 4 * (5 / 96) ≤ 1 / 2 ^ 60 := by
    rw [habs]
    calc x' ^ 4 * (5 / 96) ≤ (1 / 16384) ^ 4 * (5 / 96) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 4) (by norm_num)
      _ ≤ 1 / 2 ^ 60 := by norm_num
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
    have h5' : |x'| ^ 5 / 100 ≤ 1 / 2 ^ 60 := by
      rw [habs]
      calc x' ^ 5 / 100 ≤ (1 / 16384) ^ 5 / 100 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 5) (by norm_num)
        _ ≤ 1 / 2 ^ 60 := by norm_num
    have h5 : |Real.sin x' - (x' - x' ^ 3 / 6)| ≤ 1 / 2 ^ 60 := hs.trans h5'
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h2 h5)) a2)

/-! ### the kernel-run profile check -/

/-- one step: every power times its base -/
def stepL (cur W : List (ℤ × ℤ)) : List (ℤ × ℤ) := List.zipWith zmul cur W

/-- the whole-number score: Σ (q.1 * c.1 - q.2 * c.2) -/
def dotL (q cur : List (ℤ × ℤ)) : ℤ := (List.zipWith (fun a b => a.1 * b.1 - a.2 * b.2) q cur).sum

/-- check `cond n (score at distance n)` for n = n0, ..., n0 + k - 1, carrying the current powers -/
def runL (W q : List (ℤ × ℤ)) (cond : ℕ → ℤ → Bool) : ℕ → ℕ → List (ℤ × ℤ) → Bool
  | 0, _, _ => true
  | k + 1, n, cur => cond n (dotL q cur) && runL W q cond k (n + 1) (stepL cur W)

theorem stepL_map (W : List (ℤ × ℤ)) (n : ℕ) : stepL (W.map fun w => zpw w n) W = W.map fun w => zpw w (n + 1) := by
  unfold stepL
  induction W with
  | nil => rfl
  | cons w W ih => simp only [List.map_cons, List.zipWith_cons_cons, zpw, ih]

theorem runL_spec (W q : List (ℤ × ℤ)) (cond : ℕ → ℤ → Bool) :
    ∀ k n, runL W q cond k n (W.map fun w => zpw w n) = true →
      ∀ j < k, cond (n + j) (dotL q (W.map fun w => zpw w (n + j))) = true := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [runL, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have h2 := ih (n + 1) (by rw [← stepL_map]; exact h.2) j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at h2

theorem zipWith_ofFn {α β γ : Type} (g : α → β → γ) : ∀ {n : ℕ} (a : Fin n → α) (b : Fin n → β),
    List.zipWith g (List.ofFn a) (List.ofFn b) = List.ofFn fun i => g (a i) (b i)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    rw [zipWith_ofFn g (fun i => a i.succ) (fun i => b i.succ)]

theorem map_ofFn' {α β : Type} (g : α → β) {n : ℕ} (a : Fin n → α) : (List.ofFn a).map g = List.ofFn fun i => g (a i) := by
  simp [List.map_ofFn]; rfl

/-- the list score is the sum over the pairs -/
theorem dotL_ofFn {nf : ℕ} (q W : Fin nf → ℤ × ℤ) (n : ℕ) :
    dotL (List.ofFn q) ((List.ofFn W).map fun w => zpw w n) =
      ∑ f, ((q f).1 * (zpw (W f) n).1 - (q f).2 * (zpw (W f) n).2) := by
  unfold dotL
  rw [map_ofFn', zipWith_ofFn, List.sum_ofFn]

/-- the real score profile against its whole-number value: pair f of the query is (q f) * u, the powers are within e of the
true rotations -/
theorem prof_near {nf : ℕ} (q W : Fin nf → ℤ × ℤ) (θ : Fin nf → ℝ) {u e : ℝ} (hu : 0 < u) (n : ℕ)
    (hW : ∀ f, ‖toC (zpw (W f) n) - rot (n * θ f)‖ ≤ e) :
    |∑ f, ((⟨((q f).1 : ℝ) * u, ((q f).2 : ℝ) * u⟩ : ℂ) * rot (n * θ f)).re -
        ((∑ f, ((q f).1 * (zpw (W f) n).1 - (q f).2 * (zpw (W f) n).2) : ℤ) : ℝ) * (u / 2 ^ 60)| ≤
      ∑ f, ‖(⟨((q f).1 : ℝ) * u, ((q f).2 : ℝ) * u⟩ : ℂ)‖ * e := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  set P : ℂ := ⟨((q f).1 : ℝ) * u, ((q f).2 : ℝ) * u⟩ with hP
  have e1 : (((q f).1 : ℝ) * ((zpw (W f) n).1 : ℝ) - ((q f).2 : ℝ) * ((zpw (W f) n).2 : ℝ)) * (u / 2 ^ 60) =
      (P * toC (zpw (W f) n)).re := by
    simp only [hP, toC, Complex.mul_re]; ring
  rw [e1, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (hW f) (norm_nonneg _)

set_option exponentiation.threshold 1000 in
/-- a certified unit for the rotary frequency theta_f = B^(-f/M), from whole-number facts that the kernel checks:
a = floor(2^100 theta_f) (by its M-th power), z = start value for the angle a / 2^114, then 14 squarings -/
theorem W_of_facts {B M : ℕ} (hB : 0 < B) (hM : 0 < M) (f : Fin M) {a : ℕ} {z : ℤ × ℤ}
    (h1 : a ^ M * B ^ f.val ≤ 2 ^ (100 * M)) (h2 : 2 ^ (100 * M) ≤ (a + 1) ^ M * B ^ f.val) (h3 : a ≤ 2 ^ 100)
    (h4 : |z.1 * 2 ^ 169 - 2 ^ 229 + (a : ℤ) ^ 2| ≤ 2 ^ 171)
    (h5 : |z.2 * (6 * 2 ^ 282) - 6 * (a : ℤ) * 2 ^ 228 + (a : ℤ) ^ 3| ≤ 6 * 2 ^ 284) :
    ‖toC (zsq z 14) - rot (theta (B : ℝ) M f)‖ ≤ 1 / 10 ^ 10 := by
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have p100 : (0:ℝ) < 2 ^ 100 := by positivity
  -- the frequency between a / 2^100 and (a + 1) / 2^100
  have hth := theta_mem (base := (B : ℝ)) hB' hM f (lo := (a : ℝ) / 2 ^ 100) (hi := ((a : ℝ) + 1) / 2 ^ 100) (by positivity) (by positivity)
    (by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast h1)
    (by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast h2)
  obtain ⟨hlo, hhi⟩ := hth
  set θ := theta (B : ℝ) M f with hθ
  have ha : (a : ℝ) ≤ 2 ^ 100 := by exact_mod_cast h3
  have hx0 : (0:ℝ) ≤ (a : ℝ) / 2 ^ 114 := by positivity
  have hx1 : (a : ℝ) / 2 ^ 114 ≤ 1 / 16384 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hη : |θ / 2 ^ 14 - (a : ℝ) / 2 ^ 114| ≤ 1 / 2 ^ 114 := by
    have e1 : θ / 2 ^ 14 - (a : ℝ) / 2 ^ 114 = (θ - (a : ℝ) / 2 ^ 100) / 2 ^ 14 := by ring
    have hnn : 0 ≤ θ - (a : ℝ) / 2 ^ 100 := by linarith
    rw [e1, abs_div, abs_of_nonneg hnn, abs_of_pos (show (0:ℝ) < 2 ^ 14 by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : θ - (a : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 100 := by
      have e2 : ((a : ℝ) + 1) / 2 ^ 100 = (a : ℝ) / 2 ^ 100 + 1 / 2 ^ 100 := by ring
      linarith
    calc (θ - (a : ℝ) / 2 ^ 100) * 2 ^ 114 ≤ (1 / 2 ^ 100) * 2 ^ 114 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 * 2 ^ 14 := by norm_num
  have hz1 : |(z.1:ℝ) / 2 ^ 60 - (1 - ((a : ℝ) / 2 ^ 114) ^ 2 / 2)| ≤ 1 / 2 ^ 58 := by
    have h4' : |(z.1:ℝ) * 2 ^ 169 - 2 ^ 229 + (a:ℝ) ^ 2| ≤ 2 ^ 171 := by exact_mod_cast h4
    have e : (z.1:ℝ) / 2 ^ 60 - (1 - ((a : ℝ) / 2 ^ 114) ^ 2 / 2) = ((z.1:ℝ) * 2 ^ 169 - 2 ^ 229 + (a:ℝ) ^ 2) / 2 ^ 229 := by
      rw [eq_div_iff (by positivity)]; ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 2 ^ 229 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    calc |(z.1:ℝ) * 2 ^ 169 - 2 ^ 229 + (a:ℝ) ^ 2| * 2 ^ 58 ≤ 2 ^ 171 * 2 ^ 58 := mul_le_mul_of_nonneg_right h4' (by positivity)
      _ = 1 * 2 ^ 229 := by norm_num
  have hz2 : |(z.2:ℝ) / 2 ^ 60 - ((a : ℝ) / 2 ^ 114 - ((a : ℝ) / 2 ^ 114) ^ 3 / 6)| ≤ 1 / 2 ^ 58 := by
    have h5' : |(z.2:ℝ) * (6 * 2 ^ 282) - 6 * (a:ℝ) * 2 ^ 228 + (a:ℝ) ^ 3| ≤ 6 * 2 ^ 284 := by exact_mod_cast h5
    have e : (z.2:ℝ) / 2 ^ 60 - ((a : ℝ) / 2 ^ 114 - ((a : ℝ) / 2 ^ 114) ^ 3 / 6) =
        ((z.2:ℝ) * (6 * 2 ^ 282) - 6 * (a:ℝ) * 2 ^ 228 + (a:ℝ) ^ 3) / (6 * 2 ^ 342) := by
      rw [eq_div_iff (by positivity)]; ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 6 * 2 ^ 342 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    calc |(z.2:ℝ) * (6 * 2 ^ 282) - 6 * (a:ℝ) * 2 ^ 228 + (a:ℝ) ^ 3| * 2 ^ 58 ≤ 6 * 2 ^ 284 * 2 ^ 58 :=
          mul_le_mul_of_nonneg_right h5' (by positivity)
      _ = 1 * (6 * 2 ^ 342) := by norm_num
  have h0 := rot_small14 hx0 hx1 hη hz1 hz2
  have hs : (4:ℝ) ^ 14 * (2 * (1 / 2 ^ 58 + 1 / 2 ^ 60 + 1 / 2 ^ 114) + 2 / 2 ^ 60) ≤ 1 := by norm_num
  have h6 := zsq_err (by positivity) h0 14 hs
  have e : (2:ℝ) ^ 14 * (θ / 2 ^ 14) = θ := by field_simp
  rw [e] at h6
  exact h6.trans (by norm_num)

end NetSem2
