/-
M3.ProfBound: from the kernel-checked whole-number profiles (M3.Prof<h>) to bounds on the exact real profiles at every distance
n < 4096: `prR q kh n` is the profile of whole-number query pairs q (times 2^-kh) over all 64 pairs, `pr1R a f kh n` the profile of one
pair f.  The certified powers of `RotQwen3.WL` are within `eN` of the exact rotations at every n <= 4096 (`WL_pow_err`).
-/
import M3.ProfRun
import NetSem2.RotQwen3

open scoped BigOperators ComplexConjugate

namespace NetSem2.M3

open NetSem NetSem2

/-- the rotary frequency of pair f of Qwen3 (base 10^6, 64 pairs) -/
noncomputable def thQ (f : Fin 64) : ℝ := theta (1000000 : ℝ) 64 f

/-- error of the certified powers at every distance n <= 4096 -/
noncomputable def eN : ℝ := 4096 * (2 * (1 / 10 ^ 10 + 2 / 2 ^ 60))

theorem eN_pos : 0 < eN := by unfold eN; positivity

theorem WL_pow_err (f : Fin 64) (n : ℕ) (hn : n ≤ 4096) :
    ‖toC (zpw (RotQwen3.WL.getD f.val (0, 0)) n) - rot (n * thQ f)‖ ≤ eN := by
  have h := RotQwen3.W_err f
  have hth : theta ((1000000 : ℕ) : ℝ) 64 f = thQ f := by unfold thQ; norm_num
  rw [hth] at h
  have h2 := zpw_errL (by norm_num) h (N := 4096) (by norm_num) n hn
  refine h2.trans ?_
  unfold eN
  have : (n : ℝ) ≤ 4096 := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- the real profile of whole-number query pairs q (times 2^-kh) at distance n -/
noncomputable def prR (q : Fin 64 → ℤ × ℤ) (kh : ℕ) (n : ℝ) : ℝ :=
  ∑ f, (((q f).1 : ℝ) / 2 ^ kh * Real.cos (n * thQ f) - ((q f).2 : ℝ) / 2 ^ kh * Real.sin (n * thQ f))

/-- its whole-number value from the certified powers -/
def prZ (q : Fin 64 → ℤ × ℤ) (n : ℕ) : ℤ :=
  ∑ f, ((q f).1 * (zpw (RotQwen3.WL.getD f.val (0, 0)) n).1 - (q f).2 * (zpw (RotQwen3.WL.getD f.val (0, 0)) n).2)

theorem prR_near (q : Fin 64 → ℤ × ℤ) (kh n : ℕ) (hn : n ≤ 4096) :
    |prR q kh n - (prZ q n : ℝ) / 2 ^ (kh + 60)| ≤ ((∑ f, (|(q f).1| + |(q f).2|) : ℤ) : ℝ) / 2 ^ kh * eN := by
  have hu : (0:ℝ) < 1 / 2 ^ kh := by positivity
  have h := prof_near q (fun f => RotQwen3.WL.getD f.val (0, 0)) thQ hu n (fun f => WL_pow_err f n hn)
  have e1 : ∑ f, ((⟨((q f).1 : ℝ) * (1 / 2 ^ kh), ((q f).2 : ℝ) * (1 / 2 ^ kh)⟩ : ℂ) * rot (n * thQ f)).re = prR q kh n := by
    unfold prR
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Complex.mul_re, rot]
    ring
  have e2 : ((prZ q n : ℤ) : ℝ) * (1 / 2 ^ kh / 2 ^ 60) = (prZ q n : ℝ) / 2 ^ (kh + 60) := by
    rw [pow_add]; field_simp
  have eq : prR q kh n - (prZ q n : ℝ) / 2 ^ (kh + 60) =
      ∑ f, ((⟨((q f).1 : ℝ) * (1 / 2 ^ kh), ((q f).2 : ℝ) * (1 / 2 ^ kh)⟩ : ℂ) * rot (n * thQ f)).re -
        ((prZ q n : ℤ) : ℝ) * (1 / 2 ^ kh / 2 ^ 60) := by rw [e1, e2]
  rw [eq]
  refine h.trans ?_
  have hb : ∀ f, ‖(⟨((q f).1 : ℝ) * (1 / 2 ^ kh), ((q f).2 : ℝ) * (1 / 2 ^ kh)⟩ : ℂ)‖ * eN ≤
      ((|(q f).1| + |(q f).2| : ℤ) : ℝ) / 2 ^ kh * eN := by
    intro f
    apply mul_le_mul_of_nonneg_right _ eN_pos.le
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only
    rw [abs_mul, abs_mul, abs_of_pos hu]; push_cast; ring
  refine (Finset.sum_le_sum fun f _ => hb f).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_div]
  push_cast
  rfl

/-- the real profile of one pair -/
noncomputable def pr1R (a : ℤ × ℤ) (f : Fin 64) (kh : ℕ) (n : ℝ) : ℝ :=
  (a.1 : ℝ) / 2 ^ kh * Real.cos (n * thQ f) - (a.2 : ℝ) / 2 ^ kh * Real.sin (n * thQ f)

theorem pr1R_near (a : ℤ × ℤ) (f : Fin 64) (i : ℕ) (hi : f.val = i) (kh n : ℕ) (hn : n ≤ 4096) :
    |pr1R a f kh n - (dot1 a (zpw (RotQwen3.WL.getD i (0, 0)) n) : ℝ) / 2 ^ (kh + 60)| ≤
      ((|a.1| + |a.2| : ℤ) : ℝ) / 2 ^ kh * eN := by
  subst hi
  have hu : (0:ℝ) < 1 / 2 ^ kh := by positivity
  have h1 := prof_near (nf := 1) (fun _ => a) (fun _ => RotQwen3.WL.getD f.val (0, 0)) (fun _ => thQ f) hu n
    (fun _ => WL_pow_err f n hn)
  simp only [Fin.sum_univ_one] at h1
  have e1 : ((⟨(a.1 : ℝ) * (1 / 2 ^ kh), (a.2 : ℝ) * (1 / 2 ^ kh)⟩ : ℂ) * rot (n * thQ f)).re = pr1R a f kh n := by
    unfold pr1R; simp only [Complex.mul_re, rot]; ring
  have e2 : ((a.1 * (zpw (RotQwen3.WL.getD f.val (0, 0)) n).1 - a.2 * (zpw (RotQwen3.WL.getD f.val (0, 0)) n).2 : ℤ) : ℝ) *
      (1 / 2 ^ kh / 2 ^ 60) = (dot1 a (zpw (RotQwen3.WL.getD f.val (0, 0)) n) : ℝ) / 2 ^ (kh + 60) := by
    unfold dot1; rw [pow_add]; field_simp
  rw [e1, e2] at h1
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ eN_pos.le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp only
  rw [abs_mul, abs_mul, abs_of_pos hu]; push_cast; ring

theorem getD_map' {α β : Type} (g : α → β) (d : α) (d' : β) :
    ∀ (l : List α) (i : ℕ), i < l.length → (l.map g).getD i d' = g (l.getD i d)
  | [], i, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map' g d d' l i (by simpa using h)

/-- a list score is the sum over the indices -/
theorem dotL_eq_sum : ∀ (q c : List (ℤ × ℤ)) (N : ℕ), q.length = N → c.length = N →
    dotL q c = ∑ f : Fin N, dot1 (q.getD f.val (0, 0)) (c.getD f.val (0, 0))
  | [], c, N, hq, hc => by
    subst hq; simp [dotL]
  | a :: q, [], N, hq, hc => by simp at hq hc; omega
  | a :: q, b :: c, N, hq, hc => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hq; omega⟩
    have ih := dotL_eq_sum q c N' (by simpa using hq) (by simpa using hc)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [← ih]
    unfold dotL dot1
    simp [List.zipWith_cons_cons, List.sum_cons]

theorem WL_length : RotQwen3.WL.length = 64 := by decide

/-- the list form of the whole-number profile -/
theorem dotL_powers (qP : List (ℤ × ℤ)) (hq : qP.length = 64) (n : ℕ) :
    dotL qP (RotQwen3.WL.map fun w => zpw w n) = prZ (fun f => qP.getD f.val (0, 0)) n := by
  rw [dotL_eq_sum qP _ 64 hq (by rw [List.length_map, WL_length])]
  unfold prZ
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [getD_map' (fun w => zpw w n) (0, 0) (0, 0) RotQwen3.WL f.val (by rw [WL_length]; exact f.isLt)]
  rfl

theorem getD_powers (n i : ℕ) (hi : i < 64) :
    (RotQwen3.WL.map fun w => zpw w n).getD i (0, 0) = zpw (RotQwen3.WL.getD i (0, 0)) n :=
  getD_map' (fun w => zpw w n) (0, 0) (0, 0) RotQwen3.WL i (by rw [WL_length]; exact hi)

/-- **profile bounds of one head** from its whole-number check: peak pairs (list `qP`, zero on pairs 62, 63), pair 62, pair 63 -/
theorem prof_of_check {d kh : ℕ} {qP : List (ℤ × ℤ)} {q62 q63 : ℤ × ℤ} {pLo pHi fLo fHi oLo : ℤ} (hq : qP.length = 64)
    (h : ∀ n < 4096, ((if n = d then decide (pLo ≤ dotL qP (RotQwen3.WL.map fun w => zpw w n))
        else decide (dotL qP (RotQwen3.WL.map fun w => zpw w n) ≤ pHi)) &&
      (decide (fLo ≤ dot1 q62 ((RotQwen3.WL.map fun w => zpw w n).getD 62 (0, 0))) &&
        decide (dot1 q62 ((RotQwen3.WL.map fun w => zpw w n).getD 62 (0, 0)) ≤ fHi)) &&
      decide (oLo ≤ dot1 q63 ((RotQwen3.WL.map fun w => zpw w n).getD 63 (0, 0)))) = true) :
    ∀ n < 4096,
      (n = d → (pLo : ℝ) / 2 ^ (kh + 60) - ((∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) : ℝ) / 2 ^ kh * eN ≤
        prR (fun f => qP.getD f.val (0, 0)) kh n) ∧
      (n ≠ d → prR (fun f => qP.getD f.val (0, 0)) kh n ≤
        (pHi : ℝ) / 2 ^ (kh + 60) + ((∑ f : Fin 64, (|(qP.getD f.val (0, 0)).1| + |(qP.getD f.val (0, 0)).2|) : ℤ) : ℝ) / 2 ^ kh * eN) ∧
      (fLo : ℝ) / 2 ^ (kh + 60) - ((|q62.1| + |q62.2| : ℤ) : ℝ) / 2 ^ kh * eN ≤ pr1R q62 62 kh n ∧
      pr1R q62 62 kh n ≤ (fHi : ℝ) / 2 ^ (kh + 60) + ((|q62.1| + |q62.2| : ℤ) : ℝ) / 2 ^ kh * eN ∧
      (oLo : ℝ) / 2 ^ (kh + 60) - ((|q63.1| + |q63.2| : ℤ) : ℝ) / 2 ^ kh * eN ≤ pr1R q63 63 kh n := by
  intro n hn
  have hc := h n hn
  rw [getD_powers n 62 (by norm_num), getD_powers n 63 (by norm_num), dotL_powers qP hq n] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hP, hF1, hF2⟩, hO⟩ := hc
  have nP := abs_le.mp (prR_near (fun f => qP.getD f.val (0, 0)) kh n hn.le)
  have nF := abs_le.mp (pr1R_near q62 62 62 rfl kh n hn.le)
  have nO := abs_le.mp (pr1R_near q63 63 63 rfl kh n hn.le)
  have hF1' : (fLo : ℝ) ≤ dot1 q62 (zpw (RotQwen3.WL.getD 62 (0, 0)) n) := by exact_mod_cast hF1
  have hF2' : (dot1 q62 (zpw (RotQwen3.WL.getD 62 (0, 0)) n) : ℝ) ≤ fHi := by exact_mod_cast hF2
  have hO' : (oLo : ℝ) ≤ dot1 q63 (zpw (RotQwen3.WL.getD 63 (0, 0)) n) := by exact_mod_cast hO
  have hpos : (0:ℝ) < 2 ^ (kh + 60) := by positivity
  refine ⟨fun hd => ?_, fun hd => ?_, ?_, ?_, ?_⟩
  · rw [if_pos hd] at hP
    simp only [decide_eq_true_eq] at hP
    have : (pLo : ℝ) ≤ prZ (fun f => qP.getD f.val (0, 0)) n := by exact_mod_cast hP
    have := div_le_div_of_nonneg_right this hpos.le
    linarith
  · rw [if_neg hd] at hP
    simp only [decide_eq_true_eq] at hP
    have : (prZ (fun f => qP.getD f.val (0, 0)) n : ℝ) ≤ pHi := by exact_mod_cast hP
    have := div_le_div_of_nonneg_right this hpos.le
    linarith
  · have := div_le_div_of_nonneg_right hF1' hpos.le; linarith
  · have := div_le_div_of_nonneg_right hF2' hpos.le; linarith
  · have := div_le_div_of_nonneg_right hO' hpos.le; linarith

end NetSem2.M3
