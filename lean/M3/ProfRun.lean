/-
M3.ProfRun: the kernel-run check of score profiles at every distance, for several query pairs at once.
`runC W cond k n cur` checks `cond n' (powers at n')` for n' = n, ..., n + k - 1, computing each power once from the previous one
(`RotQ.stepL`), and `runC_spec` says what a successful run proves.  `dot1` is the whole-number score of one pair.
-/
import NetSem2.RotQ

open scoped BigOperators ComplexConjugate

namespace NetSem2.M3

open NetSem NetSem2

/-- whole-number score of one pair: a.1 * c.1 - a.2 * c.2 -/
def dot1 (a c : ℤ × ℤ) : ℤ := a.1 * c.1 - a.2 * c.2

/-- check `cond n (powers at n)` for n = n0, ..., n0 + k - 1, carrying the current powers -/
def runC (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) : ℕ → ℕ → List (ℤ × ℤ) → Bool
  | 0, _, _ => true
  | k + 1, n, cur => cond n cur && runC W cond k (n + 1) (stepL cur W)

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
    · have h2 := ih (n + 1) (by rw [← stepL_map]; exact h.2) j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at h2

/-- the run from the start: every distance below k -/
theorem runC_all (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) (k : ℕ)
    (h : runC W cond k 0 (W.map fun w => zpw w 0) = true) : ∀ n < k, cond n (W.map fun w => zpw w n) = true := by
  intro n hn
  have := runC_spec W cond k 0 h n hn
  simpa using this

/-- a chunked run: the powers at the end of one chunk are the start of the next -/
def runE (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) : ℕ → ℕ → List (ℤ × ℤ) → Bool × List (ℤ × ℤ)
  | 0, _, cur => (true, cur)
  | k + 1, n, cur => let r := runE W cond k (n + 1) (stepL cur W); (cond n cur && r.1, r.2)

theorem runE_spec (W : List (ℤ × ℤ)) (cond : ℕ → List (ℤ × ℤ) → Bool) :
    ∀ k n, (runE W cond k n (W.map fun w => zpw w n)).1 = true →
      (∀ j < k, cond (n + j) (W.map fun w => zpw w (n + j)) = true) ∧
      (runE W cond k n (W.map fun w => zpw w n)).2 = W.map fun w => zpw w (n + k) := by
  intro k
  induction k with
  | zero => intro n _; exact ⟨fun j hj => by omega, by simp [runE]⟩
  | succ k ih =>
    intro n h
    simp only [runE, Bool.and_eq_true] at h ⊢
    rw [stepL_map] at h ⊢
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih (n + 1) h2
    refine ⟨fun j hj => ?_, by rw [ih2]; congr 2; funext w; congr 1; omega⟩
    rcases j with _ | j
    · simpa using h1
    · have := ih1 j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

end NetSem2.M3
