/-
R1.Prof4A: the profile bound of a design-(A) head at distance 0.  Paper 1's prof_bounds (M6att.Gen) bounds the
exactly rotated dot product with the key -1 at every distance 1..4095 from a kernel run; under design (A) the current mark has the key
-1 too, so HeadNums4A also needs distance 0, where the rotation is the identity and the dot product is minus the sum of the query
entries (`exDot_neg1_zero`).  `po_of_split` joins the two.
-/
import R1.Head4A

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

/-- at distance 0 the exactly rotated dot product with the key -1 is minus the sum of the query entries -/
theorem exDot_neg1_zero (x : HD 64 → ℝ) : exDot 1000000 x (fun _ => -1) ((0:ℕ):ℝ) = -∑ i : Fin 64, (x (0, i) + x (1, i)) := by
  rw [exDot_neg1]
  simp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- the profile bound at every distance but δ, from the bound at the distances 1..4095 (paper 1's prof_bounds) and at 0 -/
theorem po_of_split {Qv : HD 64 → ℝ} {δ : ℕ} {Poth : ℝ}
    (hpo : ∀ n : ℕ, n < 4096 → n ≠ 0 → n ≠ δ → exDot 1000000 Qv (fun _ => -1) n ≤ Poth)
    (h0 : -∑ i : Fin 64, (Qv (0, i) + Qv (1, i)) ≤ Poth) :
    ∀ n : ℕ, n < 4096 → n ≠ δ → exDot 1000000 Qv (fun _ => -1) n ≤ Poth := by
  intro n hn hnd
  by_cases h : n = 0
  · subst h; rw [exDot_neg1_zero]; exact h0
  · exact hpo n hn h hnd

end R1
