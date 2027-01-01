/-
TM.Arith.Sem.And: AND units in whole numbers (DESIGN_ARITH.md section 6; part of lemma G's semantic chain).
An AND unit adds its conditions, each a whole number that is 1 when the condition holds and at most 0 otherwise, and
subtracts the number of conditions less one: the gate is 1 exactly when every condition holds, and at most 0 otherwise.
* `sum_le_length`, `and_sum`: conditions at most 1 reach their number exactly when every one is 1.
* `and_gate`: the gate (sum - (k - 1)) is 1 or at most 0, and it is 1 exactly when all conditions are 1.
* `sum01_le`: a sum of 0/1 values with integer coefficients is at most the sum of the positive coefficients.
-/
import Mathlib

namespace TM.Arith.Sem

/-- conditions at most 1 add up to at most their number -/
theorem sum_le_length : ∀ (xs : List ℤ), (∀ x ∈ xs, x ≤ 1) → xs.sum ≤ xs.length
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_le_length xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons]
    push_cast
    linarith

/-- **the AND**: conditions at most 1 reach their number exactly when every one is 1 -/
theorem and_sum : ∀ (xs : List ℤ), (∀ x ∈ xs, x ≤ 1) → ((xs.length : ℤ) ≤ xs.sum ↔ ∀ x ∈ xs, x = 1)
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have hr : ∀ y ∈ xs, y ≤ 1 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := sum_le_length xs hr
    have ih := and_sum xs hr
    simp only [List.sum_cons, List.length_cons, List.mem_cons, forall_eq_or_imp]
    push_cast
    constructor
    · intro hs
      have hx : x = 1 := by linarith
      refine ⟨hx, ih.mp (by linarith)⟩
    · rintro ⟨hx, hall⟩
      have := ih.mpr hall
      linarith

/-- **the gate of an AND unit**: sum - (k - 1) is at most 1, it is 1 exactly when every condition is 1, and otherwise it is at
most 0 -/
theorem and_gate (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ 1) :
    xs.sum - ((xs.length : ℤ) - 1) ≤ 1 ∧
      (xs.sum - ((xs.length : ℤ) - 1) = 1 ↔ ∀ x ∈ xs, x = 1) ∧
      ((¬ ∀ x ∈ xs, x = 1) → xs.sum - ((xs.length : ℤ) - 1) ≤ 0) := by
  have h1 := sum_le_length xs h
  have h2 := and_sum xs h
  refine ⟨by linarith, ⟨fun he => h2.mp (by linarith), fun ha => by have := h2.mpr ha; linarith⟩, fun hn => ?_⟩
  by_contra hc
  exact hn (h2.mp (by linarith))

/-- a 0/1 value times a coefficient is at most the positive part of the coefficient -/
theorem mul01_le {a x : ℤ} (hx : x = 0 ∨ x = 1) : a * x ≤ max 0 a := by
  rcases hx with rfl | rfl <;> simp

/-- a sum of 0/1 values with coefficients is at most the sum of the positive coefficients -/
theorem sum01_le {ι : Type*} (l : List ι) (a : ι → ℤ) (x : ι → ℤ) (hx : ∀ i ∈ l, x i = 0 ∨ x i = 1) :
    (l.map fun i => a i * x i).sum ≤ (l.map fun i => max 0 (a i)).sum := by
  induction l with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := mul01_le (a := a i) (hx i List.mem_cons_self)
    have h2 := ih (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    linarith

end TM.Arith.Sem
