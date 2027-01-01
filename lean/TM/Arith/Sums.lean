/-
TM.Arith.Sums: sums over the 2560 columns of a sparse row, as sums over its entries.
* `bitsAt_not_mem`: a column that a row does not list has bits 0.
* `sum_bitsAt`: for a row with distinct columns below 2560, the sum over all columns of f c (bits of column c), f c 0 = 0, is the
  sum over the row's entries.
* `sum_coef`: the same for a whole-number linear form (`LinZ.coef`).
-/
import TM.Arith.Machine

open scoped BigOperators

namespace TM.Arith

theorem bitsAt_not_mem {l : List (ℕ × ℕ)} {c : ℕ} (h : c ∉ l.map (·.1)) : bitsAt l c = 0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [bitsAt]
    rw [if_neg (fun h' => h.1 h'.symm)]
    exact ih h.2

theorem coef_not_mem {l : LinZ} {c : ℕ} (h : c ∉ l.map (·.1)) : LinZ.coef l c = 0 := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [LinZ.coef]
    rw [if_neg (fun h' => h.1 h'.symm)]
    exact ih h.2

/-- the sum over the columns of f c (bits of column c) is the sum over the entries -/
theorem sum_bitsAt {d : ℕ} (f : ℕ → ℕ → ℤ) (hf : ∀ c, f c 0 = 0) : ∀ (l : List (ℕ × ℕ)), (l.map (·.1)).Nodup →
    (∀ e ∈ l, e.1 < d) → ∑ c : Fin d, f c.val (bitsAt l c.val) = (l.map fun e => f e.1 e.2).sum
  | [], _, _ => by simp [bitsAt, hf]
  | (k, x) :: l, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_bitsAt f hf l hnd.2 (fun e he => hlt e (List.mem_cons_of_mem _ he))
    have hk0 : bitsAt l k = 0 := bitsAt_not_mem hnd.1
    have hsplit : ∀ c : Fin d, f c.val (bitsAt ((k, x) :: l) c.val) =
        (if c.val = k then f k x else 0) + f c.val (bitsAt l c.val) := by
      intro c
      by_cases hc : c.val = k
      · simp only [bitsAt, hc, if_true, hk0, hf, add_zero]
      · have hb : ¬ k = c.val := fun h => hc h.symm
        simp only [bitsAt, hb, hc, if_false, zero_add]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hk : k < d := hlt (k, x) List.mem_cons_self
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro c _ hne
      rw [if_neg]
      intro h'
      exact hne (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- the sum over the columns of (coefficient of c) times w c is the sum over the entries -/
theorem sum_coef {d : ℕ} (w : ℕ → ℤ) : ∀ (l : LinZ), (l.map (·.1)).Nodup → (∀ e ∈ l, e.1 < d) →
    ∑ c : Fin d, LinZ.coef l c.val * w c.val = (l.map fun e => e.2 * w e.1).sum
  | [], _, _ => by simp [LinZ.coef]
  | (k, x) :: l, hnd, hlt => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := sum_coef w l hnd.2 (fun e he => hlt e (List.mem_cons_of_mem _ he))
    have hk0 : LinZ.coef l k = 0 := coef_not_mem hnd.1
    have hsplit : ∀ c : Fin d, LinZ.coef ((k, x) :: l) c.val * w c.val =
        (if c.val = k then x * w k else 0) + LinZ.coef l c.val * w c.val := by
      intro c
      by_cases hc : c.val = k
      · simp only [LinZ.coef, hc, if_true, hk0, zero_mul, add_zero]
      · have hb : ¬ k = c.val := fun h => hc h.symm
        simp only [LinZ.coef, hb, hc, if_false, zero_add]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    have hk : k < d := hlt (k, x) List.mem_cons_self
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro c _ hne
      rw [if_neg]
      intro h'
      exact hne (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'

end TM.Arith
