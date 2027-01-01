/-
TM.Parse.MarkSum: sums over the columns of a sparse row of the block format.  A row's rest is a list of entries (column, bits);
with distinct columns below the width, the sum over all columns of the entry at c (Cert.restAt) times f c is the sum over the rest
(`sum_restAt`).  With a veto part, the entries on the veto's zero columns are the rest's (`bentry_vzero`).
-/
import Cert.BlockChk

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

/-- the columns of a rest are distinct -/
def colsNodup (rest : List (Nat × Nat)) : Prop := (rest.map (·.1)).Nodup

theorem restAt_eq_of_mem : ∀ {rest : List (Nat × Nat)}, colsNodup rest → ∀ {c b : Nat}, (c, b) ∈ rest → restAt rest c = b
  | [], _, _, _, h => absurd h (by simp)
  | e :: es, hnd, c, b, h => by
    unfold colsNodup at hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1; simp [restAt]
    · have hne : e.1 ≠ c := by
        intro he
        apply hnd.1
        rw [List.mem_map]
        exact ⟨(c, b), h1, by simp [he]⟩
      simp only [restAt, hne, ite_false]
      exact restAt_eq_of_mem hnd.2 h1

theorem restAt_eq_zero : ∀ {rest : List (Nat × Nat)} {c : Nat}, (∀ e ∈ rest, e.1 ≠ c) → restAt rest c = 0
  | [], _, _ => rfl
  | e :: es, c, h => by
    have h1 := h e (List.mem_cons_self ..)
    simp only [restAt, h1, ite_false]
    exact restAt_eq_zero (fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- **a sum over the columns of a sparse row is the sum over its entries** -/
theorem sum_restAt {d : ℕ} (f : ℕ → ℝ) : ∀ (rest : List (Nat × Nat)), colsNodup rest → (∀ e ∈ rest, e.1 < d) →
    ∑ c : Fin d, (bv (restAt rest c.val)).val * f c.val = (rest.map fun e => (bv e.2).val * f e.1).sum
  | [], _, _ => by
    simp only [restAt, List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero; intro c _
    rw [bv_zero, NetSem2.val_zero16, zero_mul]
  | e :: es, hnd, hlt => by
    have hnd' := hnd
    unfold colsNodup at hnd'
    rw [List.map_cons, List.nodup_cons] at hnd'
    have ih := sum_restAt f es hnd'.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have hsplit : ∀ c : Fin d, (bv (restAt (e :: es) c.val)).val * f c.val =
        (if c.val = e.1 then (bv e.2).val * f e.1 else 0) + (bv (restAt es c.val)).val * f c.val := by
      intro c
      by_cases hc : c.val = e.1
      · have hz : restAt es e.1 = 0 := by
          apply restAt_eq_zero
          intro e' he' heq
          apply hnd'.1
          rw [List.mem_map]
          exact ⟨e', he', heq⟩
        rw [hc]
        simp [restAt, hz, bv_zero, NetSem2.val_zero16]
      · have hne : e.1 ≠ c.val := fun h => hc h.symm
        simp only [restAt, hne, ite_false, hc, zero_add]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih]
    have hone : (∑ c : Fin d, if c.val = e.1 then (bv e.2).val * f e.1 else 0) = (bv e.2).val * f e.1 := by
      have he : e.1 < d := hlt e (List.mem_cons_self ..)
      rw [Finset.sum_eq_single (⟨e.1, he⟩ : Fin d)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hone, List.map_cons, List.sum_cons]

/-- **a sum over the columns of a function of the sparse entry at each column** (the function vanishing on the entry 0) is the
sum over the entries -/
theorem sum_restAt_gen {d : ℕ} {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) (hF : ∀ c, F c 0 = 0) :
    ∀ (rest : List (Nat × Nat)), colsNodup rest → (∀ e ∈ rest, e.1 < d) →
    ∑ c : Fin d, F c.val (restAt rest c.val) = (rest.map fun e => F e.1 e.2).sum
  | [], _, _ => by
    simp only [restAt, List.map_nil, List.sum_nil]
    exact Finset.sum_eq_zero fun c _ => hF c.val
  | e :: es, hnd, hlt => by
    have hnd' := hnd
    unfold colsNodup at hnd'
    rw [List.map_cons, List.nodup_cons] at hnd'
    have ih := sum_restAt_gen F hF es hnd'.2 (fun e' he' => hlt e' (List.mem_cons_of_mem _ he'))
    have hsplit : ∀ c : Fin d, F c.val (restAt (e :: es) c.val) =
        (if c.val = e.1 then F e.1 e.2 else 0) + F c.val (restAt es c.val) := by
      intro c
      by_cases hc : c.val = e.1
      · have hz : restAt es e.1 = 0 := by
          apply restAt_eq_zero
          intro e' he' heq
          apply hnd'.1
          rw [List.mem_map]
          exact ⟨e', he', heq⟩
        rw [hc]
        simp [restAt, hz, hF]
      · have hne : e.1 ≠ c.val := fun h => hc h.symm
        simp only [restAt, hne, ite_false, hc, zero_add]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, ih]
    have hone : (∑ c : Fin d, if c.val = e.1 then F e.1 e.2 else 0) = F e.1 e.2 := by
      have he : e.1 < d := hlt e (List.mem_cons_self ..)
      rw [Finset.sum_eq_single (⟨e.1, he⟩ : Fin d)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hone, List.map_cons, List.sum_cons]

end TM.Parse
