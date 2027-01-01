/-
TM.Parse.Sem.Sums: sums of 0/1 values over the places a..b (lemma P, part P5): the count of the places where a predicate holds,
all of them, none of them, at most one of them.
-/
import TM.Parse.Sem.Model

namespace TM.Parse.Sem

open Finset

theorem sumP_congr {f g : ℕ → ℤ} {a b : ℕ} (h : ∀ q ∈ Icc a b, f q = g q) : sumP f a b = sumP g a b :=
  Finset.sum_congr rfl h

theorem sumP_nonneg {f : ℕ → ℤ} {a b : ℕ} (h : ∀ q ∈ Icc a b, 0 ≤ f q) : 0 ≤ sumP f a b :=
  Finset.sum_nonneg h

theorem sumP_le {f g : ℕ → ℤ} {a b : ℕ} (h : ∀ q ∈ Icc a b, f q ≤ g q) : sumP f a b ≤ sumP g a b :=
  Finset.sum_le_sum h

/-- the sum of 0/1 values is the count of the places where the predicate holds -/
theorem sumP_bI_card (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    sumP (fun q => bI (P q)) a b = (((Icc a b).filter P).card : ℤ) := by
  unfold sumP bI
  rw [Finset.sum_boole]

theorem sumP_bI_le (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    sumP (fun q => bI (P q)) a b ≤ ((b + 1 - a : ℕ) : ℤ) := by
  rw [sumP_bI_card, ← Nat.card_Icc a b]
  exact_mod_cast Finset.card_filter_le _ _

theorem sumP_bI_nonneg (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : 0 ≤ sumP (fun q => bI (P q)) a b :=
  sumP_nonneg (fun q _ => bI_nonneg _)

/-- the sum of 0/1 values is 0 exactly when the predicate holds nowhere -/
theorem sumP_bI_zero (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    sumP (fun q => bI (P q)) a b = 0 ↔ ∀ q ∈ Icc a b, ¬ P q := by
  rw [sumP_bI_card]
  constructor
  · intro h q hq hp
    have h0 : ((Icc a b).filter P).card = 0 := by exact_mod_cast h
    rw [Finset.card_eq_zero] at h0
    have : q ∈ (Icc a b).filter P := Finset.mem_filter.2 ⟨hq, hp⟩
    rw [h0] at this
    simp at this
  · intro h
    have h0 : (Icc a b).filter P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      rw [Finset.mem_filter] at hq
      exact h q hq.1 hq.2
    rw [h0]
    simp

/-- the sum of 0/1 values is the number of places exactly when the predicate holds everywhere -/
theorem sumP_bI_all (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    sumP (fun q => bI (P q)) a b = ((b + 1 - a : ℕ) : ℤ) ↔ ∀ q ∈ Icc a b, P q := by
  rw [sumP_bI_card, ← Nat.card_Icc a b]
  constructor
  · intro h
    have h' : ((Icc a b).filter P).card = (Icc a b).card := by exact_mod_cast h
    exact Finset.filter_card_eq h'
  · intro h
    rw [Finset.filter_true_of_mem h]

/-- the sum of 0/1 values with at most one place where the predicate holds -/
theorem sumP_bI_unique (P : ℕ → Prop) [DecidablePred P] (a b : ℕ)
    (hu : ∀ q ∈ Icc a b, ∀ q' ∈ Icc a b, P q → P q' → q = q') :
    sumP (fun q => bI (P q)) a b = bI (∃ q ∈ Icc a b, P q) := by
  rw [sumP_bI_card]
  by_cases h : ∃ q ∈ Icc a b, P q
  · obtain ⟨q, hq, hp⟩ := h
    have hs : (Icc a b).filter P = {q} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hpx⟩
        exact hu x hx q hq hpx hp
      · rintro rfl
        exact ⟨hq, hp⟩
    rw [hs, Finset.card_singleton, bI_pos ⟨q, hq, hp⟩]
    norm_num
  · have hs : (Icc a b).filter P = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [Finset.mem_filter] at hx
      exact h ⟨x, hx.1, hx.2⟩
    rw [hs, bI_neg h]
    simp

/-- a sum of terms each 0 or 1 where at most one place has the value 1 -/
theorem sumP_unique_of (f : ℕ → ℤ) (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hf : ∀ q ∈ Icc a b, f q = bI (P q))
    (hu : ∀ q ∈ Icc a b, ∀ q' ∈ Icc a b, P q → P q' → q = q') :
    sumP f a b = bI (∃ q ∈ Icc a b, P q) := by
  rw [sumP_congr hf]
  exact sumP_bI_unique P a b hu

/-- a count of places as a sum -/
theorem sumP_count_of (f : ℕ → ℤ) (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) (hf : ∀ q ∈ Icc a b, f q = bI (P q)) :
    sumP f a b = (((Icc a b).filter P).card : ℤ) := by
  rw [sumP_congr hf]
  exact sumP_bI_card P a b

theorem mem_Icc' {a b q : ℕ} : q ∈ Icc a b ↔ a ≤ q ∧ q ≤ b := Finset.mem_Icc

theorem ite_bI_le (c : Prop) [Decidable c] (P Q : Prop) [Decidable P] [Decidable Q] :
    (if c then bI P else bI Q) ≤ 1 := by
  split_ifs
  · exact bI_le_one _
  · exact bI_le_one _

theorem ite_bI_nonneg (c : Prop) [Decidable c] (P Q : Prop) [Decidable P] [Decidable Q] :
    0 ≤ (if c then bI P else bI Q) := by
  split_ifs
  · exact bI_nonneg _
  · exact bI_nonneg _

end TM.Parse.Sem
