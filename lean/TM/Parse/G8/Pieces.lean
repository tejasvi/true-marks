/-
TM.Parse.G8.Pieces: a list of table rows checked by VC.TB.gateAllFrom in pieces of m rows (piece i is (L.drop (m i)).take m, with
the first row number b + m i), so that each kernel check holds only a few rows (the name gates of layers 8 and 9 need about 1 GB of
kernel memory per row).
-/
import VC.TemplateBGateChk

namespace TM.Parse.G8

open VC.TB

theorem gaf_split (n : Nat) (sets : List (List Nat × List GSpec)) (skip : List Nat) (b m : Nat) (L : List Nat) :
    gateAllFrom n sets skip b L =
      (gateAllFrom n sets skip b (L.take m) && gateAllFrom n sets skip (b + (L.take m).length) (L.drop m)) := by
  have h := gateAllFrom_append n sets skip (L.take m) (L.drop m) b
  rw [List.take_append_drop] at h
  exact h

/-- **a list of rows checked in pieces of m rows** -/
theorem gaf_pieces (n : Nat) (sets : List (List Nat × List GSpec)) (skip : List Nat) (m : Nat) :
    ∀ (k b : Nat) (L : List Nat), L.length ≤ m * k →
      (∀ i < k, gateAllFrom n sets skip (b + m * i) ((L.drop (m * i)).take m) = true) →
      gateAllFrom n sets skip b L = true
  | 0, b, L, hl, _ => by
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst h0
    rfl
  | k + 1, b, L, hl, h => by
    rw [gaf_split n sets skip b m L]
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero] at h0
    rw [h0, Bool.true_and]
    by_cases hL : m ≤ L.length
    · have hlen : (L.take m).length = m := by simp only [List.length_take]; omega
      rw [hlen]
      have hl' : (L.drop m).length ≤ m * k := by
        simp only [List.length_drop]
        rw [Nat.mul_succ] at hl
        omega
      refine gaf_pieces n sets skip m k (b + m) (L.drop m) hl' ?_
      intro i hi
      have h1 := h (i + 1) (by omega)
      rw [List.drop_drop, show b + m + m * i = b + m * (i + 1) by rw [Nat.mul_succ]; omega,
        show m + m * i = m * (i + 1) by rw [Nat.mul_succ]; omega]
      exact h1
    · have hd : L.drop m = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd]
      rfl

/-- one more row of a list: the check of L.drop i from that of its first row and that of L.drop (i + 1) -/
theorem gaf_step (n : Nat) (sets : List (List Nat × List GSpec)) (skip : List Nat) (b : Nat) (L : List Nat) (i : Nat)
    (h1 : gateAllFrom n sets skip (b + i) ((L.drop i).take 1) = true)
    (h2 : gateAllFrom n sets skip (b + (i + 1)) (L.drop (i + 1)) = true) :
    gateAllFrom n sets skip (b + i) (L.drop i) = true := by
  rw [gaf_split n sets skip (b + i) 1 (L.drop i), h1, Bool.true_and]
  have e : (L.drop i).drop 1 = L.drop (i + 1) := by rw [List.drop_drop]
  rw [e]
  by_cases hL : L.drop i = []
  · have h0 : L.drop (i + 1) = [] := by rw [← e, hL]; rfl
    rw [h0]
    rfl
  · have hlen : ((L.drop i).take 1).length = 1 := by
      cases h : L.drop i with
      | nil => exact absurd h hL
      | cons a as => rfl
    rw [hlen, show b + i + 1 = b + (i + 1) by omega]
    exact h2

end TM.Parse.G8
