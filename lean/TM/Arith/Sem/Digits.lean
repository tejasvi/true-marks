/-
TM.Arith.Sem.Digits: what the BCD codes of a number mean, in whole numbers: no network, no data (DESIGN_ARITH.md
sections 3 to 5; part of lemma G's semantic chain).
* `dig n j`, `dbit n j k`: digit j of n (weight 10^j) and bit k of that digit as 0 or 1 (the interface's `bcd`).
* `digit_bits`, `decimal9`, `bval_dig9`: a digit is the weighted sum of its four bits; a number below 10^9 is the weighted
  sum of its nine digits.
* `resid_dvd`: a weighted sum of the bits whose weights are congruent to 2^k 10^j modulo m is congruent to the number.
* `tl_digits`: the length count of layer 13 (the places j = 1..8 at which some digit at j or above is not 0) is tl.
* `zero_digits`: the digit sum is 0 exactly when the number is 0.
* `lt_groups`, `eq_groups`, `lt_sum`: comparison by the five two-digit groups, most significant first, and the order flag
  as the layers add it up.
-/
import TM.Arith.Numbers

open Finset

namespace TM.Arith.Sem

open TM.Arith

/-! ### Digits and bits -/

/-- digit j (weight 10^j) of n -/
def dig (n j : ℕ) : ℕ := n / 10 ^ j % 10

/-- bit k of digit j of n, as 0 or 1 -/
def dbit (n j k : ℕ) : ℕ := if (dig n j).testBit k then 1 else 0

theorem dig_lt (n j : ℕ) : dig n j < 10 := Nat.mod_lt _ (by norm_num)

theorem dbit_le (n j k : ℕ) : dbit n j k ≤ 1 := by
  unfold dbit; split_ifs <;> omega

/-- the four bits of a number below 16 give the number -/
theorem bits4 : ∀ d : ℕ, d < 16 →
    (if d.testBit 0 then 1 else 0) + 2 * (if d.testBit 1 then 1 else 0) + 4 * (if d.testBit 2 then 1 else 0) +
      8 * (if d.testBit 3 then 1 else 0) = d := by
  decide

/-- **a digit is the weighted sum of its four bits** -/
theorem digit_bits (n j : ℕ) : ∑ k ∈ range 4, 2 ^ k * dbit n j k = dig n j := by
  have h := bits4 (dig n j) (lt_trans (dig_lt n j) (by norm_num))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dbit, zero_add, pow_zero, one_mul, pow_one]
  rw [show (2:ℕ) ^ 2 = 4 by norm_num, show (2:ℕ) ^ 3 = 8 by norm_num]
  exact h

theorem digit_bits_int (n j : ℕ) : ∑ k ∈ range 4, (2 : ℤ) ^ k * (dbit n j k : ℤ) = (dig n j : ℤ) := by
  exact_mod_cast digit_bits n j

/-- **a number below 10^9 is the weighted sum of its nine digits** -/
theorem decimal9 (n : ℕ) (h : n < 10 ^ 9) : ∑ j ∈ range 9, 10 ^ j * dig n j = n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, dig]
  norm_num at h ⊢
  omega

/-- the same, as the value of the digit sequence -/
theorem bval_dig9 (n : ℕ) (h : n < 10 ^ 9) : bval 10 (dig n) 9 = n := by
  simp only [bval, dig]
  norm_num at h ⊢
  omega

/-- above the ninth place every digit of a number below 10^9 is 0 -/
theorem dig_high {n : ℕ} (h : n < 10 ^ 9) {j : ℕ} (hj : 9 ≤ j) : dig n j = 0 := by
  unfold dig
  have : n < 10 ^ j := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj)
  rw [Nat.div_eq_of_lt this]

/-! ### Residues -/

/-- **residues from the bits**: if every weight c j k is congruent to 2^k 10^j modulo m, the weighted sum of the bits of a
number below 10^9 is congruent to the number -/
theorem resid_dvd (m : ℤ) (c : ℕ → ℕ → ℤ) {n : ℕ} (hn : n < 10 ^ 9)
    (hc : ∀ j < 9, ∀ k < 4, m ∣ c j k - 2 ^ k * 10 ^ j) :
    m ∣ (∑ j ∈ range 9, ∑ k ∈ range 4, (dbit n j k : ℤ) * c j k) - n := by
  have h := bits_modEq m c (dbit n) hc
  have e : ∑ j ∈ range 9, (10 : ℤ) ^ j * ∑ k ∈ range 4, (2 : ℤ) ^ k * (dbit n j k : ℤ) = (n : ℤ) := by
    simp only [digit_bits_int]
    exact_mod_cast decimal9 n hn
  rwa [e] at h

/-! ### The length count -/

/-- **the length count of layer 13**: the number of places j = 1..8 at which the digits at j and above do not add up to 0
is tl (the number of digits minus one) -/
theorem tl_digits {n : ℕ} (hn : n < 10 ^ 9) :
    (tl n : ℤ) = ∑ j ∈ range 8, min (∑ i ∈ Ico (j + 1) 9, (dig n i : ℤ)) 1 := by
  rw [tl_eq_count hn]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj8 : j < 8 := Finset.mem_range.mp hj
  have key := dval_ge_pow_iff (d := dig n) (fun i => dig_lt n i) (j := j + 1) (by omega)
  rw [bval_dig9 n hn] at key
  have hnn : ∀ i ∈ Ico (j + 1) 9, (0 : ℤ) ≤ (dig n i : ℤ) := fun i _ => by positivity
  by_cases hge : 10 ^ (j + 1) ≤ n
  · rw [ite_eq_left hge]
    obtain ⟨i, hi1, hi2, hi3⟩ := key.mp hge
    have hmem : i ∈ Ico (j + 1) 9 := Finset.mem_Ico.mpr ⟨hi1, hi2⟩
    have h1 : (dig n i : ℤ) ≤ ∑ i ∈ Ico (j + 1) 9, (dig n i : ℤ) := Finset.single_le_sum hnn hmem
    have h2 : (1 : ℤ) ≤ (dig n i : ℤ) := by exact_mod_cast hi3
    rw [min_eq_right (by linarith)]
  · rw [ite_eq_right hge]
    have h0 : ∀ i ∈ Ico (j + 1) 9, (dig n i : ℤ) = 0 := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
      have : ¬ 1 ≤ dig n i := fun h' => hge (key.mpr ⟨i, hi1, hi2, h'⟩)
      have : dig n i = 0 := by omega
      rw [this]; rfl
    rw [Finset.sum_eq_zero h0]
    rfl

/-! ### Zero -/

/-- **zero from the digit sum** -/
theorem zero_digits {n : ℕ} (hn : n < 10 ^ 9) : (∑ i ∈ range 9, (dig n i : ℤ)) = 0 ↔ n = 0 := by
  have key := dval_eq_zero_iff (d := dig n)
  rw [bval_dig9 n hn] at key
  rw [key]
  have hnn : ∀ i ∈ range 9, (0 : ℤ) ≤ (dig n i : ℤ) := fun i _ => by positivity
  constructor
  · intro h i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_range.mpr hi)
    exact_mod_cast this
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]
    rfl

/-! ### Order by two-digit groups -/

theorem grp_dig_lt (n g : ℕ) : grp (dig n) g < 100 := grp_lt (fun j => dig_lt n j) g

/-- the five two-digit groups of a number below 10^9 give the number -/
theorem bval_grp {n : ℕ} (hn : n < 10 ^ 9) : bval 100 (grp (dig n)) 5 = n := by
  rw [← dval_eq_bval_grp (dig n) (dig_high hn (le_refl 9))]
  exact bval_dig9 n hn

/-- the condition of group g of the order flag: X's group g is smaller, every higher group (below 5) equal -/
def ltAt (X Y g : ℕ) : Prop :=
  grp (dig X) g < grp (dig Y) g ∧ ∀ g' < 5, g < g' → grp (dig X) g' = grp (dig Y) g'

instance (X Y g : ℕ) : Decidable (ltAt X Y g) := by unfold ltAt; infer_instance

/-- **comparison by the groups**: X < Y exactly when at the most significant group where they differ X's group is smaller -/
theorem lt_groups {X Y : ℕ} (hX : X < 10 ^ 9) (hY : Y < 10 ^ 9) : X < Y ↔ ∃ g < 5, ltAt X Y g := by
  have h := bval_lt_iff (b := 100) (d := grp (dig X)) (e := grp (dig Y)) (grp_dig_lt X) (grp_dig_lt Y) 5
  rw [bval_grp hX, bval_grp hY] at h
  rw [h]
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨g, hg, h1, fun g' hg' hgg => h2 g' hgg hg'⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨g, hg, h1, fun g' hgg hg' => h2 g' hg' hgg⟩

/-- **equality by the groups** -/
theorem eq_groups {X Y : ℕ} (hX : X < 10 ^ 9) (hY : Y < 10 ^ 9) :
    X = Y ↔ ∀ g < 5, grp (dig X) g = grp (dig Y) g := by
  have h := bval_eq_iff (b := 100) (d := grp (dig X)) (e := grp (dig Y)) (grp_dig_lt X) (grp_dig_lt Y) 5
  rwa [bval_grp hX, bval_grp hY] at h

/-- at most one group meets the condition -/
theorem ltAt_unique {X Y g1 g2 : ℕ} (h1 : ltAt X Y g1) (h2 : ltAt X Y g2) (hg1 : g1 < 5) (hg2 : g2 < 5) : g1 = g2 := by
  rcases lt_trichotomy g1 g2 with h | h | h
  · have := h1.2 g2 hg2 h
    have := h2.1
    omega
  · exact h
  · have := h2.2 g1 hg1 h
    have := h1.1
    omega

/-- **the order flag as the layers add it up**: the sum over the groups of their conditions is [X < Y] -/
theorem lt_sum {X Y : ℕ} (hX : X < 10 ^ 9) (hY : Y < 10 ^ 9) :
    (∑ g ∈ range 5, if ltAt X Y g then (1 : ℤ) else 0) = if X < Y then 1 else 0 := by
  by_cases hlt : X < Y
  · rw [ite_eq_left hlt]
    obtain ⟨g0, hg0, hc⟩ := (lt_groups hX hY).mp hlt
    rw [Finset.sum_eq_single g0]
    · rw [ite_eq_left hc]
    · intro g hg hne
      rw [ite_eq_right]
      intro h'
      exact hne (ltAt_unique h' hc (Finset.mem_range.mp hg) hg0)
    · intro h'
      exact absurd (Finset.mem_range.mpr hg0) h'
  · rw [ite_eq_right hlt]
    apply Finset.sum_eq_zero
    intro g hg
    rw [ite_eq_right]
    intro h'
    exact hlt ((lt_groups hX hY).mpr ⟨g, Finset.mem_range.mp hg, h'⟩)

end TM.Arith.Sem
