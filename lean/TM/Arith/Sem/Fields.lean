/-
TM.Arith.Sem.Fields: what the codes of a field (the BCD bits of a slot, of V1 or of V2) give, when they hold a number below
10^9 (part of lemma G's semantic chain).
* `dgt col z j`: digit j as its four bit codes give it; `dgtN` the same for j : ℕ (0 above the ninth digit).
* `fval col z`: the value of the nine digits; `grpz col z g`: the two-digit group g; `tlz col z`: the length count of layer 13;
  `digsum col z`: the digit sum.
* For codes holding n (`BCDOf col n z`, n below 10^9): `dgt_of_bcd`, `fval_of_bcd` (= n), `grpz_of_bcd` (= grp (dig n) g),
  `tlz_of_bcd` (= tl n), `digsum_zero_iff` (= 0 exactly when n = 0), `balZ_fval` (the balanced residue of n).
-/
import TM.Arith.Sem.Verdict
import TM.Arith.Sem.Arith

open Finset

namespace TM.Arith.Sem

/-- digit j of a field as its four bit codes give it -/
def dgt (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) (j : Fin 9) : ℤ :=
  z (col j 0) + 2 * z (col j 1) + 4 * z (col j 2) + 8 * z (col j 3)

/-- the same for j : ℕ, 0 above the ninth digit -/
def dgtN (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) (j : ℕ) : ℤ := if h : j < 9 then dgt col z ⟨j, h⟩ else 0

/-- the value of the nine digits of a field -/
def fval (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) : ℤ := ∑ j ∈ range 9, (10 : ℤ) ^ j * dgtN col z j

/-- the two-digit group g (g = 4: the ninth digit alone) -/
def grpz (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) (g : ℕ) : ℤ := dgtN col z (2 * g) + 10 * dgtN col z (2 * g + 1)

/-- the length count of layer 13: the places j = 1..8 where the digits at j and above do not add up to 0 -/
def tlz (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) : ℤ := ∑ j ∈ range 8, min (∑ i ∈ Ico (j + 1) 9, dgtN col z i) 1

/-- the digit sum -/
def digsum (col : Fin 9 → Fin 4 → ℕ) (z : ℕ → ℤ) : ℤ := ∑ i ∈ range 9, dgtN col z i

section bcd
variable {col : Fin 9 → Fin 4 → ℕ} {n : ℕ} {z : ℕ → ℤ}

/-- **a digit from its codes** -/
theorem dgt_of_bcd (h : BCDOf col n z) (j : Fin 9) : dgt col z j = (dig n j.val : ℤ) := by
  have hb := digit_bits_int n j.val
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one] at hb
  unfold dgt
  rw [h j 0, h j 1, h j 2, h j 3, zb_bcd, zb_bcd, zb_bcd, zb_bcd]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e0, e1, e2, e3]
  rw [← hb]
  norm_num

theorem dgtN_of_bcd (h : BCDOf col n z) {j : ℕ} (hj : j < 9) : dgtN col z j = (dig n j : ℤ) := by
  unfold dgtN
  rw [dite_eq_left hj, dgt_of_bcd h]

theorem dgtN_high (z : ℕ → ℤ) {j : ℕ} (hj : 9 ≤ j) : dgtN col z j = 0 := by
  unfold dgtN
  rw [dite_eq_right (by omega)]

/-- **the value from the codes** -/
theorem fval_of_bcd (h : BCDOf col n z) (hn : n < 10 ^ 9) : fval col z = (n : ℤ) := by
  unfold fval
  rw [Finset.sum_congr rfl (fun j hj => by rw [dgtN_of_bcd h (Finset.mem_range.mp hj)])]
  have := decimal9 n hn
  exact_mod_cast this

/-- the balanced residue of the value from the codes -/
theorem balZ_fval (h : BCDOf col n z) (hn : n < 10 ^ 9) (m : ℕ) : balZ m (fval col z) = balZ m (n : ℤ) := by
  rw [fval_of_bcd h hn]

/-- **a group from the codes** -/
theorem grpz_of_bcd (h : BCDOf col n z) (hn : n < 10 ^ 9) {g : ℕ} (hg : g < 5) :
    grpz col z g = (grp (dig n) g : ℤ) := by
  unfold grpz grp
  push_cast
  rw [dgtN_of_bcd h (by omega : 2 * g < 9)]
  by_cases hg4 : 2 * g + 1 < 9
  · rw [dgtN_of_bcd h hg4]
  · rw [dgtN_high z (by omega : 9 ≤ 2 * g + 1), dig_high hn (j := 2 * g + 1) (by omega)]
    simp

/-- **the length count from the codes** -/
theorem tlz_of_bcd (h : BCDOf col n z) (hn : n < 10 ^ 9) : tlz col z = (tl n : ℤ) := by
  rw [tl_digits hn]
  unfold tlz
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact dgtN_of_bcd h (Finset.mem_Ico.mp hi).2

/-- **zero from the codes** -/
theorem digsum_zero_iff (h : BCDOf col n z) (hn : n < 10 ^ 9) : digsum col z = 0 ↔ n = 0 := by
  rw [← zero_digits hn]
  unfold digsum
  rw [Finset.sum_congr rfl (fun i hi => dgtN_of_bcd h (Finset.mem_range.mp hi))]

end bcd

end TM.Arith.Sem
