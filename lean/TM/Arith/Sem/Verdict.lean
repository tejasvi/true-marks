/-
TM.Arith.Sem.Verdict: verdict1 form by form, and the flags of layer 15 read on the codes of a held line (part of lemma G's
semantic chain).
* `freshB`, `namesB`, `sumZL`: verdict1's fresh, names and signed sum, with `slotVal` for its val.
* `verdict1_given` .. `verdict1_equal`: verdict1 of a held line, one form at a time.
* `fresh_code`, `names_code`: the found flag of slot 0 and the names condition of layer 15 on the codes of a held line.
* `BCDOf`: the codes of a field hold the BCD bits of a number; `bcdOf_slot`, `bcdOf_v1`, `bcdOf_v2`.
-/
import TM.Arith.Sem.Codes

open TM.System1

namespace TM.Arith.Sem

/-! ### verdict1, form by form -/

/-- fresh: the first NAME has no record -/
def freshB (lk : Fin 14 → Option ℕ) : Bool := (lk 0).isNone

/-- names: every name slot after the first has a record -/
def namesB (L : Line Nm) (lk : Fin 14 → Option ℕ) : Bool :=
  (List.finRange 14).all fun s => decide (s.val = 0) || (match lineSlot L s with | some (.name _) => (lk s).isSome | _ => true)

/-- the signed sum of the parts (slots 1 to 13), in the integers -/
def sumZL (L : Line Nm) (lk : Fin 14 → Option ℕ) : ℤ :=
  ((List.finRange 14).filter fun s => decide (1 ≤ s.val)).foldl
    (fun z s => if lineMinus L s then z - (slotVal L lk s : ℤ) else z + (slotVal L lk s : ℤ)) 0

section forms
variable (lk : Fin 14 → Option ℕ)

theorem verdict1_given (x : Nm) (v : ℕ) : verdict1 (some (.given x v)) lk = if freshB lk then .given else .no := rfl

theorem verdict1_product (x : Nm) (a b : Operand Nm) (v : ℕ) : verdict1 (some (.product x a b v)) lk =
    if freshB lk && namesB (.product x a b v) lk &&
      decide (slotVal (.product x a b v) lk 1 * slotVal (.product x a b v) lk 2 = v) then .yes else .no := rfl

theorem verdict1_exactDiv (x : Nm) (a b : Operand Nm) (v : ℕ) : verdict1 (some (.exactDiv x a b v)) lk =
    if freshB lk && namesB (.exactDiv x a b v) lk && decide (slotVal (.exactDiv x a b v) lk 2 ≠ 0) &&
      decide (v * slotVal (.exactDiv x a b v) lk 2 = slotVal (.exactDiv x a b v) lk 1) then .yes else .no := rfl

theorem verdict1_divRem (x : Nm) (a b : Operand Nm) (q r : ℕ) : verdict1 (some (.divRem x a b q r)) lk =
    if freshB lk && namesB (.divRem x a b q r) lk && decide (r < slotVal (.divRem x a b q r) lk 2) &&
      decide (slotVal (.divRem x a b q r) lk 1 = q * slotVal (.divRem x a b q r) lk 2 + r) then .yes else .no := rfl

theorem verdict1_remDiv (x : Nm) (a b : Operand Nm) (r q : ℕ) : verdict1 (some (.remDiv x a b r q)) lk =
    if freshB lk && namesB (.remDiv x a b r q) lk && decide (r < slotVal (.remDiv x a b r q) lk 2) &&
      decide (slotVal (.remDiv x a b r q) lk 1 = q * slotVal (.remDiv x a b r q) lk 2 + r) then .yes else .no := rfl

theorem verdict1_sum (x : Nm) (p : Operand Nm) (more : List (Sign × Operand Nm)) (v : ℕ) :
    verdict1 (some (.sum x p more v)) lk =
      if freshB lk && namesB (.sum x p more v) lk && decide (sumZL (.sum x p more v) lk = (v : ℤ)) then .yes else .no := rfl

theorem verdict1_less (x : Nm) (a : Operand Nm) : verdict1 (some (.less x a)) lk =
    if !freshB lk && namesB (.less x a) lk && decide (slotVal (.less x a) lk 0 < slotVal (.less x a) lk 1)
    then .yes else .no := rfl

theorem verdict1_greater (x : Nm) (a : Operand Nm) : verdict1 (some (.greater x a)) lk =
    if !freshB lk && namesB (.greater x a) lk && decide (slotVal (.greater x a) lk 1 < slotVal (.greater x a) lk 0)
    then .yes else .no := rfl

theorem verdict1_equal (x y : Nm) : verdict1 (some (.equal x y)) lk =
    if !freshB lk && namesB (.equal x y) lk && decide (slotVal (.equal x y) lk 0 = slotVal (.equal x y) lk 1)
    then .yes else .no := rfl

end forms

theorem verdict1_none (lk : Fin 14 → Option ℕ) : verdict1 none lk = .no := rfl

/-! ### The flags of layer 15 on the codes of a held line -/

/-- slot 0 holds the first NAME -/
theorem isName_zero (L : Line Nm) : isName L 0 = true := by
  simp [isName, lineSlot]

/-- the found flag of slot 0 is 1 exactly when the line is not fresh -/
theorem isFound_zero (L : Line Nm) (lk : Fin 14 → Option ℕ) : isFound L lk 0 = (lk 0).isSome := by
  unfold isFound
  rw [show lineSlot L 0 = some (.name (lineX L)) by simp [lineSlot]]

theorem found_zero (L : Line Nm) (lk : Fin 14 → Option ℕ) : zb (isFound L lk 0) = if freshB lk then 0 else 1 := by
  rw [isFound_zero]
  rcases h : lk 0 with _ | v
  · simp [freshB, h]
  · simp [freshB, h]

/-- a name slot without its record: name flag minus found flag -/
theorem name_sub_found (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) :
    zb (isName L s) - zb (isFound L lk s) =
      if (match lineSlot L s with | some (.name _) => (lk s).isSome | _ => true) then 0 else 1 := by
  simp only [isName, isFound]
  rcases lineSlot L s with _ | ⟨n | k⟩
  · simp
  · cases lk s <;> simp
  · simp

/-- **the names condition on the codes**: no later name slot lacks its record exactly when every term name - found is 0 -/
theorem names_code (L : Line Nm) (lk : Fin 14 → Option ℕ) :
    namesB L lk = true ↔ ∀ s : Fin 14, s.val ≠ 0 → zb (isName L s) - zb (isFound L lk s) = 0 := by
  unfold namesB
  rw [List.all_eq_true]
  constructor
  · intro h s hs
    have := h s (List.mem_finRange s)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h0 | h1
    · exact absurd h0 hs
    · rw [name_sub_found, ite_eq_left h1]
  · intro h s _
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hs : s.val = 0
    · left; exact hs
    · right
      have := h s hs
      rw [name_sub_found] at this
      by_contra hc
      rw [ite_eq_right hc] at this
      exact absurd this (by norm_num)

/-- every term name - found is 0 or 1 -/
theorem name_sub_found_01 (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) :
    zb (isName L s) - zb (isFound L lk s) = 0 ∨ zb (isName L s) - zb (isFound L lk s) = 1 := by
  rw [name_sub_found]
  split_ifs <;> simp

/-! ### The codes of a number -/

/-- the columns col hold the BCD bits of n -/
def BCDOf (col : Fin 9 → Fin 4 → ℕ) (n : ℕ) (z : ℕ → ℤ) : Prop := ∀ j k, z (col j k) = zb (bcd n j k)

theorem bcdOf_slot {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (h : ZHeld L lk z) (s : Fin 14) :
    BCDOf (cBit s) (slotVal L lk s) z := h.bit s

theorem bcdOf_v1 {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (h : ZHeld L lk z) : BCDOf cV1 (lineV1 L) z := h.v1

theorem bcdOf_v2 {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (h : ZHeld L lk z) : BCDOf cV2 (lineV2 L) z := h.v2

/-- a code bit is the digit's bit -/
theorem zb_bcd (n : ℕ) (j : Fin 9) (k : Fin 4) : zb (bcd n j k) = (dbit n j.val k.val : ℤ) := by
  unfold zb bcd dbit dig
  split_ifs <;> simp

end TM.Arith.Sem
