/-
TM.Arith.Sem.Test.DigitsTest: the number facts of lemma G's semantic chain on concrete numbers (TM.Arith.Sem.Digits, Arith,
Fields).  The `example`s are checked by the kernel; each `#eval expect` stops the compilation with an error if a value differs.
-/
import TM.Arith.Sem.Fields

namespace TM.Arith.Sem.Test

open TM TM.Arith TM.Arith.Sem

def expectZ (name : String) (got want : ℤ) : IO Unit := do
  if got == want then IO.println s!"{name}: ok, {got}"
  else throw (IO.userError s!"{name}: FAILED, got {got}, want {want}")

/-! ### Kernel checks -/

example : dig 260972 2 = 9 := by decide
example : (∑ k ∈ Finset.range 4, 2 ^ k * dbit 260972 2 k) = dig 260972 2 := digit_bits 260972 2
example : ∑ j ∈ Finset.range 9, 10 ^ j * dig 260972 j = 260972 := decimal9 260972 (by norm_num)
example : balZ 29 30 = 1 := by decide
example : balZ 29 15 = -14 := by decide
example : balZ 27 (-1) = -1 := by decide
example : (29 : ℤ) ∣ balZ 29 (57 * 3) - 57 * 3 := by decide
example : grp (dig 987654321) 0 = 21 := by decide
example : grp (dig 987654321) 4 = 9 := by decide
example : ltAt 123456789 123456799 0 := by decide
example : ¬ ltAt 123456789 123456799 1 := by decide

/-- the order flag as the layers add it up, on a pair that differs only in the lowest group -/
example : (∑ g ∈ Finset.range 5, if ltAt 123456789 123456799 g then (1 : ℤ) else 0) = 1 := by
  rw [lt_sum (by norm_num) (by norm_num)]; decide

/-- the length count: 100000 has six digits, t = 5 -/
example : (tl 100000 : ℤ) = 5 := by
  rw [tl_digits (by norm_num)]; decide

/-- zero from the digit sum -/
example : (∑ i ∈ Finset.range 9, (dig 0 i : ℤ)) = 0 := (zero_digits (by norm_num)).mpr rfl

/-! ### Computed values -/

#eval expectZ "balZ 29 of 10^9 - 1" (balZ 29 999999999) (let r := (999999999 : ℤ) % 29; if r > 14 then r - 29 else r)
#eval expectZ "balZ 11 of -12" (balZ 11 (-12)) (-1)
#eval expectZ "digit 8 of 987654321" (dig 987654321 8) 9

end TM.Arith.Sem.Test
