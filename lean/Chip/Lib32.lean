/-
Chip.Lib32: what a library that computes in 32 bits does.  The main proof uses rules about sums, norms, writes and reads; they are proven from what stands in this file, and only this is assumed.
All numbers are rational.  Each operation is described twice: first what it does where the true value lies in the range of the formats (`Op32`, `Ieee32`, `round8`), then with the limits of the formats (`Lim`, `Round16`), which
is the same inside the range, and says almost nothing outside.  That the numbers stay inside is no assumption: it is proven together with the run.
-/
import Chip.FloatHead
import Chip.ArithModel

open scoped BigOperators

namespace Chip

/-! ### one operation -/

/-- a number with at most 24 significant bits: what a 32-bit float can hold -/
def Bits24 (x : ℚ) : Prop := ∃ z e : ℤ, |z| ≤ 2 ^ 24 ∧ x = z * (2 : ℚ) ^ e

/-- **One rounding in 32 bits.**  Where the true value is `x` the machine gets `y`: the true value itself if it has at most 24 significant bits, and otherwise a number that is off by at most one part in `2 ^ 23`.
Rounding to the nearest number does this (with half of the error), and so do cutting off and rounding to odd, which some matrix units and dot-product instructions use.  `y` need not have 24 bits: inside such a unit a partial sum
can keep a few more. -/
structure Op32 (x y : ℚ) : Prop where
  exact : Bits24 x → y = x
  close : |y - x| ≤ |x| / 2 ^ 23

/-- One operation in 32 bits that rounds to the nearest number: the error is at most one part in `2 ^ 24`. -/
structure Near32 (x y : ℚ) : Prop where
  bits : Bits24 y
  exact : Bits24 x → y = x
  close : |y - x| ≤ |x| / 2 ^ 24

theorem Near32.op {x y : ℚ} (h : Near32 x y) : Op32 x y :=
  ⟨h.exact, h.close.trans (by have := abs_nonneg x; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith)⟩

/-- **One operation on two numbers that are stored in 32 bits**: an addition, a product or a division.  The result is the 32-bit number that is nearest to the true value `x`; where two are equally near, it is the even one,
which has at most 23 significant bits.  This is what the standard IEEE 754 asks of these operations.  (Sums of many products, which special instructions may compute, are asked for less: `Sum32` with `Op32`.) -/
structure Ieee32 (x y : ℚ) : Prop where
  bits : Bits24 y
  near : ∀ z, Bits24 z → |y - x| ≤ |z - x|
  even : ∀ z, Bits24 z → |z - x| = |y - x| → z = y ∨ ∃ m e : ℤ, |m| ≤ 2 ^ 23 ∧ y = m * (2 : ℚ) ^ e

/-! ### the limits of the formats -/

/-- **The range of both formats**: 0, and every size from `2 ^ -126` to `2 ^ 127`.  These numbers they hold with all their digits. -/
def InRange (x : ℚ) : Prop := x = 0 ∨ 1 / 2 ^ 126 ≤ |x| ∧ |x| ≤ 2 ^ 127

/-- **One operation with the limits of the format.**  Where the true value `x` is in range, the machine does what `op` says.  Of a value below the range it makes some number that is as small: 0, or a number with fewer digits.
Of a value above the range nothing is said. -/
structure Lim (op : ℚ → ℚ → Prop) (x y : ℚ) : Prop where
  inside : InRange x → op x y
  below : |x| ≤ 1 / 2 ^ 126 → |y| ≤ 1 / 2 ^ 126

/-- **A finite number of the 32-bit format**: at most 24 significant bits, and below `2 ^ 128` in size; not infinite and not undefined. -/
def Finite32 (x : ℚ) : Prop := Bits24 x ∧ |x| < 2 ^ 128

/-- **Rounding a 32-bit number to 16 bits**, with the limits of the format: to the nearest number with eight significant bits, in the middle between two to the even one (`round8`), where the number is in range. -/
structure Round16 (x y : ℚ) : Prop where
  inside : InRange x → y = round8 x
  below : |x| ≤ 1 / 2 ^ 126 → |y| ≤ 1 / 2 ^ 126 ∧ ∃ z e : ℤ, |z| ≤ 2 ^ 8 ∧ y = z * (2 : ℚ) ^ e

/-! ### a sum -/

/-- **A sum in 32 bits, in any order.**  `s` is got from the terms `ts` by adding two partial sums at a time.  A term (a product) may be rounded before it is added (`prod`), and every addition of two numbers that are not 0 may be
rounded (`radd`) or not (`add`), as `op` says.  So the library may round after every addition, after every product, after two products at once (dot-product instructions), or only at the end (an adder that keeps more bits), and it
may add a block of products at once and cut the small ones off (matrix units: `Sum32.block` in Chip/LibBlock.lean).  What is left out is a library that rounds a partial sum to fewer than 32 bits. -/
inductive Sum32 (op : ℚ → ℚ → Prop) : List ℚ → ℚ → Prop
  | none : Sum32 op [] 0
  | one (t : ℚ) : Sum32 op [t] t
  | prod {t y : ℚ} : op t y → Sum32 op [t] y
  | add {a b : List ℚ} {x y : ℚ} : Sum32 op a x → Sum32 op b y → Sum32 op (a ++ b) (x + y)
  | radd {a b : List ℚ} {x y z : ℚ} : Sum32 op a x → Sum32 op b y → x ≠ 0 → y ≠ 0 → op (x + y) z → Sum32 op (a ++ b) z
  | order {a b : List ℚ} {x : ℚ} : a.Perm b → Sum32 op a x → Sum32 op b x

/-- A row of a matrix, a convolution, a single product or the sum with the stream, as a library computes it: a sum in 32 bits, rounded to 16 bits. -/
def LibRow (ts : List ℚ) (out : ℚ) : Prop := ∃ s, Sum32 (Lim Op32) ts s ∧ Round16 s out

/-! ### the functions -/

/-- **The functions of a library.**  `silu16`, `silu` and `sigm` are functions of one 16-bit number: `silu16` is the activation of a 16-bit tensor, which gives 16-bit numbers again, `silu` the one of the output gates, which are
brought to 32 bits before (`gate.to(torch.float32)`), and gives 32-bit numbers; `rsqrt`, `softplus` and `exp` of one 32-bit number.  Each line can be tested for every number it speaks about. -/
structure Lib where
  silu16 : ℚ → ℚ
  silu16_id : ∀ y, 128 ≤ y → silu16 y = y
  silu16_zero : ∀ y, y ≤ -128 ∨ y = 0 → silu16 y = 0
  silu : ℚ → ℚ
  silu_id : ∀ y, 128 ≤ y → silu y = y
  silu_zero : ∀ y, y ≤ -128 ∨ y = 0 → silu y = 0
  sigm : ℚ → ℚ
  sigm_one : ∀ y, 128 ≤ y → sigm y = 1
  sigm_zero : ∀ y, y ≤ -128 → sigm y = 0
  /-- the inverse square root -/
  rsqrt : ℚ → ℚ
  rsqrt_close : ∀ x, 1 / 2 ^ 20 ≤ x → 0 < rsqrt x ∧ |rsqrt x ^ 2 * x - 1| ≤ 1 / 2 ^ 20
  /-- the key that marks one row has the length 128 -/
  rsqrt_one : rsqrt 16384 = 1 / 128
  softplus : ℚ → ℚ
  exp : ℚ → ℚ
  /-- the values of these functions are 32-bit numbers -/
  bits : ∀ x, Bits24 (rsqrt x) ∧ Bits24 (softplus x) ∧ Bits24 (exp x)
  /-- two values that the decay uses are ordinary numbers of the format: the logarithm of 2, and about 128 -/
  plus_range : InRange (softplus 0) ∧ InRange (softplus 128)
  /-- decay number 0: everything stays -/
  decay_keep : softplus (-110) = 0 ∧ exp 0 = 1
  /-- decay number 110: a half -/
  decay_half : |exp (-softplus 0) - 1 / 2| ≤ 1 / 2 ^ 23
  /-- decay number 238: nothing stays -/
  decay_clear : exp (-softplus 128) = 0
  /-- the number by which queries are divided -/
  root : ℚ
  root_close : 0 < root ∧ |root ^ 2 / 128 - 1| ≤ 1 / 2 ^ 22

/-- the library's rounding and activations, in the form in which the rules speak of them -/
def Lib.arith (L : Lib) : Arith := { model with silu16 := L.silu16, silu16_id := L.silu16_id, silu16_zero := L.silu16_zero, silu := L.silu, silu_id := L.silu_id, silu_zero := L.silu_zero, sigm := L.sigm, sigm_one := L.sigm_one, sigm_zero := L.sigm_zero }

theorem Lib.arith_rb (L : Lib) : L.arith.rb = round8 := rfl

end Chip
