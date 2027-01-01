/-
Chip.LibOp: single operations in 32 bits that round to the nearest number, and in the middle between two to the even one (`Ieee32` in Chip.Lib32).  Such an operation exists for every true value; it is exact where the true
value has 24 bits, and right to one part in `2 ^ 24` elsewhere.
-/
import Chip.LibRange

open scoped BigOperators

namespace Chip

/-! ### numbers with 24 bits -/

theorem bits24_pow (e : ℤ) : Bits24 ((2 : ℚ) ^ e) := ⟨1, e, by norm_num, by simp⟩
theorem bits24_int {z : ℤ} (h : |z| ≤ 2 ^ 24) : Bits24 z := ⟨z, 0, h, by simp⟩
theorem Bits24.neg {x : ℚ} (h : Bits24 x) : Bits24 (-x) := by
  obtain ⟨z, e, h1, rfl⟩ := h
  exact ⟨-z, e, by rwa [abs_neg], by push_cast; ring⟩
/-- multiplying with a power of two keeps the 24 bits -/
theorem Bits24.scale {x : ℚ} (h : Bits24 x) (k : ℤ) : Bits24 ((2 : ℚ) ^ k * x) := by
  obtain ⟨z, e, h1, rfl⟩ := h
  exact ⟨z, k + e, h1, by rw [zpow_add₀ (by norm_num)]; ring⟩

/-- a number with at most `p` bits that is larger than `2 ^ e` is a whole multiple of `2 ^ (e - p + 1)` -/
theorem multiple_above {m j e : ℤ} {p : ℕ} (hm : |m| ≤ 2 ^ p) (h : (2 : ℚ) ^ e < |m * (2 : ℚ) ^ j|) : ∃ n : ℤ, (m : ℚ) * (2 : ℚ) ^ j = n * (2 : ℚ) ^ (e - p + 1) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have p0 : (0 : ℚ) < 2 ^ j := by positivity
  have a : |(m : ℚ)| ≤ (2 : ℚ) ^ (p : ℤ) := by rw [zpow_natCast]; exact_mod_cast hm
  rw [abs_mul, abs_of_pos p0] at h
  have b : (2 : ℚ) ^ e < (2 : ℚ) ^ ((p : ℤ) + j) := by
    rw [zpow_add₀ two]; exact h.trans_le (mul_le_mul_of_nonneg_right a p0.le)
  have c : e < p + j := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp b
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j = (e - p + 1) + n := ⟨(j - (e - p + 1)).toNat, by omega⟩
  refine ⟨m * 2 ^ n, ?_⟩
  rw [hn, zpow_add₀ two, zpow_natCast]; push_cast; ring

/-- next to a power of two there is no other number with 24 bits -/
theorem bits24_gap {z : ℚ} {k : ℤ} (hz : Bits24 z) (h1 : (2 : ℚ) ^ k - (2 : ℚ) ^ (k - 24) < z) (h2 : z < (2 : ℚ) ^ k + 2 * (2 : ℚ) ^ (k - 24)) : z = (2 : ℚ) ^ k := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (2 : ℚ) ^ (k - 24) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have e0 : (2 : ℚ) ^ k = 16777216 * u := by rw [hu, zpow_sub₀ two]; norm_num; ring
  have e1 : (2 : ℚ) ^ (k - 1) = 8388608 * u := by rw [hu, zpow_sub₀ two, zpow_sub₀ two]; norm_num; ring
  rw [← hu] at h1 h2
  rw [e0] at h1 h2 ⊢
  have zp : 0 < z := by linarith
  obtain ⟨m, j, hm, rfl⟩ := hz
  obtain ⟨n, hn⟩ := multiple_above (e := k - 1) (p := 24) hm (by rw [abs_of_pos zp, e1]; linarith)
  rw [show k - 1 - ((24 : ℕ) : ℤ) + 1 = k - 24 by push_cast; ring, ← hu] at hn
  rw [hn] at h1 h2 ⊢
  have n1 : (16777215 : ℤ) < n := by
    have : ((16777215 : ℤ) : ℚ) * u < n * u := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this u0.le
  have n2 : n < 16777218 := by
    have : (n : ℚ) * u < ((16777218 : ℤ) : ℚ) * u := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this u0.le
  rcases (show n = 16777216 ∨ n = 16777217 by omega) with rfl | rfl
  · push_cast; ring
  · exfalso
    obtain ⟨n', hn'⟩ := multiple_above (e := k) (p := 24) hm (by rw [hn, e0, abs_of_pos (by positivity)]; push_cast; linarith)
    rw [show k - ((24 : ℕ) : ℤ) + 1 = (k - 24) + 1 by push_cast; ring, zpow_add₀ two, ← hu, hn] at hn'
    have : ((16777217 : ℤ) : ℚ) = ((n' * 2 : ℤ) : ℚ) := by
      have h : ((16777217 : ℤ) : ℚ) * u = ((n' * 2 : ℤ) : ℚ) * u := by rw [hn']; push_cast; ring
      exact mul_right_cancel₀ (ne_of_gt u0) h
    have : (16777217 : ℤ) = n' * 2 := by exact_mod_cast this
    omega

/-! ### one operation: exact where it can be, close, and it exists -/

/-- the multiple of `2 ^ (e - 23)` that is nearest to a number between `2 ^ e` and `2 ^ (e + 1)` -/
theorem ieee32_pos {x : ℚ} {e : ℤ} (h1 : (2 : ℚ) ^ e ≤ x) (h2 : x < (2 : ℚ) ^ (e + 1)) :
    Ieee32 x (near (x / (2 : ℚ) ^ (e - 23)) * (2 : ℚ) ^ (e - 23)) ∧ |near (x / (2 : ℚ) ^ (e - 23)) * (2 : ℚ) ^ (e - 23) - x| ≤ (2 : ℚ) ^ (e - 23) / 2 := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (2 : ℚ) ^ (e - 23) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have e0 : (2 : ℚ) ^ e = 8388608 * u := by rw [hu, zpow_sub₀ two]; norm_num; ring
  have e1 : (2 : ℚ) ^ (e + 1) = 16777216 * u := by rw [zpow_add₀ two, e0]; norm_num; ring
  rw [← hu]
  rw [e0] at h1
  rw [e1] at h2
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = x / u := ⟨_, rfl⟩
  have xq : x = q * u := by rw [hq]; field_simp
  rw [← hq]
  have q1 : (8388608 : ℚ) ≤ q := by rw [hq, le_div_iff₀ u0]; exact h1
  have q2 : q ≤ 16777216 := by rw [hq, div_le_iff₀ u0]; exact h2.le
  obtain ⟨c1, c2⟩ := near_spec q
  have n1 : (8388608 : ℤ) ≤ near q := by have := near_mono (x := ((8388608 : ℤ) : ℚ)) (y := q) (by push_cast; exact q1); rwa [near_int] at this
  have n2 : near q ≤ 16777216 := by have := near_mono (x := q) (y := ((16777216 : ℤ) : ℚ)) (by push_cast; exact q2); rwa [near_int] at this
  have size : ∀ n : ℤ, |(n : ℚ) * u - x| = |q - n| * u := by
    intro n; rw [xq, ← sub_mul, abs_mul, abs_of_pos u0, abs_sub_comm]
  -- every whole number is at least as far
  have far : ∀ n : ℤ, |q - near q| ≤ |q - n| ∧ (|q - n| = |q - near q| → n = near q ∨ near q % 2 = 0) := by
    intro n
    by_cases hn : n = near q
    · subst hn; exact ⟨le_rfl, fun _ => Or.inl rfl⟩
    · have d : (1 : ℚ) ≤ |(n : ℚ) - near q| := by
        have : (1 : ℤ) ≤ |n - near q| := Int.one_le_abs (sub_ne_zero.mpr hn)
        exact_mod_cast this
      have t : |(n : ℚ) - near q| ≤ |q - near q| + |q - n| := by
        rw [show (n : ℚ) - near q = (q - near q) - (q - n) by ring]; exact abs_sub _ _
      refine ⟨by linarith, fun h => Or.inr (c2 (le_antisymm c1 (by rw [h] at t; linarith)))⟩
  -- a number with 24 bits is a multiple, or it lies below `2 ^ e`
  have reach : ∀ z, Bits24 z → ∃ n : ℤ, |(n : ℚ) * u - x| ≤ |z - x| ∧ (|z - x| = |(n : ℚ) * u - x| → z = n * u) := by
    intro z hz
    by_cases h : (2 : ℚ) ^ e < z
    · obtain ⟨m, j, hm, rfl⟩ := hz
      obtain ⟨n, hn⟩ := multiple_above (e := e) (p := 24) hm (by rw [abs_of_pos ((show (0 : ℚ) < 2 ^ e by positivity).trans h)]; exact h)
      rw [show e - ((24 : ℕ) : ℤ) + 1 = e - 23 by push_cast; ring, ← hu] at hn
      exact ⟨n, by rw [hn], fun _ => hn⟩
    · have h := not_lt.mp h
      rw [e0] at h
      refine ⟨8388608, ?_, ?_⟩
      · push_cast; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · push_cast; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; intro h'; linarith
  refine ⟨⟨⟨near q, e - 23, by rw [abs_of_nonneg (by omega)]; norm_num; exact n2, by rw [hu]⟩, ?_, ?_⟩, by rw [size]; nlinarith⟩
  · intro z hz
    obtain ⟨n, hn, _⟩ := reach z hz
    refine le_trans ?_ hn
    rw [size, size]; exact mul_le_mul_of_nonneg_right (far n).1 u0.le
  · intro z hz h
    obtain ⟨n, hn, hn'⟩ := reach z hz
    have le : |(near q : ℚ) * u - x| ≤ |(n : ℚ) * u - x| := by rw [size, size]; exact mul_le_mul_of_nonneg_right (far n).1 u0.le
    have eq : |(n : ℚ) * u - x| = |(near q : ℚ) * u - x| := le_antisymm (by rw [← h]; exact hn) le
    have zn := hn' (by rw [h, eq])
    rw [size, size] at eq
    rcases (far n).2 (mul_right_cancel₀ (ne_of_gt u0) eq) with h' | h'
    · left; rw [zn, h']
    · right
      obtain ⟨t, ht⟩ : ∃ t, near q = 2 * t := ⟨near q / 2, by omega⟩
      refine ⟨t, e - 22, by rw [abs_of_nonneg (by omega)]; norm_num; omega, ?_⟩
      rw [ht, show e - 22 = (e - 23) + 1 by ring, zpow_add₀ two, ← hu]; push_cast; ring

theorem Ieee32.neg {x y : ℚ} (h : Ieee32 x y) : Ieee32 (-x) (-y) := by
  have e : ∀ z w : ℚ, |z - -w| = |-z - w| := fun z w => by rw [← abs_neg]; congr 1; ring
  refine ⟨h.bits.neg, fun z hz => ?_, fun z hz hh => ?_⟩
  · rw [e, e, neg_neg]; exact h.near _ hz.neg
  · rw [e, e, neg_neg] at hh
    rcases h.even _ hz.neg hh with h' | ⟨m, j, hm, h'⟩
    · left; linarith
    · exact Or.inr ⟨-m, j, by rwa [abs_neg], by rw [h']; push_cast; ring⟩

/-- an operation takes a 32-bit number as it is -/
theorem Ieee32.exact {x y : ℚ} (h : Ieee32 x y) (hx : Bits24 x) : y = x := by
  have := h.near x hx
  rw [sub_self, abs_zero] at this
  linarith [abs_nonpos_iff.mp this]

theorem ieee32_self {x : ℚ} (hx : Bits24 x) : Ieee32 x x :=
  ⟨hx, fun z _ => by rw [sub_self, abs_zero]; exact abs_nonneg _, fun z _ h => Or.inl (by rw [sub_self, abs_zero, abs_eq_zero] at h; linarith)⟩

/-- **The operation exists, and it is right to one part in `2 ^ 24`.** -/
theorem ieee32_exists (x : ℚ) : ∃ y, Ieee32 x y ∧ |y - x| ≤ |x| / 2 ^ 24 := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have pos : ∀ x : ℚ, 0 < x → ∃ y, Ieee32 x y ∧ |y - x| ≤ |x| / 2 ^ 24 := by
    intro x hx
    obtain ⟨e, e1, e2⟩ := size_of hx
    obtain ⟨a, b⟩ := ieee32_pos e1 e2
    refine ⟨_, a, b.trans ?_⟩
    rw [abs_of_pos hx, zpow_sub₀ two]
    have : (2 : ℚ) ^ e / (2 : ℚ) ^ (23 : ℤ) / 2 = (2 : ℚ) ^ e / 2 ^ 24 := by norm_num; ring
    rw [this]; exact div_le_div_of_nonneg_right e1 (by norm_num)
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨y, a, b⟩ := pos (-x) (by linarith)
    refine ⟨-y, by simpa using a.neg, ?_⟩
    rw [show -y - x = -(y - -x) by ring, abs_neg, ← abs_neg x]; exact b
  · subst h; exact ⟨0, ieee32_self bits24_zero, by norm_num⟩
  · exact pos x h

theorem Ieee32.close {x y : ℚ} (h : Ieee32 x y) : |y - x| ≤ |x| / 2 ^ 24 := by
  obtain ⟨z, a, b⟩ := ieee32_exists x
  exact (h.near z a.bits).trans b

theorem Ieee32.near32 {x y : ℚ} (h : Ieee32 x y) : Near32 x y := ⟨h.bits, h.exact, h.close⟩
theorem Ieee32.op {x y : ℚ} (h : Ieee32 x y) : Op32 x y := h.near32.op
theorem Ieee32.zero {y : ℚ} (h : Ieee32 0 y) : y = 0 := h.exact bits24_zero

/-! ### one operation with the limits of the format -/

theorem ieee32_rounds : Rounds (1 / 2 ^ 24) Ieee32 := ⟨by norm_num, fun h => h.exact, fun h => h.close.trans (le_of_eq (by ring))⟩

/-- an operation takes a 32-bit number in range as it is -/
theorem Lim.exact {x y : ℚ} (h : Lim Ieee32 x y) (i : InRange x) (b : Bits24 x) : y = x := (h.inside i).exact b
theorem Lim.none {y : ℚ} (h : Lim Ieee32 0 y) : y = 0 := h.zero ieee32_rounds
/-- the error, also below the range: there it is at most twice its lower end -/
theorem Lim.near {x y : ℚ} (h : Lim Ieee32 x y) (hx : |x| ≤ 2 ^ 127) : |y - x| ≤ |x| / 2 ^ 24 + 1 / 2 ^ 125 := by
  by_cases h0 : 1 / 2 ^ 126 ≤ |x|
  · exact (h.inside (Or.inr ⟨h0, hx⟩)).close.trans (le_add_of_nonneg_right (by norm_num))
  · have a := h.below (not_le.mp h0).le
    have b := abs_sub y x
    have c : 0 ≤ |x| / 2 ^ 24 := by positivity
    have d := (not_le.mp h0).le
    norm_num at a d ⊢; linarith

theorem WellIn.inRange {x : ℚ} (h : WellIn x) : InRange x := h.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
theorem inRange_mid {x : ℚ} (h1 : 1 / 2 ^ 100 ≤ |x|) (h2 : |x| ≤ 2 ^ 100) : InRange x := Or.inr ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩
theorem InRange.neg {x : ℚ} (h : InRange x) : InRange (-x) := by
  rcases h with h | h
  · left; rw [h, neg_zero]
  · right; rwa [abs_neg]
/-- a number that is close to one well inside the range is in range -/
theorem WellIn.close {x y : ℚ} (h : WellIn x) (hy : |y - x| ≤ |x| / 2) : InRange y := by
  rcases h with rfl | ⟨h1, h2⟩
  · rw [sub_zero, abs_zero, zero_div] at hy; exact Or.inl (abs_nonpos_iff.mp hy)
  · right
    have a : |x| ≤ |y| + |y - x| := by have := abs_sub y (y - x); rwa [sub_sub_cancel] at this
    have b : |y| ≤ |y - x| + |x| := by simpa using abs_add_le (y - x) x
    norm_num at h1 h2 ⊢; constructor <;> linarith

theorem lim_same {x : ℚ} (b : Bits24 x) : Lim Ieee32 x x := ⟨fun _ => ieee32_self b, fun h => h⟩

/-- the operation that is used where a run is built: to the nearest number with 24 bits, and 0 for what is too large -/
def lim32 (x : ℚ) : ℚ := if |x| ≤ 2 ^ 127 then roundP 24 x else 0

theorem lim32_op (x : ℚ) : Lim Ieee32 x (lim32 x) := by
  by_cases h : |x| ≤ 2 ^ 127
  · unfold lim32; rw [ite_eq_left h]; exact lim_round (ieee32_round x)
  · unfold lim32; rw [ite_eq_right h]
    refine ⟨fun i => ?_, fun _ => by rw [abs_zero]; positivity⟩
    rcases i with i | i
    · rw [i, abs_zero] at h; exact absurd (by positivity) h
    · exact absurd i.2 h

theorem lim32_finite (x : ℚ) : Finite32 (lim32 x) := by
  by_cases h : |x| ≤ 2 ^ 127
  · unfold lim32; rw [ite_eq_left h]
    refine ⟨roundP_bits 24 x, ?_⟩
    have e : (2 : ℚ) ^ 127 = (2 : ℚ) ^ (127 : ℤ) := by norm_num
    rw [e] at h
    exact (roundP_small (by norm_num) h).trans_lt (by norm_num)
  · unfold lim32; rw [ite_eq_right h]; exact ⟨bits24_zero, by norm_num⟩

end Chip
