/-
Chip.Arith: the rules of the machine's arithmetic that the last theorem assumes, and what follows from them.

The layers store 16-bit numbers (bfloat16: 8 significant bits) and compute in 32 bits (24 significant bits).  Nothing is said about how a sum over a row is ordered or split; only that it
is exact when no partial sum can need more than 24 bits, and close to the true sum otherwise.  All numbers are rational, as floating-point numbers are.
-/
import Mathlib

open scoped BigOperators

namespace Chip

/-- a number with at most eight significant bits, well inside the range of a 16-bit float -/
def Short (y : ℚ) : Prop := ∃ z e : ℤ, |z| ≤ 256 ∧ -120 ≤ e ∧ e ≤ 100 ∧ y = z * (2 : ℚ) ^ e

/-- a whole multiple of `2 ^ e` -/
def Multiple (e : ℤ) (t : ℚ) : Prop := ∃ z : ℤ, t = z * (2 : ℚ) ^ e

/-- **Well inside the range of the formats**: 0, or a size from `2 ^ -121` to `2 ^ 121`.  (Both formats hold 0 and all sizes from `2 ^ -126` to `2 ^ 127` with all their digits.) -/
def WellIn (x : ℚ) : Prop := x = 0 ∨ 1 / 2 ^ 121 ≤ |x| ∧ |x| ≤ 2 ^ 121

/-- The sum of these terms is exact in 32 bits, in every order: all are multiples of one power of two, which is at least `2 ^ -126`, and together they stay below `2 ^ 24` of it and below `2 ^ 126`.  So every partial sum has
at most 24 significant bits, and it is 0 or inside the range of the format. -/
def Exact24 (ts : List ℚ) : Prop := ∃ e : ℤ, (∀ t ∈ ts, Multiple e t) ∧ (ts.map abs).sum ≤ 2 ^ 24 * (2 : ℚ) ^ e ∧ -126 ≤ e ∧ (ts.map abs).sum ≤ 2 ^ 126

/-- The rules about single operations.  `rb`: rounding a 32-bit number to 16 bits; `silu16` and `silu`: the activation of a 16-bit number, with a 16-bit result in the convolution and in the
feed-forward part, and with a 32-bit result in the output gate of a recurrent layer; `sigm`: the sigmoid of a 16-bit number, the write gate. -/
structure Arith where
  rb : ℚ → ℚ
  rb_short : ∀ y, Short y → rb y = y
  rb_mono : ∀ y y', y ≤ y' → rb y ≤ rb y'
  rb_near : ∀ y y', Short y → |y' - y| ≤ |y| / 600 → rb y' = y
  rb_tie : rb 894 = 896 ∧ rb 766 = 768 ∧ rb (511 / 512) = 1 ∧ rb (513 / 512) = 1
  silu16 : ℚ → ℚ
  silu16_id : ∀ y, 128 ≤ y → silu16 y = y
  silu16_zero : ∀ y, y ≤ -128 ∨ y = 0 → silu16 y = 0
  silu : ℚ → ℚ
  silu_id : ∀ y, 128 ≤ y → silu y = y
  silu_zero : ∀ y, y ≤ -128 ∨ y = 0 → silu y = 0
  sigm : ℚ → ℚ
  sigm_one : ∀ y, 128 ≤ y → sigm y = 1
  sigm_zero : ∀ y, y ≤ -128 → sigm y = 0

/-- the number of terms that are not 0 -/
def nz (ts : List ℚ) : ℕ := (ts.filter fun t => decide (t ≠ 0)).length

/-- **Rule for sums of products** (linear layers, convolution, the sum with the stream, and, as a sum with one term, a single product): the result is the rounded value of a 32-bit sum of the products.  This
sum is the true one when it is exact in 32 bits.  Otherwise, if the sizes of the products add up to at most `2 ^ 126`, its error is at most these sizes times `(1 + 2 ^ -23) ^ n - 1`, where `n` is the number of products that are
not 0 (and, for products below the range of the format, `2 ^ -100` more in the size of each).

It is no assumption: it is proven for every list of products from single operations with the limits of the format (`LibRow.rule` in `Chip.LibRange`). -/
def RowRule (A : Arith) (ts : List ℚ) (out : ℚ) : Prop :=
  (Exact24 ts → out = A.rb ts.sum) ∧
    ((ts.map abs).sum ≤ 2 ^ 126 → nz ts ≤ 2 ^ 22 → ∃ s, out = A.rb s ∧ |s - ts.sum| ≤ ((1 + 1 / 2 ^ 23) ^ nz ts - 1) * ((ts.map abs).sum + nz ts / 2 ^ 100))

/-- **Rule for norms**: if the squares add up to at most `2 ^ 126`, then with the mean square `m` of the vector (plus epsilon) there is a factor close to `1 / √m`, and every result is the rounded value of a number close to the input
times this factor, wherever this product is well inside the range. -/
def NormRule (A : Arith) (N : ℕ) (x nx : ℕ → ℚ) : Prop :=
  ∑ k ∈ Finset.range N, x k ^ 2 ≤ 2 ^ 126 → ∃ f : ℚ, 0 < f ∧ |f ^ 2 * ((∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6) - 1| ≤ 1 / 4096 ∧
    ∀ k, k < N → WellIn (x k * f) → ∃ y, nx k = A.rb y ∧ |y - x k * f| ≤ |x k * f| / 4096

/-! ### short numbers -/

theorem short_int {z : ℤ} (h : |z| ≤ 256) : Short z := ⟨z, 0, h, by norm_num, by norm_num, by simp⟩
theorem short_zero : Short 0 := by simpa using short_int (z := 0) (by norm_num)
theorem Short.neg {y : ℚ} (h : Short y) : Short (-y) := by
  obtain ⟨z, e, h1, h2, h3, rfl⟩ := h
  exact ⟨-z, e, by rwa [abs_neg], h2, h3, by push_cast; ring⟩
/-- a multiple of `2 ^ e` of size at most `256 * 2 ^ e` is short -/
theorem short_of {y : ℚ} {e : ℤ} (h1 : -120 ≤ e) (h2 : e ≤ 100) (hm : Multiple e y) (h : |y| ≤ 256 * (2 : ℚ) ^ e) : Short y := by
  obtain ⟨z, rfl⟩ := hm
  refine ⟨z, e, ?_, h1, h2, rfl⟩
  have hp : (0 : ℚ) < 2 ^ e := by positivity
  rw [abs_mul, abs_of_pos hp] at h
  have := le_of_mul_le_mul_right h hp
  exact_mod_cast this

/-- a short number is far inside the range: 0, or from `2 ^ -120` to `2 ^ 108` -/
theorem Short.size {y : ℚ} (h : Short y) : |y| ≤ 2 ^ 108 ∧ (y = 0 ∨ 1 / 2 ^ 120 ≤ |y|) := by
  obtain ⟨z, e, h1, h2, h3, rfl⟩ := h
  have p : (0 : ℚ) < 2 ^ e := by positivity
  have q : |(z : ℚ)| ≤ 256 := by exact_mod_cast h1
  rw [abs_mul, abs_of_pos p]
  refine ⟨?_, ?_⟩
  · have a : (2 : ℚ) ^ e ≤ 2 ^ (100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h3
    calc |(z : ℚ)| * 2 ^ e ≤ 256 * 2 ^ (100 : ℤ) := mul_le_mul q a p.le (by norm_num)
      _ = 2 ^ 108 := by norm_num
  · rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    · right
      have a : (2 : ℚ) ^ (-120 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) h2
      have b : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
      calc (1 : ℚ) / 2 ^ 120 = 1 * 2 ^ (-120 : ℤ) := by norm_num
        _ ≤ |(z : ℚ)| * 2 ^ e := mul_le_mul b a (by positivity) (abs_nonneg _)

theorem wellIn_mid {x : ℚ} (h1 : 1 / 2 ^ 100 ≤ |x|) (h2 : |x| ≤ 2 ^ 100) : WellIn x := Or.inr ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩

theorem wellIn_nat {n : ℕ} (h : n ≤ 2 ^ 100) : WellIn n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · left; simp
  · right
    have a : (1 : ℚ) ≤ n := by exact_mod_cast h0
    have b : (n : ℚ) ≤ 2 ^ 100 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    norm_num at b ⊢; constructor <;> linarith

/-- terms that are multiples of `2 ^ e` and together not larger than `2 ^ 24` of it, for a step well inside the range -/
theorem exact24_of {ts : List ℚ} (e : ℤ) (h1 : ∀ t ∈ ts, Multiple e t) (h2 : (ts.map abs).sum ≤ 2 ^ 24 * (2 : ℚ) ^ e) (h3 : -126 ≤ e) (h4 : e ≤ 102) : Exact24 ts := by
  refine ⟨e, h1, h2, h3, h2.trans ?_⟩
  have a : (2 : ℚ) ^ e ≤ 2 ^ (102 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h4
  calc (2 : ℚ) ^ 24 * 2 ^ e ≤ 2 ^ 24 * 2 ^ (102 : ℤ) := mul_le_mul_of_nonneg_left a (by norm_num)
    _ = 2 ^ 126 := by norm_num

/-- near a number with eight significant bits, in steps of its last bit -/
theorem Arith.rb_unit (A : Arith) (y : ℚ) (z e : ℤ) (h1 : 150 ≤ |z|) (h2 : |z| ≤ 255) (h3 : -120 ≤ e) (h4 : e ≤ 100) (h : |y - z * (2 : ℚ) ^ e| ≤ (2 : ℚ) ^ e / 4) : A.rb y = z * (2 : ℚ) ^ e := by
  refine A.rb_near _ y ⟨z, e, by omega, h3, h4, rfl⟩ (h.trans ?_)
  have p : (0 : ℚ) < 2 ^ e := by positivity
  have q : (150 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast h1
  rw [abs_mul, abs_of_pos p]
  have := mul_le_mul_of_nonneg_right q p.le
  linarith

theorem Multiple.sum {e : ℤ} {ts : List ℚ} (h : ∀ t ∈ ts, Multiple e t) : Multiple e ts.sum := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨a, ha⟩ := h t List.mem_cons_self
    obtain ⟨b, hb⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨a + b, by rw [List.sum_cons, ha, hb]; push_cast; ring⟩

theorem abs_sum_le (ts : List ℚ) : |ts.sum| ≤ (ts.map abs).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => rw [List.sum_cons, List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (by linarith)

section
variable {A : Arith} {ts : List ℚ} {out : ℚ}

/-- a power of a number just above 1 -/
theorem pow_bound {u : ℚ} {n : ℕ} (h0 : 0 ≤ u) (h : n * u < 1) : (1 + u) ^ n ≤ 1 / (1 - n * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have n1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have u1 : u < 1 := by nlinarith
  have p : 0 < 1 - n * u := by linarith
  have a : 1 - n * u ≤ (1 - u) ^ n := by
    have := one_add_mul_le_pow (a := -u) (by linarith) n
    rw [show (1 : ℚ) + n * -u = 1 - n * u by ring, show (1 : ℚ) + -u = 1 - u by ring] at this
    exact this
  have b : (1 + u) ^ n * (1 - u) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans b

/-- the error factor of a rule for sums in plain numbers, for at most `m` products that are not 0 -/
theorem factor_le {n m : ℕ} (h : n ≤ m) (hm : m < 2 ^ 23) : (1 + 1 / 2 ^ 23 : ℚ) ^ n - 1 ≤ m / (2 ^ 23 - m) := by
  have m1 : (m : ℚ) < 2 ^ 23 := by exact_mod_cast hm
  have p : (0 : ℚ) < 2 ^ 23 - m := by linarith
  have a := (pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) h).trans (pow_bound (u := 1 / 2 ^ 23) (by norm_num) (by rw [mul_one_div, div_lt_one (by norm_num)]; exact m1))
  have e : 1 / (1 - (m : ℚ) * (1 / 2 ^ 23)) - 1 = m / (2 ^ 23 - m) := by
    have : (1 : ℚ) - m * (1 / 2 ^ 23) ≠ 0 := by rw [mul_one_div]; have := (div_lt_one (show (0 : ℚ) < 2 ^ 23 by norm_num)).mpr m1; linarith
    field_simp; ring
  linarith

/-- the rule for at most `m` products in plain numbers -/
theorem RowRule.bound (h : RowRule A ts out) {m : ℕ} (hl : ts.length ≤ m) (hm : m ≤ 2 ^ 22) (hs : (ts.map abs).sum ≤ 2 ^ 126) :
    ∃ s, out = A.rb s ∧ |s - ts.sum| ≤ m / (2 ^ 23 - m) * ((ts.map abs).sum + m / 2 ^ 100) ∧ (Exact24 ts → s = ts.sum) := by
  have b : 0 ≤ (ts.map abs).sum := (abs_nonneg _).trans (abs_sum_le ts)
  have m0 : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have m1 : (m : ℚ) ≤ 2 ^ 22 := by exact_mod_cast hm
  have f0 : (0 : ℚ) ≤ m / (2 ^ 23 - m) := div_nonneg m0 (by linarith)
  by_cases he : Exact24 ts
  · exact ⟨_, h.1 he, by rw [sub_self, abs_zero]; positivity, fun _ => rfl⟩
  have a : nz ts ≤ m := (List.length_filter_le _ _).trans hl
  obtain ⟨s, h1, h2⟩ := h.2 hs (a.trans hm)
  refine ⟨s, h1, h2.trans ?_, fun h => absurd h he⟩
  have n1 : (nz ts : ℚ) ≤ m := by exact_mod_cast a
  have d : (nz ts : ℚ) / 2 ^ 100 ≤ m / 2 ^ 100 := div_le_div_of_nonneg_right n1 (by norm_num)
  exact mul_le_mul (factor_le a (by omega)) (by linarith) (add_nonneg b (by positivity)) f0

/-- … and for up to 2,047 -/
theorem RowRule.near (h : RowRule A ts out) (hl : ts.length ≤ 2047) (hs : (ts.map abs).sum ≤ 2 ^ 126) :
    ∃ s, out = A.rb s ∧ |s - ts.sum| ≤ (ts.map abs).sum / 4096 + 1 / 2 ^ 80 ∧ (Exact24 ts → s = ts.sum) := by
  have b : 0 ≤ (ts.map abs).sum := (abs_nonneg _).trans (abs_sum_le ts)
  obtain ⟨s, h1, h2, h3⟩ := h.bound hl (by norm_num) hs
  refine ⟨s, h1, h2.trans ?_, h3⟩
  norm_num; linarith

/-- an exact sum with a short result comes out unchanged -/
theorem RowRule.short (h : RowRule A ts out) (he : Exact24 ts) (hs : Short ts.sum) : out = ts.sum := by
  rw [h.1 he, A.rb_short _ hs]

theorem RowRule.short' (h : RowRule A ts out) (he : Exact24 ts) (hs : Short ts.sum) : out = ts.sum ∧ Short out := by
  have e := h.short he hs
  exact ⟨e, by rw [e]; exact hs⟩

/-- an exact sum that is at most -128 comes out at most -128 -/
theorem RowRule.low (h : RowRule A ts out) (he : Exact24 ts) (hs : ts.sum ≤ -128) : out ≤ -128 := by
  rw [h.1 he]
  have := A.rb_mono _ _ hs
  rwa [A.rb_short (-128) (by have := short_int (z := -128) (by norm_num); simpa using this)] at this

/-- the activation of a gate row whose sum is a multiple of 128: the positive part of the sum -/
theorem RowRule.gate (h : RowRule A ts out) (he : Exact24 ts) {z : ℤ} (hz : ts.sum = 128 * z) (h1 : z ≤ 256) : A.silu16 out = max ts.sum 0 := by
  rcases lt_trichotomy z 0 with h0 | h0 | h0
  · have h2 : z ≤ -1 := by omega
    have : ts.sum ≤ -128 := by
      rw [hz]; have : (z : ℚ) ≤ -1 := by exact_mod_cast h2
      linarith
    rw [A.silu16_zero _ (Or.inl (h.low he this)), max_eq_right (by linarith)]
  · subst h0
    have e0 : ts.sum = 0 := by rw [hz]; simp
    rw [h.short he (by rw [e0]; exact short_zero), e0, A.silu16_zero _ (Or.inr rfl)]; simp
  · have h2 : 1 ≤ z := by omega
    have p : (1 : ℚ) ≤ z := by exact_mod_cast h2
    have sh : Short ts.sum := by
      refine ⟨z, 7, ?_, by norm_num, by norm_num, by rw [hz]; norm_num; ring⟩
      rw [abs_of_nonneg (by omega)]; exact h1
    rw [h.short he sh, A.silu16_id _ (by rw [hz]; linarith), max_eq_left (by rw [hz]; linarith)]

end

/-! ### sums of two numbers, and single products -/

/-- a single short number is not changed -/
theorem RowRule.one {A : Arith} {t r : ℚ} (h : RowRule A [t] r) (ht : Short t) : r = t := by
  have e : Exact24 [t] := by
    obtain ⟨z, e, h1, h2, h3, rfl⟩ := ht
    refine exact24_of e (fun u hu => by rw [List.mem_singleton.mp hu]; exact ⟨z, rfl⟩) ?_ (by omega) (by omega)
    have p : (0 : ℚ) < 2 ^ e := by positivity
    have q : |(z : ℚ)| ≤ 256 := by exact_mod_cast h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [abs_mul, abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (q.trans (by norm_num)) p.le
  have := h.short e (by simpa using ht)
  simpa using this

/-- a short number with an odd numerator -/
theorem short_odd {y : ℚ} (h : Short y) (h0 : y ≠ 0) : ∃ z e : ℤ, z % 2 = 1 ∧ |z| ≤ 256 ∧ y = z * (2 : ℚ) ^ e ∧ -120 ≤ e := by
  obtain ⟨z, e, h1, q1, q2, h2⟩ := h
  have hz : z ≠ 0 := fun hz => h0 (by rw [h2, hz]; simp)
  clear h0 q2
  obtain ⟨n, hn⟩ : ∃ n, n = z.natAbs := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing z e with
  | _ n ih =>
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h
      have two : (2 : ℚ) ≠ 0 := by norm_num
      have a1 := abs_le.mp h1
      exact ih w.natAbs (by omega) w (e + 1) (by rw [abs_le]; omega) (by omega) (by rw [h2, hw, zpow_add₀ two]; push_cast; ring) (by omega) rfl
    · exact ⟨z, e, h, h1, h2, q1⟩

theorem exact_pair_aux {a b : ℚ} (hab : Short (a + b)) {z w e f : ℤ} (ha : a = z * (2 : ℚ) ^ e) (hb : b = w * (2 : ℚ) ^ f) (hz : |z| ≤ 256) (hw : |w| ≤ 256) (ow : w % 2 = 1) (hf : f ≤ e)
    (h0 : -120 ≤ f) (hs : |a| + |b| ≤ 2 ^ 126) : Exact24 [a, b] := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e = f + d := ⟨(e - f).toNat, by omega⟩
  have p : (0 : ℚ) < 2 ^ f := by positivity
  have ha' : a = ((z * 2 ^ d : ℤ) : ℚ) * 2 ^ f := by rw [ha, hd, zpow_add₀ two, zpow_natCast]; push_cast; ring
  have a1 := abs_le.mp hz
  have a2 := abs_le.mp hw
  have bound : |z * 2 ^ d| ≤ 512 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [pow_zero, mul_one]; omega
    · -- the sum has an odd numerator, so it is a short number with this numerator
      have od : (z * 2 ^ d + w) % 2 = 1 := by
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [pow_succ]; have : z * (2 ^ d' * 2) = 2 * (z * 2 ^ d') := by ring
        omega
      have s : a + b = ((z * 2 ^ d + w : ℤ) : ℚ) * 2 ^ f := by rw [ha', hb]; push_cast; ring
      obtain ⟨v, g, ov, hv, s', _⟩ := short_odd hab (by
        rw [s]
        refine mul_ne_zero ?_ (ne_of_gt p)
        have : z * 2 ^ d + w ≠ 0 := by omega
        exact_mod_cast this)
      have same : z * 2 ^ d + w = v := by
        rw [s] at s'
        rcases lt_trichotomy f g with h | h | h
        · exfalso
          obtain ⟨k, hk⟩ : ∃ k : ℕ, g = f + (k + 1 : ℕ) := ⟨(g - f - 1).toNat, by omega⟩
          rw [hk, zpow_add₀ two, zpow_natCast, mul_comm ((2 : ℚ) ^ f), ← mul_assoc] at s'
          have := mul_right_cancel₀ (ne_of_gt p) s'
          have : z * 2 ^ d + w = v * 2 ^ (k + 1) := by exact_mod_cast this
          rw [pow_succ] at this
          have e1 : v * (2 ^ k * 2) = 2 * (v * 2 ^ k) := by ring
          omega
        · subst h; exact_mod_cast mul_right_cancel₀ (ne_of_gt p) s'
        · exfalso
          have q : (0 : ℚ) < 2 ^ g := by positivity
          obtain ⟨k, hk⟩ : ∃ k : ℕ, f = g + (k + 1 : ℕ) := ⟨(f - g - 1).toNat, by omega⟩
          rw [hk, zpow_add₀ two, zpow_natCast, mul_comm ((2 : ℚ) ^ g), ← mul_assoc] at s'
          have := mul_right_cancel₀ (ne_of_gt q) s'
          have : (z * 2 ^ d + w) * 2 ^ (k + 1) = v := by exact_mod_cast this
          rw [pow_succ] at this
          have e1 : (z * 2 ^ d + w) * (2 ^ k * 2) = 2 * ((z * 2 ^ d + w) * 2 ^ k) := by ring
          omega
      have a3 := abs_le.mp hv
      rw [abs_le]; omega
  refine ⟨f, fun u hu => ?_, ?_, by omega, by simpa using hs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨_, ha'⟩
    · exact ⟨_, hb⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have q1 : |((z * 2 ^ d : ℤ) : ℚ)| ≤ 512 := by exact_mod_cast bound
    have q2 : |(w : ℚ)| ≤ 256 := by exact_mod_cast hw
    rw [ha', hb, abs_mul, abs_mul, abs_of_pos p]
    have r1 := mul_le_mul_of_nonneg_right q1 p.le
    have r2 := mul_le_mul_of_nonneg_right q2 p.le
    norm_num at r1 r2 ⊢; linarith

theorem Exact24.swap {a b : ℚ} (h : Exact24 [a, b]) : Exact24 [b, a] := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2 h4
  refine ⟨e, fun t ht => h1 t (by simpa [or_comm] using ht), ?_, h3, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;> linarith

/-- if two numbers and their sum are short, the sum is exact in 32 bits -/
theorem exact_pair {a b : ℚ} (ha : Short a) (hb : Short b) (hab : Short (a + b)) : Exact24 [a, b] := by
  have size : |a| + |b| ≤ 2 ^ 126 := by have := ha.size.1; have := hb.size.1; norm_num at *; linarith
  by_cases a0 : a = 0
  · subst a0
    obtain ⟨z, e, h1, h2, h3, rfl⟩ := hb
    refine exact24_of e (fun t ht => ?_) ?_ (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨z, rfl⟩
    · have p : (0 : ℚ) < 2 ^ e := by positivity
      have q : |(z : ℚ)| ≤ 256 := by exact_mod_cast h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_zero, zero_add]
      rw [abs_mul, abs_of_pos p]
      exact mul_le_mul_of_nonneg_right (q.trans (by norm_num)) p.le
  by_cases b0 : b = 0
  · subst b0
    obtain ⟨z, e, h1, h2, h3, rfl⟩ := ha
    refine exact24_of e (fun t ht => ?_) ?_ (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨z, rfl⟩
      · exact ⟨0, by simp⟩
    · have p : (0 : ℚ) < 2 ^ e := by positivity
      have q : |(z : ℚ)| ≤ 256 := by exact_mod_cast h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_zero]
      rw [abs_mul, abs_of_pos p]
      exact mul_le_mul_of_nonneg_right (q.trans (by norm_num)) p.le
  obtain ⟨z, e, oz, hz, e1, e3⟩ := short_odd ha a0
  obtain ⟨w, f, ow, hw, e2, e4⟩ := short_odd hb b0
  rcases le_total f e with h | h
  · exact exact_pair_aux hab e1 e2 hz hw ow h e4 size
  · exact (exact_pair_aux (by rwa [add_comm]) e2 e1 hw hz oz h e3 (by rwa [add_comm])).swap

theorem RowRule.pair {A : Arith} {a b r : ℚ} (h : RowRule A [a, b] r) (ha : Short a) (hb : Short b) (hab : Short (a + b)) : r = a + b := by
  have := h.short (exact_pair ha hb hab) (by simpa using hab)
  simpa using this

/-! ### the norm of a stream with the large constants -/

theorem close_root {g ε : ℚ} (hg : 0 < g) (h : |g ^ 2 - 1| ≤ ε) : |g - 1| ≤ ε := by
  have e : g ^ 2 - 1 = (g - 1) * (g + 1) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith : (0 : ℚ) < g + 1)] at h
  have : |g - 1| * 1 ≤ |g - 1| * (g + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

/-- If the squares add up to `N s ^ 2` with a scale `s` that is not small, up to a tiny part, the norm divides by `s`; a result that is a short number is exact. -/
theorem NormRule.scale {A : Arith} {N : ℕ} {x nx : ℕ → ℚ} (h : NormRule A N x nx) (hN : 0 < N) (hN' : N ≤ 4096) {s R : ℚ} (hs : 1024 ≤ s) (hs' : s ≤ 2 ^ 40) (hR0 : 0 ≤ R) (hR : R ≤ N * s ^ 2 / 2 ^ 15)
    (hm : ∑ k ∈ Finset.range N, x k ^ 2 = N * s ^ 2 + R) {k : ℕ} (hk : k < N) {y : ℚ} (hy : x k = y * s) (hsh : Short y) : nx k = y := by
  have s0 : 0 < s := by linarith
  have n0 : (0 : ℚ) < N := by exact_mod_cast hN
  obtain ⟨f, f0, hf, h⟩ := h (by
    have a : (N : ℚ) ≤ 4096 := by exact_mod_cast hN'
    have b : s ^ 2 ≤ (2 ^ 40) ^ 2 := pow_le_pow_left₀ s0.le hs' 2
    have c : (N : ℚ) * s ^ 2 ≤ 4096 * (2 ^ 40) ^ 2 := mul_le_mul a b (sq_nonneg s) (by norm_num)
    rw [hm]; norm_num at c ⊢; linarith)
  rw [hm] at hf
  obtain ⟨g, hg⟩ : ∃ g : ℚ, g = f * s := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact mul_pos f0 s0
  have fg : f = g / s := by rw [hg, mul_div_assoc, div_self (ne_of_gt s0), mul_one]
  -- the mean square is `s ^ 2` up to a tiny part
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = (R / N + 1 / 10 ^ 6) / s ^ 2 := ⟨_, rfl⟩
  have m1 : f ^ 2 * ((N * s ^ 2 + R) / N + 1 / 10 ^ 6) = g ^ 2 * (1 + d) := by
    rw [fg, hd]; field_simp; ring
  rw [m1] at hf
  have d0 : 0 ≤ d := by
    rw [hd]; exact div_nonneg (add_nonneg (div_nonneg hR0 n0.le) (by norm_num)) (by positivity)
  have d1 : d ≤ 1 / 2 ^ 14 := by
    rw [hd, div_le_iff₀ (by positivity)]
    have a : R / N ≤ s ^ 2 / 2 ^ 15 := by
      rw [div_le_iff₀ n0]; calc R ≤ N * s ^ 2 / 2 ^ 15 := hR
        _ = s ^ 2 / 2 ^ 15 * N := by ring
    have b : (1024 : ℚ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
    norm_num at a b ⊢; linarith
  obtain ⟨a1, a2⟩ := abs_le.mp hf
  have gsq : g ^ 2 ≤ 1 + 1 / 4096 := by nlinarith [sq_nonneg g]
  have g1 : |g ^ 2 - 1| ≤ 1 / 2048 := by
    rw [abs_le]; constructor
    · nlinarith
    · linarith
  have g2 := close_root g0 g1
  have e1 : x k * f = y * g := by rw [hy, fg]; field_simp
  -- the product is well inside the range
  have in' : WellIn (x k * f) := by
    obtain ⟨y1, y0⟩ := hsh.size
    rcases y0 with y0 | y0
    · left; rw [hy, y0, zero_mul, zero_mul]
    · right
      obtain ⟨g4, g5⟩ := abs_le.mp g2
      rw [e1, abs_mul, abs_of_pos g0]
      constructor
      · calc (1 : ℚ) / 2 ^ 121 = 1 / 2 ^ 120 * (1 / 2) := by norm_num
          _ ≤ |y| * g := mul_le_mul y0 (by linarith) (by norm_num) (abs_nonneg _)
      · calc |y| * g ≤ 2 ^ 108 * 2 := mul_le_mul y1 (by linarith) g0.le (by norm_num)
          _ ≤ 2 ^ 121 := by norm_num
  obtain ⟨w, hw, hc⟩ := h k hk in'
  rw [e1] at hc
  have g3 : |g| ≤ 1 + 1 / 2048 := by
    rw [abs_of_pos g0]; have := (abs_le.mp g2).2; linarith
  rw [hw]
  refine A.rb_near y w hsh ?_
  have t : w - y = (w - y * g) + y * (g - 1) := by ring
  rw [t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul y g] at hc
  rw [abs_mul y (g - 1)]
  have h1 : |y| * |g| ≤ |y| * (1 + 1 / 2048) := mul_le_mul_of_nonneg_left g3 (abs_nonneg _)
  have h2 : |y| * |g - 1| ≤ |y| * (1 / 2048) := mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
  have h3 := abs_nonneg y
  linarith

/-- the norm of a vector of zeros -/
theorem NormRule.zero {A : Arith} {N : ℕ} {x nx : ℕ → ℚ} (h : NormRule A N x nx) (hx : ∀ k, k < N → x k = 0) {k : ℕ} (hk : k < N) : nx k = 0 := by
  obtain ⟨f, _, _, h⟩ := h (by rw [Finset.sum_eq_zero fun k hk => by rw [hx k (Finset.mem_range.mp hk)]; norm_num]; norm_num)
  obtain ⟨w, hw, hc⟩ := h k hk (Or.inl (by rw [hx k hk, zero_mul]))
  rw [hx k hk, zero_mul, abs_zero, zero_div, sub_zero] at hc
  rw [hw, abs_nonpos_iff.mp hc, A.rb_short 0 short_zero]

/-- If 62 columns hold `2 ^ 40` and all others together are small, the norm divides every short number by `2 ^ 37`, exactly. -/
theorem NormRule.stream {A : Arith} {x nx : ℕ → ℚ} (h : NormRule A 3968 x nx) (R : ℚ) (hR : R ≤ 2 ^ 70) (hR0 : 0 ≤ R)
    (hm : ∑ k ∈ Finset.range 3968, x k ^ 2 = 62 * (2 ^ 40) ^ 2 + R) {k : ℕ} (hk : k < 3968) {y : ℚ} (hy : x k / 2 ^ 37 = y) (hs : Short y) : nx k = y :=
  h.scale (by norm_num) (by norm_num) (s := 2 ^ 37) (by norm_num) (by norm_num) hR0 (hR.trans (by norm_num)) (by rw [hm]; norm_num) hk (by rw [← hy, div_mul_cancel₀ _ (by norm_num)]) hs

end Chip
