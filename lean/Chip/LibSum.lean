/-
Chip.LibSum: sums in 32 bits.  From the single operations of `Lib32` follow the rules for rows that the main proof uses: in every order of adding, the error grows only with the number of terms that are
not 0, and the sum is exact whenever no partial sum can need more than 24 bits.
-/
import Chip.Lib32

open scoped BigOperators

namespace Chip

/-! ### numbers with few bits -/

/-- a number with at most `p` significant bits -/
def BitsP (p : ℕ) (x : ℚ) : Prop := ∃ z e : ℤ, |z| ≤ 2 ^ p ∧ x = z * (2 : ℚ) ^ e

theorem bits24_zero : Bits24 0 := ⟨0, 0, by norm_num, by simp⟩

/-- a multiple of a power of two that is not larger than `2 ^ 24` of it has at most 24 bits -/
theorem Multiple.bits24 {e : ℤ} {x : ℚ} (h : Multiple e x) (hx : |x| ≤ 2 ^ 24 * (2 : ℚ) ^ e) : Bits24 x := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z, e, ?_, rfl⟩
  have p : (0 : ℚ) < 2 ^ e := by positivity
  rw [abs_mul, abs_of_pos p] at hx
  have := le_of_mul_le_mul_right hx p
  exact_mod_cast this

theorem Short.bits {x : ℚ} (h : Short x) : BitsP 8 x := by
  obtain ⟨z, e, h1, _, _, h2⟩ := h
  exact ⟨z, e, by norm_num; exact h1, h2⟩

theorem BitsP.mono {p q : ℕ} (hpq : p ≤ q) {x : ℚ} (h : BitsP p x) : BitsP q x := by
  obtain ⟨z, e, h1, h2⟩ := h
  exact ⟨z, e, h1.trans (pow_le_pow_right₀ (by norm_num) hpq), h2⟩

/-- the product of two numbers: the bits are added -/
theorem BitsP.mul {p q : ℕ} {x y : ℚ} (hx : BitsP p x) (hy : BitsP q y) : BitsP (p + q) (x * y) := by
  obtain ⟨z, e, h1, rfl⟩ := hx
  obtain ⟨w, f, h2, rfl⟩ := hy
  have two : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨z * w, e + f, ?_, by rw [zpow_add₀ two]; push_cast; ring⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- a product of two 16-bit numbers (eight significant bits each) is exact in 32 bits -/
theorem bits24_mul {x y : ℚ} (hx : BitsP 8 x) (hy : BitsP 8 y) : Bits24 (x * y) := (hx.mul hy).mono (by norm_num)

/-! ### one operation -/

/-- what the operations of `Lib32` have in common: the result is the true value when this has 24 bits, and otherwise off by at most the part `u` -/
structure Rounds (u : ℚ) (op : ℚ → ℚ → Prop) : Prop where
  pos : 0 ≤ u
  exact : ∀ {x y}, op x y → Bits24 x → y = x
  close : ∀ {x y}, op x y → |y - x| ≤ u * |x|

theorem op32_rounds : Rounds (1 / 2 ^ 23) Op32 := ⟨by norm_num, fun h => h.exact, fun h => h.close.trans (le_of_eq (by ring))⟩
theorem near32_rounds : Rounds (1 / 2 ^ 24) Near32 := ⟨by norm_num, fun h => h.exact, fun h => h.close.trans (le_of_eq (by ring))⟩

/-- 0 stays 0 -/
theorem Op32.zero {y : ℚ} (h : Op32 0 y) : y = 0 := h.exact bits24_zero
/-- multiples of a power of two, not larger than `2 ^ 24` of it, are exact -/
theorem Op32.multiple {e : ℤ} {x y : ℚ} (h : Op32 x y) (hm : Multiple e x) (hx : |x| ≤ 2 ^ 24 * (2 : ℚ) ^ e) : y = x := h.exact (hm.bits24 hx)

/-- a sum with one kind of operation is a sum with every weaker kind -/
theorem Sum32.mono {op op' : ℚ → ℚ → Prop} (ho : ∀ x y, op x y → op' x y) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) : Sum32 op' ts s := by
  induction h with
  | none => exact .none
  | one t => exact .one t
  | prod h => exact .prod (ho _ _ h)
  | add _ _ ha hb => exact ha.add hb
  | radd _ _ x0 y0 h ha hb => exact ha.radd hb x0 y0 (ho _ _ h)
  | order p _ hs => exact hs.order p
theorem Sum32.weaken {ts : List ℚ} {s : ℚ} (h : Sum32 Near32 ts s) : Sum32 Op32 ts s := h.mono fun _ _ => Near32.op

/-! ### what does not depend on the order -/

theorem nz_split (a b : List ℚ) : nz (a ++ b) = nz a + nz b := by unfold nz; rw [List.filter_append, List.length_append]
theorem nz_perm {a b : List ℚ} (h : a.Perm b) : nz a = nz b := by unfold nz; exact (h.filter _).length_eq
theorem nz_zero {ts : List ℚ} (h : nz ts = 0) : ∀ t ∈ ts, t = 0 := by
  intro t ht
  by_contra hne
  have : t ∈ ts.filter fun t => decide (t ≠ 0) := List.mem_filter.mpr ⟨ht, by simpa using hne⟩
  unfold nz at h
  rw [List.length_eq_zero_iff] at h
  rw [h] at this; simp at this
theorem sizes_zero {ts : List ℚ} (h : ∀ t ∈ ts, t = 0) : ts.sum = 0 ∧ (ts.map abs).sum = 0 :=
  ⟨List.sum_eq_zero h, List.sum_eq_zero fun y hy => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy; rw [h t ht, abs_zero]⟩
theorem sizes_nonneg (ts : List ℚ) : 0 ≤ (ts.map abs).sum := (abs_nonneg _).trans (abs_sum_le ts)

/-! ### the error -/

/-- two partial sums put together: the errors are added -/
theorem errors_add {u : ℚ} (u0 : 0 ≤ u) {a b : List ℚ} {x y : ℚ} {k1 k2 : ℕ} (e1 : |x - a.sum| ≤ ((1 + u) ^ k1 - 1) * (a.map abs).sum) (e2 : |y - b.sum| ≤ ((1 + u) ^ k2 - 1) * (b.map abs).sum) :
    |x + y - (a ++ b).sum| ≤ ((1 + u) ^ max k1 k2 - 1) * ((a ++ b).map abs).sum := by
  rw [List.sum_append, List.map_append, List.sum_append]
  have m1 : (1 + u) ^ k1 ≤ (1 + u) ^ max k1 k2 := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have m2 : (1 + u) ^ k2 ≤ (1 + u) ^ max k1 k2 := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  have n1 := mul_le_mul_of_nonneg_right (sub_le_sub_right m1 1) (sizes_nonneg a)
  have n2 := mul_le_mul_of_nonneg_right (sub_le_sub_right m2 1) (sizes_nonneg b)
  calc |x + y - (a.sum + b.sum)| = |(x - a.sum) + (y - b.sum)| := by congr 1; ring
    _ ≤ |x - a.sum| + |y - b.sum| := abs_add_le _ _
    _ ≤ _ := by rw [mul_add]; linarith

/-- one more rounding of a partial sum: one more factor -/
theorem errors_round {u : ℚ} (u0 : 0 ≤ u) {a : List ℚ} {x z : ℚ} {k : ℕ} (e : |x - a.sum| ≤ ((1 + u) ^ k - 1) * (a.map abs).sum) (h : |z - x| ≤ u * |x|) :
    |z - a.sum| ≤ ((1 + u) ^ (k + 1) - 1) * (a.map abs).sum := by
  have sx : |x| ≤ (1 + u) ^ k * (a.map abs).sum := by
    have h1 : |x| ≤ |x - a.sum| + |a.sum| := by simpa using abs_add_le (x - a.sum) a.sum
    have h2 := abs_sum_le a
    linarith
  have h3 := mul_le_mul_of_nonneg_left sx u0
  calc |z - a.sum| = |(z - x) + (x - a.sum)| := by congr 1; ring
    _ ≤ |z - x| + |x - a.sum| := abs_add_le _ _
    _ ≤ u * ((1 + u) ^ k * (a.map abs).sum) + ((1 + u) ^ k - 1) * (a.map abs).sum := by linarith
    _ = ((1 + u) ^ (k + 1) - 1) * (a.map abs).sum := by rw [pow_succ]; ring

/-- a partial sum that is not 0 has a term that is not 0 -/
theorem nz_pos {u : ℚ} {a : List ℚ} {x : ℚ} {k : ℕ} (e : |x - a.sum| ≤ ((1 + u) ^ k - 1) * (a.map abs).sum) (x0 : x ≠ 0) : 1 ≤ nz a := by
  by_contra h
  obtain ⟨s1, s2⟩ := sizes_zero (nz_zero (show nz a = 0 by omega))
  rw [s1, s2, mul_zero, sub_zero] at e
  exact x0 (abs_nonpos_iff.mp e)

/-- The induction.  `k` counts the roundings on the way: one for every product that is rounded, and one for every addition of two numbers that are not 0.  `c` is 1 when every term has at most 24 bits, else 0. -/
theorem Sum32.count {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {c : ℕ} (hc : c ≤ 1) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) :
    (c = 1 → ∀ t ∈ ts, Bits24 t) → ∃ k : ℕ, |s - ts.sum| ≤ ((1 + u) ^ k - 1) * (ts.map abs).sum ∧ k + c ≤ max (nz ts) c := by
  have u0 := hop.pos
  induction h with
  | none => intro _; exact ⟨0, by simp, by simp⟩
  | one t => intro _; exact ⟨0, by simp, by omega⟩
  | @prod t y hy =>
    intro ht
    by_cases hb : Bits24 t
    · rw [hop.exact hy hb]; exact ⟨0, by simp, by omega⟩
    · have t0 : t ≠ 0 := by rintro rfl; exact hb bits24_zero
      have n1 : nz [t] = 1 := by unfold nz; simp [t0]
      have c0 : c ≠ 1 := fun h => hb (ht h t (by simp))
      exact ⟨1, by simpa using hop.close hy, by omega⟩
  | @add a b x y _ _ iha ihb =>
    intro ht
    obtain ⟨k1, e1, b1⟩ := iha fun h t hm => ht h t (List.mem_append_left _ hm)
    obtain ⟨k2, e2, b2⟩ := ihb fun h t hm => ht h t (List.mem_append_right _ hm)
    exact ⟨max k1 k2, errors_add u0 e1 e2, by rw [nz_split]; omega⟩
  | @radd a b x y z _ _ x0 y0 hz iha ihb =>
    intro ht
    obtain ⟨k1, e1, b1⟩ := iha fun h t hm => ht h t (List.mem_append_left _ hm)
    obtain ⟨k2, e2, b2⟩ := ihb fun h t hm => ht h t (List.mem_append_right _ hm)
    have n1 := nz_pos e1 x0
    have n2 := nz_pos e2 y0
    exact ⟨max k1 k2 + 1, errors_round u0 (errors_add u0 e1 e2) (hop.close hz), by rw [nz_split]; omega⟩
  | @order a b x p _ ih =>
    intro ht
    obtain ⟨k, e, b'⟩ := ih fun h t hm => ht h t (p.mem_iff.mp hm)
    exact ⟨k, by rw [← p.sum_eq, ← (p.map abs).sum_eq]; exact e, by rw [← nz_perm p]; exact b'⟩

/-- **The error of a sum**, for any terms: one factor `1 + u` for every term that is not 0. -/
theorem Sum32.close {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) : |s - ts.sum| ≤ ((1 + u) ^ nz ts - 1) * (ts.map abs).sum := by
  obtain ⟨k, e, b⟩ := h.count hop (c := 0) (by norm_num) fun h => absurd h (by norm_num)
  have : (1 + u) ^ k ≤ (1 + u) ^ nz ts := pow_le_pow_right₀ (by linarith [hop.pos]) (by omega)
  exact e.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right this 1) (sizes_nonneg ts))

/-- … and for terms with at most 24 bits, as the products of 16-bit numbers are: one factor less. -/
theorem Sum32.close_bits {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) (hb : ∀ t ∈ ts, Bits24 t) :
    |s - ts.sum| ≤ ((1 + u) ^ (nz ts - 1) - 1) * (ts.map abs).sum := by
  obtain ⟨k, e, b⟩ := h.count hop (c := 1) le_rfl fun _ => hb
  have : (1 + u) ^ k ≤ (1 + u) ^ (nz ts - 1) := pow_le_pow_right₀ (by linarith [hop.pos]) (by omega)
  exact e.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right this 1) (sizes_nonneg ts))

/-- **Exact sums.**  When all terms are multiples of one power of two and their sizes stay below `2 ^ 24` of it, the sum is the true one, in every order and wherever the machine rounds. -/
theorem Sum32.whole {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) {e : ℤ} (h1 : ∀ t ∈ ts, Multiple e t) (h2 : (ts.map abs).sum ≤ 2 ^ 24 * (2 : ℚ) ^ e) : s = ts.sum := by
  induction h with
  | none => rfl
  | one t => simp
  | @prod t y hy => rw [hop.exact hy ((h1 t (by simp)).bits24 (by simpa using h2))]; simp
  | @add a b x y _ _ iha ihb =>
    rw [List.map_append, List.sum_append] at h2
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    rw [iha (fun t ht => h1 t (List.mem_append_left _ ht)) (by linarith), ihb (fun t ht => h1 t (List.mem_append_right _ ht)) (by linarith), List.sum_append]
  | @radd a b x y z _ _ _ _ hz iha ihb =>
    have whole := (Multiple.sum h1).bits24 ((abs_sum_le (a ++ b)).trans h2)
    rw [List.map_append, List.sum_append] at h2
    have A := sizes_nonneg a
    have B := sizes_nonneg b
    rw [iha (fun t ht => h1 t (List.mem_append_left _ ht)) (by linarith), ihb (fun t ht => h1 t (List.mem_append_right _ ht)) (by linarith), ← List.sum_append] at hz
    exact hop.exact hz whole
  | @order a b x p _ ih =>
    rw [← p.sum_eq]
    exact ih (fun t ht => h1 t (p.mem_iff.mp ht)) (by rw [(p.map abs).sum_eq]; exact h2)

theorem Sum32.exact {u : ℚ} {op : ℚ → ℚ → Prop} (hop : Rounds u op) {ts : List ℚ} {s : ℚ} (h : Sum32 op ts s) (he : Exact24 ts) : s = ts.sum := by
  obtain ⟨e, h1, h2, _⟩ := he
  exact h.whole hop h1 h2

/-! ### the rule for rows, in a simpler form -/

/-- The rule in a simpler form: the error is at most the number of products that are not 0, times `2 ^ -23`, times the sum of their sizes. -/
def RowRule1 (A : Arith) (ts : List ℚ) (out : ℚ) : Prop :=
  ∃ s, out = A.rb s ∧ |s - ts.sum| ≤ nz ts * (ts.map abs).sum / 2 ^ 23 ∧ (Exact24 ts → s = ts.sum)

/-- a power of `1 + 2 ^ -23` up to its second order -/
theorem pow_second {n : ℕ} (hn : n ≤ 4096) : (1 + 1 / 2 ^ 23 : ℚ) ^ n ≤ 1 + n / 2 ^ 23 + n * (n - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 46 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h := ih (by omega)
    have n0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have n1 : (n : ℚ) ≤ 4095 := by exact_mod_cast (show n ≤ 4095 by omega)
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right h (by norm_num)).trans ?_
    push_cast
    have key : 0 ≤ (n : ℚ) * (1 / 2 ^ 12 - (n - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 23) := by
      refine mul_nonneg n0 ?_
      norm_num; linarith
    have e : 1 + ((n : ℚ) + 1) / 2 ^ 23 + (n + 1) * (n + 1 - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 46 -
        (1 + n / 2 ^ 23 + n * (n - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 46) * (1 + 1 / 2 ^ 23) = n * (1 / 2 ^ 12 - (n - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 23) / 2 ^ 46 := by ring
    have := div_nonneg key (show (0 : ℚ) ≤ 2 ^ 46 by norm_num)
    linarith

/-- for up to 4,096 products the powers stay below the bound of the simpler form; from 4,098 on they do not -/
theorem pow_old {n : ℕ} (hn : n ≤ 4096) : (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) - 1 ≤ n / 2 ^ 23 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := pow_second (n := m) (by omega)
  have m0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have m1 : (m : ℚ) ≤ 4095 := by exact_mod_cast (show m ≤ 4095 by omega)
  have sq : (m : ℚ) * (m - 1) ≤ 4095 * 4094 := by nlinarith
  rw [Nat.add_sub_cancel]
  push_cast
  have : (m : ℚ) * (m - 1) / 2 * (1 + 1 / 2 ^ 12) / 2 ^ 46 ≤ 1 / 2 ^ 23 := by
    norm_num at sq ⊢; linarith
  rw [add_div]; linarith

/-- **The simpler form of the rule** follows for products of 16-bit numbers, when at most 4,096 of them are not 0 (and where no number leaves the range of the format). -/
theorem Sum32.rule1 (L : Lib) {ts : List ℚ} {s : ℚ} (h : Sum32 Op32 ts s) (hb : ∀ t ∈ ts, Bits24 t) (hn : nz ts ≤ 4096) : RowRule1 L.arith ts (round8 s) := by
  refine ⟨s, rfl, (h.close_bits op32_rounds hb).trans ?_, h.exact op32_rounds⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (pow_old hn) (sizes_nonneg ts)

/-- For a library that rounds to the nearest number the simpler form of the rule follows for any products, when at most `2 ^ 23` of them are not 0. -/
theorem Sum32.rule1_near (L : Lib) {ts : List ℚ} {s : ℚ} (h : Sum32 Near32 ts s) (hn : nz ts ≤ 2 ^ 23) : RowRule1 L.arith ts (round8 s) := by
  refine ⟨s, rfl, (h.close near32_rounds).trans ?_, h.exact near32_rounds⟩
  have n0 : (0 : ℚ) ≤ nz ts := Nat.cast_nonneg _
  have n1 : (nz ts : ℚ) ≤ 8388608 := by exact_mod_cast hn
  have half : (nz ts : ℚ) * (1 / 2 ^ 24) ≤ 1 / 2 := by rw [show (1 : ℚ) / 2 ^ 24 = 1 / 16777216 by norm_num]; linarith
  have b := pow_bound (u := 1 / 2 ^ 24) (n := nz ts) (by norm_num) (by linarith)
  have c : 1 / (1 - (nz ts : ℚ) * (1 / 2 ^ 24)) ≤ 1 + nz ts / 2 ^ 23 := by
    rw [div_le_iff₀ (by linarith)]
    have : (1 + (nz ts : ℚ) / 2 ^ 23) * (1 - nz ts * (1 / 2 ^ 24)) = 1 + nz ts / 2 ^ 23 * (1 / 2 - nz ts * (1 / 2 ^ 24)) := by ring
    rw [this]
    have := mul_nonneg (div_nonneg n0 (show (0 : ℚ) ≤ 2 ^ 23 by norm_num)) (sub_nonneg.mpr half)
    linarith
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (sizes_nonneg ts)

/-! ### rounding to a given number of bits -/

/-- the step between neighbouring numbers of `p` significant bits at the size of `y` -/
def stepP (p : ℕ) (y : ℚ) : ℚ := (2 : ℚ) ^ (Int.log 2 |y| - p + 1)

/-- `y` rounded to `p` significant bits: to the nearest such number, ties to the even one -/
def roundP (p : ℕ) (y : ℚ) : ℚ := if y = 0 then 0 else near (y / stepP p y) * stepP p y

/-- the rounding to 16-bit floats is the one with eight bits -/
theorem roundP_eight : roundP 8 = round8 := by
  funext y
  have : stepP 8 y = step8 y := by unfold stepP step8; congr 1; push_cast; ring
  unfold roundP round8; rw [this]

theorem roundP_zero (p : ℕ) : roundP p 0 = 0 := ite_eq_left rfl

theorem roundP_of {p : ℕ} {y : ℚ} {e : ℤ} (h1 : (2 : ℚ) ^ e ≤ |y|) (h2 : |y| < (2 : ℚ) ^ (e + 1)) : roundP p y = near (y / (2 : ℚ) ^ (e - p + 1)) * (2 : ℚ) ^ (e - p + 1) := by
  have y0 : y ≠ 0 := by rintro rfl; rw [abs_zero] at h1; exact absurd h1 (not_le.mpr (by positivity))
  unfold roundP stepP; rw [ite_eq_right y0, log_of h1 h2]

/-- the error is at most one part in `2 ^ p` -/
theorem roundP_close (p : ℕ) (y : ℚ) : |roundP p y - y| ≤ |y| / 2 ^ p := by
  by_cases h0 : y = 0
  · rw [h0, roundP_zero]; simp
  obtain ⟨e, h1, h2⟩ := size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have q : (0 : ℚ) < (2 : ℚ) ^ (e - p + 1) := by positivity
  rw [roundP_of h1 h2]
  have e1 : (near (y / (2 : ℚ) ^ (e - p + 1)) : ℚ) * (2 : ℚ) ^ (e - p + 1) - y = -(y / (2 : ℚ) ^ (e - p + 1) - near (y / (2 : ℚ) ^ (e - p + 1))) * (2 : ℚ) ^ (e - p + 1) := by
    field_simp; ring
  rw [e1, abs_mul, abs_neg, abs_of_pos q]
  refine (mul_le_mul_of_nonneg_right (near_spec _).1 q.le).trans ?_
  have e2 : 1 / 2 * (2 : ℚ) ^ (e - p + 1) = (2 : ℚ) ^ e / 2 ^ p := by rw [zpow_add₀ two, zpow_sub₀ two, zpow_natCast, zpow_one]; field_simp
  rw [e2]; exact div_le_div_of_nonneg_right h1 (by positivity)

theorem roundP_bits (p : ℕ) (y : ℚ) : BitsP p (roundP p y) := by
  by_cases h0 : y = 0
  · rw [h0, roundP_zero]; exact ⟨0, 0, by simp, by simp⟩
  obtain ⟨e, h1, h2⟩ := size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have q : (0 : ℚ) < (2 : ℚ) ^ (e - p + 1) := by positivity
  refine ⟨near (y / (2 : ℚ) ^ (e - p + 1)), e - p + 1, ?_, roundP_of h1 h2⟩
  have b : |y / (2 : ℚ) ^ (e - p + 1)| ≤ 2 ^ p := by
    rw [abs_div, abs_of_pos q, div_le_iff₀ q]
    refine h2.le.trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ two]; congr 1; ring
  obtain ⟨b1, b2⟩ := abs_le.mp b
  have c1 := near_mono (x := ((-2 ^ p : ℤ) : ℚ)) (by push_cast; exact b1)
  have c2 := near_mono (y := ((2 ^ p : ℤ) : ℚ)) (by push_cast; exact b2)
  rw [near_int] at c1 c2
  exact abs_le.mpr ⟨c1, c2⟩

/-- a number with at most `p` significant bits is a whole number of steps of every number that is not larger -/
theorem stepP_grid {p : ℕ} (hp : 1 ≤ p) {z k e : ℤ} (hz : |z| ≤ 2 ^ p) (h1 : (2 : ℚ) ^ e ≤ |(z : ℚ) * (2 : ℚ) ^ k|) : ∃ m : ℤ, (z : ℚ) * (2 : ℚ) ^ k = m * (2 : ℚ) ^ (e - p + 1) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  by_cases hk : e - p + 1 ≤ k
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (e - p + 1) + n := ⟨(k - (e - p + 1)).toNat, by omega⟩
    refine ⟨z * 2 ^ n, ?_⟩
    rw [hn, zpow_add₀ two, zpow_natCast]; push_cast; ring
  · -- then its size is a power of two
    have pk : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have z1 : |(z : ℚ)| ≤ 2 ^ p := by exact_mod_cast hz
    have a : |(z : ℚ) * (2 : ℚ) ^ k| ≤ (2 : ℚ) ^ e := by
      rw [abs_mul, abs_of_pos pk]
      refine (mul_le_mul_of_nonneg_right z1 pk.le).trans ?_
      rw [← zpow_natCast, ← zpow_add₀ two]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b := le_antisymm a h1
    have c : (2 : ℚ) ^ e = ((2 ^ (p - 1) : ℤ) : ℚ) * (2 : ℚ) ^ (e - p + 1) := by
      push_cast; rw [← zpow_natCast, ← zpow_add₀ two]; congr 1; omega
    rcases abs_choice ((z : ℚ) * (2 : ℚ) ^ k) with d | d
    · exact ⟨2 ^ (p - 1), by rw [← c, ← b, d]⟩
    · refine ⟨-2 ^ (p - 1), ?_⟩
      have : (z : ℚ) * (2 : ℚ) ^ k = -(2 : ℚ) ^ e := by rw [← b, d]; ring
      rw [this, c]; push_cast; ring

/-- a number with at most `p` significant bits is not changed -/
theorem roundP_exact {p : ℕ} (hp : 1 ≤ p) {y : ℚ} (h : BitsP p y) : roundP p y = y := by
  by_cases h0 : y = 0
  · rw [h0, roundP_zero]
  obtain ⟨z, k, hz, rfl⟩ := h
  obtain ⟨e, h1, h2⟩ := size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have q : (0 : ℚ) < (2 : ℚ) ^ (e - p + 1) := by positivity
  obtain ⟨m, hm⟩ := stepP_grid hp hz h1
  rw [roundP_of h1 h2, hm, mul_div_assoc, div_self (ne_of_gt q), mul_one, near_int]

/-- **Rounding to 24 bits is an operation in 32 bits** that rounds to the nearest number. -/
theorem near32_round (x : ℚ) : Near32 x (roundP 24 x) := ⟨roundP_bits 24 x, fun h => roundP_exact (by norm_num) h, roundP_close 24 x⟩

/-- **Rounding to 24 bits is the operation of the standard IEEE 754**: no number with 24 bits is nearer to the true value, and where another one is equally near, the result is the even one. -/
theorem ieee32_round (x : ℚ) : Ieee32 x (roundP 24 x) := by
  by_cases h0 : x = 0
  · subst h0
    rw [roundP_zero]
    exact ⟨bits24_zero, fun z _ => by simp, fun z _ h => Or.inl (by simpa using h)⟩
  obtain ⟨e, h1, h2⟩ := size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have hy := roundP_of (p := 24) h1 h2
  have hb := roundP_bits 24 x
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (2 : ℚ) ^ (e - (24 : ℕ) + 1) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at hy
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = x / q := ⟨_, rfl⟩
  have hx : x = t * q := by rw [ht, div_mul_cancel₀ _ (ne_of_gt q0)]
  rw [← ht] at hy
  obtain ⟨s1, s2⟩ := near_spec t
  have dist : ∀ m : ℤ, |(m : ℚ) * q - x| = |t - m| * q := fun m => by
    rw [hx, ← sub_mul, abs_mul, abs_of_pos q0, abs_sub_comm]
  have dy : |roundP 24 x - x| = |t - near t| * q := by rw [hy]; exact dist _
  -- another whole number of steps is at least half a step away
  have other : ∀ m : ℤ, m ≠ near t → 1 / 2 ≤ |t - m| := fun m hm => by
    have a : (1 : ℚ) ≤ |((m - near t : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm)
    have b : |((m - near t : ℤ) : ℚ)| ≤ |t - m| + |t - near t| := by
      have : ((m - near t : ℤ) : ℚ) = -(t - m) + (t - near t) := by push_cast; ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have whole : ∀ m : ℤ, |roundP 24 x - x| ≤ |(m : ℚ) * q - x| := fun m => by
    rw [dy, dist]
    by_cases hm : m = near t
    · rw [hm]
    · exact mul_le_mul_of_nonneg_right (s1.trans (other m hm)) q0.le
  -- a number below the power of two that is not larger than `x` is farther away than this power
  have e23 : (2 : ℚ) ^ e = 2 ^ 23 * q := by rw [hq, zpow_add₀ two, zpow_sub₀ two]; norm_num; ring
  have below : ∀ z : ℚ, |z| < (2 : ℚ) ^ e → |roundP 24 x - x| < |z - x| := fun z hz => by
    obtain ⟨z1, z2⟩ := abs_lt.mp hz
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at h1
      have := whole (-2 ^ 23)
      rw [show ((-2 ^ 23 : ℤ) : ℚ) * q = -(2 : ℚ) ^ e by rw [e23]; push_cast; ring] at this
      refine this.trans_lt ?_
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_pos hp] at h1
      have := whole (2 ^ 23)
      rw [show ((2 ^ 23 : ℤ) : ℚ) * q = (2 : ℚ) ^ e by rw [e23]; push_cast; ring] at this
      refine this.trans_lt ?_
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
      linarith
  refine ⟨hb, fun z hz => ?_, fun z hz h => ?_⟩
  · by_cases hl : (2 : ℚ) ^ e ≤ |z|
    · obtain ⟨w, k, hw, rfl⟩ := hz
      obtain ⟨m, hm⟩ := stepP_grid (p := 24) (by norm_num) hw hl
      rw [hm, ← hq]; exact whole m
    · exact (below z (not_le.mp hl)).le
  · by_cases hl : (2 : ℚ) ^ e ≤ |z|
    · obtain ⟨w, k, hw, rfl⟩ := hz
      obtain ⟨m, hm⟩ := stepP_grid (p := 24) (by norm_num) hw hl
      rw [hm, ← hq] at h ⊢
      by_cases hn : m = near t
      · left; rw [hy, hn]
      · -- in the middle between two: the even one
        right
        rw [dist, dy] at h
        have h := mul_right_cancel₀ (ne_of_gt q0) h
        obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero (s2 (le_antisymm s1 (by rw [← h]; exact other m hn)))
        refine ⟨v, e - 22, ?_, ?_⟩
        · have b : |t| ≤ 2 ^ 24 := by
            have : |x| ≤ 2 ^ 24 * q := by rw [zpow_add₀ two, e23] at h2; norm_num at h2 ⊢; linarith
            rw [hx, abs_mul, abs_of_pos q0] at this
            exact le_of_mul_le_mul_right this q0
          obtain ⟨b1, b2⟩ := abs_le.mp b
          have c1 := near_mono (x := ((-2 ^ 24 : ℤ) : ℚ)) (by push_cast; exact b1)
          have c2 := near_mono (y := ((2 ^ 24 : ℤ) : ℚ)) (by push_cast; exact b2)
          rw [near_int] at c1 c2
          rw [abs_le]; omega
        · rw [hy, hv, hq, show e - 22 = (e - (24 : ℕ) + 1) + 1 by push_cast; ring, zpow_add₀ two (e - (24 : ℕ) + 1) 1]; push_cast; ring
    · exact absurd h (ne_of_gt (below z (not_le.mp hl)))

/-- a 16-bit number has at most eight significant bits -/
theorem round8_bits (x : ℚ) : BitsP 8 (round8 x) := by rw [← roundP_eight]; exact roundP_bits 8 x

/-! ### there is a sum for every list -/

/-- the sum from left to right, rounded by `f` after every addition -/
def sumBy (f : ℚ → ℚ) (ts : List ℚ) : ℚ := ts.foldl (fun s t => f (s + t)) 0

/-- what is already rounded stays as it is (`hi`): so adding 0 changes nothing -/
theorem sumBy_sum {op : ℚ → ℚ → Prop} {f : ℚ → ℚ} (hf : ∀ x, op x (f x)) (hi : ∀ x, f (f x) = f x) (ts : List ℚ) : Sum32 op ts (sumBy f ts) := by
  suffices h : Sum32 op ts (sumBy f ts) ∧ (sumBy f ts = 0 ∨ f (sumBy f ts) = sumBy f ts) from h.1
  induction ts using List.reverseRecOn with
  | nil => exact ⟨.none, Or.inl rfl⟩
  | append_singleton ts t ih =>
    have e : sumBy f (ts ++ [t]) = f (sumBy f ts + t) := by unfold sumBy; rw [List.foldl_append]; rfl
    rw [e]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, Or.inr (hi _)⟩
    by_cases h0 : sumBy f ts = 0
    · rw [h0] at h1 ⊢; rw [zero_add]; have := h1.add (.prod (hf t)); rwa [zero_add] at this
    by_cases t0 : t = 0
    · subst t0; rw [add_zero, h2.resolve_left h0]; have := h1.add (.one 0); rwa [add_zero] at this
    exact h1.radd (.one t) h0 t0 (hf _)

theorem roundP_twice (x : ℚ) : roundP 24 (roundP 24 x) = roundP 24 x := roundP_exact (by norm_num) (roundP_bits 24 x)

/-- **From left to right, each time to the nearest number with 24 bits**: so a processor adds that does one product and one addition at a time. -/
def sumLeft (ts : List ℚ) : ℚ := sumBy (roundP 24) ts

theorem sumLeft_sum (ts : List ℚ) : Sum32 Near32 ts (sumLeft ts) := sumBy_sum near32_round roundP_twice ts
/-- the same sum with the operation of the standard -/
theorem sumLeft_ieee (ts : List ℚ) : Sum32 Ieee32 ts (sumLeft ts) := sumBy_sum ieee32_round roundP_twice ts

end Chip
