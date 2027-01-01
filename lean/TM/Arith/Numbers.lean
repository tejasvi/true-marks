/-
TM.Arith.Numbers: the whole-number facts behind the decision layers 12 to 14 (DESIGN_ARITH.md section 3), on their own:
no network, no data.
* `eq_zero_of_dvd_all` (Chinese remainder theorem, the one direction used): a whole number that each of the eight moduli
  29, 27, 25, 23, 19, 17, 13, 11 divides and whose size is below their product M = 20,795,442,525 is 0.
* The length cut.  `tl X` is the number of digits of X minus one (0 for X = 0).  Two numbers whose lengths add up to 9 or
  more have a product of at least 10^9 (`cut_big`); otherwise their product is below 10^10 (`cut_small`).
* The four equations of a line, for numbers below 10^9: the equation holds exactly when the cut lets the line through and
  every modulus divides the line's Z (`prod_iff`, `exdiv_iff`, `divrem_iff`, `sum_iff`).
* Digits: the value of a digit sequence in base b (`bval`); comparison by the most significant place that differs
  (`bval_lt_iff`) and equality place by place (`bval_eq_iff`); decimal digits taken in pairs are base-100 digits
  (`dval_eq_bval_grp`); the length from the digits (`tl_eq_count`); zero from the digits (`dval_eq_zero_iff`).
* Residues: a weighted sum of the bits of the digits whose weights are congruent to 2^k 10^j is congruent to the number
  (`bits_modEq`).
-/
import Mathlib

open Finset

namespace TM.Arith

/-! ### The moduli and the Chinese remainder theorem -/

/-- the eight moduli of the residue layers -/
def moduli : List ℕ := [29, 27, 25, 23, 19, 17, 13, 11]

/-- their product M -/
def bigM : ℕ := 20795442525

theorem moduli_prod : moduli.prod = bigM := by decide

theorem coprime_of_gcd {a b : ℤ} (h : Int.gcd a b = 1) : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h

/-- **The Chinese remainder theorem** (the one direction the layers use): a whole number that every modulus divides and
whose size is below M is 0 -/
theorem eq_zero_of_dvd_all {Z : ℤ} (hZ : |Z| < (bigM : ℤ)) (h : ∀ m ∈ moduli, (m : ℤ) ∣ Z) : Z = 0 := by
  have h29 : (29 : ℤ) ∣ Z := by exact_mod_cast h 29 (by decide)
  have h27 : (27 : ℤ) ∣ Z := by exact_mod_cast h 27 (by decide)
  have h25 : (25 : ℤ) ∣ Z := by exact_mod_cast h 25 (by decide)
  have h23 : (23 : ℤ) ∣ Z := by exact_mod_cast h 23 (by decide)
  have h19 : (19 : ℤ) ∣ Z := by exact_mod_cast h 19 (by decide)
  have h17 : (17 : ℤ) ∣ Z := by exact_mod_cast h 17 (by decide)
  have h13 : (13 : ℤ) ∣ Z := by exact_mod_cast h 13 (by decide)
  have h11 : (11 : ℤ) ∣ Z := by exact_mod_cast h 11 (by decide)
  have d1 : (783 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 29) (b := 27) (by decide)).mul_dvd h29 h27
    norm_num at this; exact this
  have d2 : (19575 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 783) (b := 25) (by decide)).mul_dvd d1 h25
    norm_num at this; exact this
  have d3 : (450225 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 19575) (b := 23) (by decide)).mul_dvd d2 h23
    norm_num at this; exact this
  have d4 : (8554275 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 450225) (b := 19) (by decide)).mul_dvd d3 h19
    norm_num at this; exact this
  have d5 : (145422675 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 8554275) (b := 17) (by decide)).mul_dvd d4 h17
    norm_num at this; exact this
  have d6 : (1890494775 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 145422675) (b := 13) (by decide)).mul_dvd d5 h13
    norm_num at this; exact this
  have d7 : (20795442525 : ℤ) ∣ Z := by
    have := (coprime_of_gcd (a := 1890494775) (b := 11) (by decide)).mul_dvd d6 h11
    norm_num at this; exact this
  have hZ' : |Z| < 20795442525 := by simpa [bigM] using hZ
  exact Int.eq_zero_of_abs_lt_dvd d7 hZ'

/-- the converse direction: 0 is divisible by every modulus -/
theorem dvd_all_of_eq_zero {Z : ℤ} (h : Z = 0) : ∀ m ∈ moduli, (m : ℤ) ∣ Z := fun m _ => by rw [h]; exact dvd_zero _

/-- a whole number of size below M is 0 exactly when every modulus divides it -/
theorem eq_zero_iff_dvd_all {Z : ℤ} (hZ : |Z| < (bigM : ℤ)) : Z = 0 ↔ ∀ m ∈ moduli, (m : ℤ) ∣ Z :=
  ⟨dvd_all_of_eq_zero, eq_zero_of_dvd_all hZ⟩

/-! ### The length cut -/

/-- the number of digits of X minus one (0 for X = 0) -/
def tl (X : ℕ) : ℕ := Nat.log 10 X

theorem tl_zero : tl 0 = 0 := by simp [tl]

theorem lt_pow_tl (X : ℕ) : X < 10 ^ (tl X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X

theorem pow_tl_le {X : ℕ} (h : X ≠ 0) : 10 ^ tl X ≤ X := Nat.pow_log_le_self 10 h

theorem tl_le {X : ℕ} (h : X < 10 ^ 9) : tl X ≤ 8 := by
  by_contra hc
  rw [not_le] at hc
  have hX : X ≠ 0 := by
    rintro rfl
    rw [tl_zero] at hc
    omega
  have h1 := pow_tl_le hX
  have h2 : 10 ^ 9 ≤ 10 ^ tl X := Nat.pow_le_pow_right (by norm_num) hc
  omega

/-- **the cut**: two numbers below 10^9 whose lengths add up to 9 or more have a product of at least 10^9 -/
theorem cut_big {A B : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (h : 9 ≤ tl A + tl B) : 10 ^ 9 ≤ A * B := by
  have hA8 := tl_le hA
  have hB8 := tl_le hB
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [tl_zero] at h
    omega
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [tl_zero] at h
    omega
  calc 10 ^ 9 ≤ 10 ^ (tl A + tl B) := Nat.pow_le_pow_right (by norm_num) h
    _ = 10 ^ tl A * 10 ^ tl B := pow_add _ _ _
    _ ≤ A * B := Nat.mul_le_mul (pow_tl_le hA0) (pow_tl_le hB0)

/-- below the cut the product is below 10^10 -/
theorem cut_small {A B : ℕ} (h : tl A + tl B < 9) : A * B < 10 ^ 10 := by
  have h1 := lt_pow_tl A
  have h2 := lt_pow_tl B
  have hp : 0 < 10 ^ (tl B + 1) := by positivity
  calc A * B ≤ A * 10 ^ (tl B + 1) := Nat.mul_le_mul_left _ h2.le
    _ < 10 ^ (tl A + 1) * 10 ^ (tl B + 1) := Nat.mul_lt_mul_of_pos_right h1 hp
    _ = 10 ^ (tl A + tl B + 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### The four equations -/

/-- a difference of two numbers, one below 10^10 + 10^9 and one below 10^9 + 10^9, is below M in size -/
theorem abs_sub_lt_bigM {P V : ℕ} (hP : P < 11000000000) (hV : V < 11000000000) : |(P : ℤ) - V| < (bigM : ℤ) := by
  rw [abs_lt]
  simp only [bigM]
  constructor <;> omega

/-- **product**: for numbers below 10^9, A B = V exactly when the cut lets the line through and every modulus divides
A B - V -/
theorem prod_iff {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) :
    A * B = V ↔ (tl A + tl B < 9 ∧ ∀ m ∈ moduli, (m : ℤ) ∣ ((A : ℤ) * B - V)) := by
  constructor
  · intro h
    refine ⟨?_, dvd_all_of_eq_zero (by rw [← h]; push_cast; ring)⟩
    by_contra hc
    rw [not_lt] at hc
    have := cut_big hA hB hc
    omega
  · rintro ⟨hc, hd⟩
    have hs := cut_small hc
    have e : (A : ℤ) * B = ((A * B : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hd
    have hz := eq_zero_of_dvd_all (abs_sub_lt_bigM (P := A * B) (V := V) (by norm_num at hs ⊢; omega)
      (by norm_num at hV ⊢; omega)) hd
    have : ((A * B : ℕ) : ℤ) = (V : ℤ) := by linarith
    exact_mod_cast this

/-- **exact division**: B ≠ 0 and V B = A exactly when B ≠ 0, the cut on (V, B) lets the line through and every modulus
divides V B - A -/
theorem exdiv_iff {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) :
    (B ≠ 0 ∧ V * B = A) ↔ (B ≠ 0 ∧ tl V + tl B < 9 ∧ ∀ m ∈ moduli, (m : ℤ) ∣ ((V : ℤ) * B - A)) :=
  and_congr_right fun _ => prod_iff hV hB hA

/-- **division with remainder**: A = Q B + R and R < B exactly when the cut on (Q, B) lets the line through, R < B, and
every modulus divides Q B + R - A -/
theorem divrem_iff {A B Q R : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hQ : Q < 10 ^ 9) (hR : R < 10 ^ 9) :
    (A = Q * B + R ∧ R < B) ↔ (tl Q + tl B < 9 ∧ R < B ∧ ∀ m ∈ moduli, (m : ℤ) ∣ ((Q : ℤ) * B + R - A)) := by
  constructor
  · rintro ⟨h, hlt⟩
    refine ⟨?_, hlt, dvd_all_of_eq_zero (by rw [h]; push_cast; ring)⟩
    by_contra hc
    rw [not_lt] at hc
    have := cut_big hQ hB hc
    omega
  · rintro ⟨hc, hlt, hd⟩
    have hs := cut_small hc
    have e : (Q : ℤ) * B + R = ((Q * B + R : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hd
    have hz := eq_zero_of_dvd_all (abs_sub_lt_bigM (P := Q * B + R) (V := A) (by norm_num at hs hR ⊢; omega)
      (by norm_num at hA ⊢; omega)) hd
    refine ⟨?_, hlt⟩
    have : ((Q * B + R : ℕ) : ℤ) = (A : ℤ) := by linarith
    exact_mod_cast this.symm

/-- **sum**: a whole number of size below M (a sum of at most 14 terms below 10^9 is) is 0 exactly when every modulus
divides it -/
theorem sum_iff {Z : ℤ} (hZ : |Z| < (bigM : ℤ)) : Z = 0 ↔ ∀ m ∈ moduli, (m : ℤ) ∣ Z := eq_zero_iff_dvd_all hZ

/-- the bound of a sum line: at most 13 times 10^9 - 1 is below M -/
theorem sum_bound_lt : (13 * (10 ^ 9 - 1) : ℤ) < (bigM : ℤ) := by simp only [bigM]; norm_num

/-! ### Digits -/

/-- the value of the first n places of a digit sequence d in base b (place 0 the least significant) -/
def bval (b : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bval b d n + b ^ n * d n

theorem bval_lt {b : ℕ} {d : ℕ → ℕ} (hd : ∀ j, d j < b) : ∀ n, bval b d n < b ^ n
  | 0 => by simp [bval]
  | n + 1 => by
    have ih := bval_lt hd n
    have h : d n + 1 ≤ b := hd n
    have h2 : b ^ n * (d n + 1) ≤ b ^ n * b := Nat.mul_le_mul_left _ h
    simp only [bval, pow_succ]
    nlinarith

/-- **comparison place by place**: the smaller number is the one smaller at the most significant place that differs -/
theorem bval_lt_iff {b : ℕ} {d e : ℕ → ℕ} (hd : ∀ j, d j < b) (he : ∀ j, e j < b) :
    ∀ n, bval b d n < bval b e n ↔ ∃ g < n, d g < e g ∧ ∀ g', g < g' → g' < n → d g' = e g'
  | 0 => by simp [bval]
  | n + 1 => by
    have ih := bval_lt_iff hd he n
    have hdn := bval_lt hd n
    have hen := bval_lt he n
    simp only [bval]
    rcases lt_trichotomy (d n) (e n) with hlt | heq | hgt
    · -- the top place decides: smaller
      have hl : bval b d n + b ^ n * d n < bval b e n + b ^ n * e n := by
        have h1 : d n + 1 ≤ e n := hlt
        have h2 : b ^ n * (d n + 1) ≤ b ^ n * e n := Nat.mul_le_mul_left _ h1
        nlinarith
      refine ⟨fun _ => ⟨n, by omega, hlt, fun g' h1 h2 => by omega⟩, fun _ => hl⟩
    · -- equal top places: the rest decides
      rw [heq, Nat.add_lt_add_iff_right, ih]
      constructor
      · rintro ⟨g, hg, h1, h2⟩
        refine ⟨g, by omega, h1, fun g' hg1 hg2 => ?_⟩
        rcases Nat.lt_or_ge g' n with h | h
        · exact h2 g' hg1 h
        · have : g' = n := by omega
          rw [this, heq]
      · rintro ⟨g, hg, h1, h2⟩
        have hgn : g < n := by
          rcases Nat.lt_or_ge g n with h | h
          · exact h
          · have : g = n := by omega
            rw [this, heq] at h1
            omega
        exact ⟨g, hgn, h1, fun g' hg1 hg2 => h2 g' hg1 (by omega)⟩
    · -- the top place decides: larger
      have hl : bval b e n + b ^ n * e n < bval b d n + b ^ n * d n := by
        have h1 : e n + 1 ≤ d n := hgt
        have h2 : b ^ n * (e n + 1) ≤ b ^ n * d n := Nat.mul_le_mul_left _ h1
        nlinarith
      constructor
      · intro h; omega
      · rintro ⟨g, hg, h1, h2⟩
        rcases Nat.lt_or_ge g n with h | h
        · have := h2 n h (by omega)
          omega
        · have : g = n := by omega
          rw [this] at h1
          omega

/-- **equality place by place** -/
theorem bval_eq_iff {b : ℕ} {d e : ℕ → ℕ} (hd : ∀ j, d j < b) (he : ∀ j, e j < b) :
    ∀ n, bval b d n = bval b e n ↔ ∀ g < n, d g = e g
  | 0 => by simp [bval]
  | n + 1 => by
    have ih := bval_eq_iff hd he n
    have hdn := bval_lt hd n
    have hen := bval_lt he n
    simp only [bval]
    constructor
    · intro h
      have htop : d n = e n := by
        rcases lt_trichotomy (d n) (e n) with hlt | heq | hgt
        · exfalso
          have h1 : d n + 1 ≤ e n := hlt
          have h2 : b ^ n * (d n + 1) ≤ b ^ n * e n := Nat.mul_le_mul_left _ h1
          nlinarith
        · exact heq
        · exfalso
          have h1 : e n + 1 ≤ d n := hgt
          have h2 : b ^ n * (e n + 1) ≤ b ^ n * d n := Nat.mul_le_mul_left _ h1
          nlinarith
      rw [htop, Nat.add_right_cancel_iff] at h
      intro g hg
      rcases Nat.lt_or_ge g n with h' | h'
      · exact ih.mp h g h'
      · have : g = n := by omega
        rw [this, htop]
    · intro h
      have h1 : bval b d n = bval b e n := ih.mpr fun g hg => h g (by omega)
      rw [h1, h n (by omega)]

/-- the value of nine decimal digits d 0 (units) to d 8 -/
def dval (d : ℕ → ℕ) : ℕ := bval 10 d 9

/-- the two-digit groups: group g is d (2g) + 10 d (2g + 1) -/
def grp (d : ℕ → ℕ) (g : ℕ) : ℕ := d (2 * g) + 10 * d (2 * g + 1)

theorem grp_lt {d : ℕ → ℕ} (hd : ∀ j, d j < 10) (g : ℕ) : grp d g < 100 := by
  have h1 := hd (2 * g)
  have h2 := hd (2 * g + 1)
  unfold grp
  omega

/-- **nine decimal digits in pairs are five base-100 digits** (the tenth digit 0) -/
theorem dval_eq_bval_grp (d : ℕ → ℕ) (h9 : d 9 = 0) : dval d = bval 100 (grp d) 5 := by
  simp only [dval, bval, grp, h9]
  ring

/-- the number of digits minus one, counted as the layers count it: the number of places j = 1..8 at which the number
reaches 10^j -/
theorem tl_eq_count {X : ℕ} (hX : X < 10 ^ 9) :
    tl X = ∑ j ∈ range 8, if 10 ^ (j + 1) ≤ X then 1 else 0 := by
  have h8 := tl_le hX
  rcases Nat.eq_zero_or_pos X with h0 | hpos
  · subst h0
    rw [tl_zero]
    simp
  · have hX0 : X ≠ 0 := by omega
    have key : ∀ j, 10 ^ (j + 1) ≤ X ↔ j + 1 ≤ tl X := by
      intro j
      constructor
      · intro h
        by_contra hc
        rw [not_le] at hc
        have h1 : 10 ^ (tl X + 1) ≤ 10 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) hc
        have h2 := lt_pow_tl X
        omega
      · intro h
        have h1 : 10 ^ (j + 1) ≤ 10 ^ tl X := Nat.pow_le_pow_right (by norm_num) h
        have h2 := pow_tl_le hX0
        omega
    simp only [key]
    generalize tl X = t at h8 ⊢
    interval_cases t <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num

/-- the place j and above: some digit at j or above is not 0 exactly when the number reaches 10^j -/
theorem dval_ge_pow_iff {d : ℕ → ℕ} (hd : ∀ j, d j < 10) {j : ℕ} (hj : j ≤ 9) :
    10 ^ j ≤ bval 10 d 9 ↔ ∃ i, j ≤ i ∧ i < 9 ∧ 1 ≤ d i := by
  -- split the value at the place j
  have split : ∀ n, j ≤ n → bval 10 d n = bval 10 d j + ∑ i ∈ Ico j n, 10 ^ i * d i := by
    intro n hn
    induction n with
    | zero =>
      have : j = 0 := by omega
      subst this
      simp
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hn with h | h
      · rw [← h]; simp
      · rw [bval, ih (by omega), Finset.sum_Ico_succ_top (by omega)]
        ring
  have hlow := bval_lt hd j
  rw [split 9 hj]
  constructor
  · intro h
    by_contra hc
    have : ∑ i ∈ Ico j 9, 10 ^ i * d i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      have : d i = 0 := by
        by_contra h0
        exact hc ⟨i, hi.1, hi.2, by omega⟩
      rw [this, mul_zero]
    omega
  · rintro ⟨i, hi1, hi2, hi3⟩
    have h1 : 10 ^ i * d i ≤ ∑ i ∈ Ico j 9, 10 ^ i * d i :=
      Finset.single_le_sum (f := fun i => 10 ^ i * d i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨hi1, hi2⟩)
    have h2 : 10 ^ j ≤ 10 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
    have h3 : 10 ^ i ≤ 10 ^ i * d i := Nat.le_mul_of_pos_right _ hi3
    omega

/-- zero from the digits -/
theorem dval_eq_zero_iff {d : ℕ → ℕ} : bval 10 d 9 = 0 ↔ ∀ i < 9, d i = 0 := by
  have key : ∀ n, bval 10 d n = 0 ↔ ∀ i < n, d i = 0 := by
    intro n
    induction n with
    | zero => simp [bval]
    | succ n ih =>
      simp only [bval, Nat.add_eq_zero_iff, ih, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq,
        false_and, false_or]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_ge i n with h | h
        · exact h1 i h
        · have : i = n := by omega
          rw [this]; exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  exact key 9

/-! ### Residues -/

/-- **residues from the bits**: if every weight c j k is congruent to 2^k 10^j modulo m, the weighted sum of the bits of
nine digits is congruent to the number they write -/
theorem bits_modEq (m : ℤ) (c : ℕ → ℕ → ℤ) (bit : ℕ → ℕ → ℕ)
    (hc : ∀ j < 9, ∀ k < 4, m ∣ c j k - 2 ^ k * 10 ^ j) :
    m ∣ (∑ j ∈ range 9, ∑ k ∈ range 4, (bit j k : ℤ) * c j k) -
      ∑ j ∈ range 9, (10 : ℤ) ^ j * ∑ k ∈ range 4, (2 : ℤ) ^ k * bit j k := by
  have e : (∑ j ∈ range 9, ∑ k ∈ range 4, (bit j k : ℤ) * c j k) -
      ∑ j ∈ range 9, (10 : ℤ) ^ j * ∑ k ∈ range 4, (2 : ℤ) ^ k * bit j k =
      ∑ j ∈ range 9, ∑ k ∈ range 4, (bit j k : ℤ) * (c j k - 2 ^ k * 10 ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  refine Finset.dvd_sum fun j hj => Finset.dvd_sum fun k hk => ?_
  exact Dvd.dvd.mul_left (hc j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)) _

end TM.Arith

#print axioms TM.Arith.eq_zero_of_dvd_all
#print axioms TM.Arith.prod_iff
#print axioms TM.Arith.exdiv_iff
#print axioms TM.Arith.divrem_iff
#print axioms TM.Arith.sum_iff
#print axioms TM.Arith.bval_lt_iff
#print axioms TM.Arith.bval_eq_iff
#print axioms TM.Arith.dval_eq_bval_grp
#print axioms TM.Arith.tl_eq_count
#print axioms TM.Arith.dval_ge_pow_iff
#print axioms TM.Arith.dval_eq_zero_iff
#print axioms TM.Arith.bits_modEq
