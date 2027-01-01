/-
TM.Arith.Sem.Arith: the arithmetic behind the tests of layer 14 (DESIGN_ARITH.md section 3; part of lemma G's semantic chain).
* `balZ_modEq`, `balZ_bounds`, `balZ_congr`: the balanced residue is congruent to its argument, lies in
  [-(m-1)/2, (m-1)/2] for odd m, and depends only on the residue class.
* `dvd_congr`: a modulus divides X exactly when it divides any X' congruent to X.
* `prod_tests`, `exdiv_tests`, `divrem_tests`, `sum_tests`: for numbers below 10^9, the eight tests (each modulus divides a
  whole number congruent to the line's Z) together with the length cut (and the checks B != 0, R < B) hold exactly when the
  line's equation holds (TM.Arith.Numbers: prod_iff, exdiv_iff, divrem_iff, sum_iff).
* `balZ_prod`, `balZ_exdiv`, `balZ_divrem`: the numbers layer 14 tests, r x_X + x_L with r = bal(B), are congruent to the
  line's Z.
-/
import TM.Arith.Ramp
import TM.Arith.Sem.Digits

namespace TM.Arith.Sem

open TM.Arith

/-! ### Balanced residues -/

/-- the balanced residue is congruent to its argument -/
theorem balZ_modEq (m : ℕ) (v : ℤ) : balZ m v ≡ v [ZMOD (m : ℤ)] := by
  unfold balZ
  split_ifs
  · have h1 : v % (m:ℤ) ≡ v [ZMOD m] := Int.mod_modEq v m
    have h2 : (m : ℤ) ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    calc v % (m:ℤ) - m ≡ v - 0 [ZMOD m] := Int.ModEq.sub h1 h2
      _ = v := by ring
  · exact Int.mod_modEq v m

/-- the balanced residue of an odd modulus lies in [-(m-1)/2, (m-1)/2] -/
theorem balZ_bounds {m : ℕ} (hm : 0 < m) (hodd : m % 2 = 1) (v : ℤ) :
    -(((m : ℤ) - 1) / 2) ≤ balZ m v ∧ balZ m v ≤ ((m : ℤ) - 1) / 2 := by
  have h0 : 0 ≤ v % (m:ℤ) := Int.emod_nonneg v (by exact_mod_cast hm.ne')
  have h1 : v % (m:ℤ) < m := Int.emod_lt_of_pos v (by exact_mod_cast hm)
  have hodd' : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  obtain ⟨t, rfl⟩ := hodd'
  unfold balZ
  generalize v % ((2 * t + 1 : ℕ) : ℤ) = r at *
  push_cast at *
  split_ifs with h <;> omega

/-- the balanced residue depends only on the residue class -/
theorem balZ_congr {m : ℕ} {v w : ℤ} (h : v ≡ w [ZMOD (m : ℤ)]) : balZ m v = balZ m w := by
  unfold balZ
  have e : v % (m : ℤ) = w % (m : ℤ) := h
  rw [e]

/-- a modulus divides X exactly when it divides any X' congruent to X -/
theorem dvd_congr {m X X' : ℤ} (h : X ≡ X' [ZMOD m]) : m ∣ X ↔ m ∣ X' := by
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun h1 => h.symm.trans h1, fun h1 => h.trans h1⟩

/-- 0 is the balanced residue exactly of the multiples -/
theorem balZ_eq_zero_iff {m : ℕ} (hm : 0 < m) (hodd : m % 2 = 1) (v : ℤ) : balZ m v = 0 ↔ (m : ℤ) ∣ v := by
  constructor
  · intro h
    have := balZ_modEq m v
    rw [h] at this
    exact Int.modEq_zero_iff_dvd.mp this.symm
  · intro h
    have e : balZ m v = balZ m 0 := balZ_congr (Int.modEq_zero_iff_dvd.mpr h)
    rw [e]
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    unfold balZ
    have ht : ¬ ((0:ℤ) % ((2 * t + 1 : ℕ) : ℤ) > (((2 * t + 1 : ℕ) : ℤ) - 1) / 2) := by
      rw [Int.zero_emod]; push_cast; omega
    rw [ite_eq_right ht, Int.zero_emod]

/-! ### The tests of the equations -/

/-- **product**: for numbers below 10^9, the cut and the eight tests of a number congruent to A B - V hold exactly when
A B = V -/
theorem prod_tests {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) (X : ℕ → ℤ)
    (hX : ∀ m ∈ moduli, X m ≡ (A : ℤ) * B - V [ZMOD (m : ℤ)]) :
    (tl A + tl B < 9 ∧ ∀ m ∈ moduli, (m : ℤ) ∣ X m) ↔ A * B = V := by
  rw [prod_iff hA hB hV]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro m hm
  exact dvd_congr (hX m hm)

/-- **exact division**: B != 0, the cut on (V, B) and the eight tests of a number congruent to V B - A hold exactly when
B != 0 and V B = A -/
theorem exdiv_tests {A B V : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hV : V < 10 ^ 9) (X : ℕ → ℤ)
    (hX : ∀ m ∈ moduli, X m ≡ (V : ℤ) * B - A [ZMOD (m : ℤ)]) :
    (B ≠ 0 ∧ tl V + tl B < 9 ∧ ∀ m ∈ moduli, (m : ℤ) ∣ X m) ↔ (B ≠ 0 ∧ V * B = A) := by
  rw [exdiv_iff hA hB hV]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro m hm
  exact dvd_congr (hX m hm)

/-- **division with remainder**: the cut on (Q, B), R < B and the eight tests of a number congruent to Q B + R - A hold
exactly when A = Q B + R and R < B -/
theorem divrem_tests {A B Q R : ℕ} (hA : A < 10 ^ 9) (hB : B < 10 ^ 9) (hQ : Q < 10 ^ 9) (hR : R < 10 ^ 9) (X : ℕ → ℤ)
    (hX : ∀ m ∈ moduli, X m ≡ (Q : ℤ) * B + R - A [ZMOD (m : ℤ)]) :
    (tl Q + tl B < 9 ∧ R < B ∧ ∀ m ∈ moduli, (m : ℤ) ∣ X m) ↔ (A = Q * B + R ∧ R < B) := by
  rw [divrem_iff hA hB hQ hR]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro m hm
  exact dvd_congr (hX m hm)

/-- **sum**: for a whole number Z below M in size, the eight tests of a number congruent to Z hold exactly when Z = 0 -/
theorem sum_tests {Z : ℤ} (hZ : |Z| < (bigM : ℤ)) (X : ℕ → ℤ) (hX : ∀ m ∈ moduli, X m ≡ Z [ZMOD (m : ℤ)]) :
    (∀ m ∈ moduli, (m : ℤ) ∣ X m) ↔ Z = 0 := by
  rw [sum_iff hZ]
  apply forall₂_congr
  intro m hm
  exact dvd_congr (hX m hm)

/-! ### What layer 14 tests -/

/-- product: x_X = bal(A), x_L = -bal(V), r = bal(B) -/
theorem balZ_prod (m : ℕ) (A B V : ℤ) : balZ m B * balZ m A + -balZ m V ≡ A * B - V [ZMOD (m : ℤ)] := by
  have h := Int.ModEq.add (Int.ModEq.mul (balZ_modEq m B) (balZ_modEq m A)) (Int.ModEq.neg (balZ_modEq m V))
  calc balZ m B * balZ m A + -balZ m V ≡ B * A + -V [ZMOD (m : ℤ)] := h
    _ = A * B - V := by ring

/-- exact division: x_X = bal(V), x_L = -bal(A), r = bal(B) -/
theorem balZ_exdiv (m : ℕ) (A B V : ℤ) : balZ m B * balZ m V + -balZ m A ≡ V * B - A [ZMOD (m : ℤ)] := by
  have h := Int.ModEq.add (Int.ModEq.mul (balZ_modEq m B) (balZ_modEq m V)) (Int.ModEq.neg (balZ_modEq m A))
  calc balZ m B * balZ m V + -balZ m A ≡ B * V + -A [ZMOD (m : ℤ)] := h
    _ = V * B - A := by ring

/-- division with remainder: x_X = bal(Q), x_L = bal(R) - bal(A), r = bal(B) -/
theorem balZ_divrem (m : ℕ) (A B Q R : ℤ) :
    balZ m B * balZ m Q + (balZ m R - balZ m A) ≡ Q * B + R - A [ZMOD (m : ℤ)] := by
  have h := Int.ModEq.add (Int.ModEq.mul (balZ_modEq m B) (balZ_modEq m Q))
    (Int.ModEq.sub (balZ_modEq m R) (balZ_modEq m A))
  calc balZ m B * balZ m Q + (balZ m R - balZ m A) ≡ B * Q + (R - A) [ZMOD (m : ℤ)] := h
    _ = Q * B + R - A := by ring

/-- the bound of a sum line: a signed sum of at most 13 numbers below 10^9, minus one more, is below M in size -/
theorem sum_bound {Z : ℤ} {V : ℕ} (hZ : |Z| ≤ 13 * (10 ^ 9 - 1)) (hV : V < 10 ^ 9) : |Z - V| < (bigM : ℤ) := by
  rw [abs_le] at hZ
  rw [abs_lt]
  simp only [bigM]
  have hV' : (V : ℤ) < 10 ^ 9 := by exact_mod_cast hV
  constructor <;> push_cast <;> omega

end TM.Arith.Sem
