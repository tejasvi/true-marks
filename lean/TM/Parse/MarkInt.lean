/-
TM.Parse.MarkInt: a MARK row in integer form, and its normalised row.

Between the layers of the parse, the row of a MARK holds 1.0 in its ten anchor columns and whole multiples z_c 2^-14 of the code
unit everywhere else (codes 1, signed slot codes -1 and 1, payload codes 2^8), with |z_c| <= 256 and the squares of the entries
outside the anchors adding up to at most 0.0356 (`IntRow`).  The norm then returns exactly 16 at the anchors and z_c 2^-10
elsewhere (`norm_int`, from TM.Parse.Norm16).
-/
import TM.Parse.Norm16

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **a MARK row in integer form**: finite, 1 at the anchors, z_c 2^-14 elsewhere, |z_c| <= 256, within the norm budget -/
structure IntRow (y : Fin 2560 → B16) (z : Fin 2560 → ℤ) : Prop where
  fin : ∀ c, (y c).fin
  at_anc : ∀ c : Fin 2560, c.val ∈ TM.Parse.anc → (y c).val = 1
  at_code : ∀ c : Fin 2560, c.val ∉ TM.Parse.anc → (y c).val = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)
  small : ∀ c, |z c| ≤ 256
  budget : restSq y ≤ 356 / 10000

/-- a finite bf16 number of size at least 2^-125 has exponent field at least 2 -/
theorem ex_ge_two {b : B16} (h : (2:ℝ) ^ (-125:ℤ) ≤ |b.val|) : 2 ≤ b.ex := by
  by_contra hlt
  push Not at hlt
  have hfr := b.fr_lt
  have hmag : b.mag ≤ 255 := by
    unfold B16.mag
    have e : b.ex - 1 = 0 := by omega
    rw [e, pow_zero, mul_one]
    split_ifs <;> omega
  have habs : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val
    rw [abs_mul, abs_of_pos unit_pos, ← Int.cast_abs, B16.abs_ival, Int.cast_natCast]
  rw [habs] at h
  have h1 : (b.mag : ℝ) ≤ 255 := by exact_mod_cast hmag
  have h2 : (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ 255 * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right h1 unit_pos.le
  have h3 : (255:ℝ) * (2:ℝ) ^ (-133:ℤ) < (2:ℝ) ^ (-125:ℤ) := by
    have e : (2:ℝ) ^ (-125:ℤ) = 256 * (2:ℝ) ^ (-133:ℤ) := by
      rw [show (-125:ℤ) = 8 + (-133) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [e]
    have := unit_pos
    linarith
  linarith

/-- every whole number z with |z| <= 256 times 2^e (-133 <= e <= 119) is a finite bf16 number; for z ≠ 0 and e >= -125 it has
exponent field at least 2 -/
theorem exists_code (z : ℤ) (hz : |z| ≤ 256) (e : ℤ) (he : -125 ≤ e) (he' : e ≤ 119) (h0 : z ≠ 0) :
    ∃ b : B16, b.fin ∧ 2 ≤ b.ex ∧ b.val = (z : ℝ) * (2:ℝ) ^ e := by
  obtain ⟨b, hb1, hb2⟩ := B16.exists_val z e hz (by omega) he'
  refine ⟨b, hb1, ex_ge_two ?_, hb2⟩
  rw [hb2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ e)]
  have hz1 : (1:ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  calc (2:ℝ) ^ (-125:ℤ) ≤ (2:ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * (2:ℝ) ^ e := (one_mul _).symm
    _ ≤ |(z : ℝ)| * (2:ℝ) ^ e := mul_le_mul_of_nonneg_right hz1 (by positivity)

/-- the bf16 number 16 -/
theorem exists_16 : ∃ b : B16, b.fin ∧ 2 ≤ b.ex ∧ b.val = 16 := by
  obtain ⟨b, h1, h2, h3⟩ := exists_code 1 (by norm_num) 4 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨b, h1, h2, by rw [h3]; norm_num⟩

/-- **the normalised row of a MARK row in integer form**: 16 at the anchors, z_c 2^-10 elsewhere -/
theorem norm_int (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    {w : Fin 2560 → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1) {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    {z : Fin 2560 → ℤ} (hx : IntRow (x p) z) (c : Fin 2560) :
    (K.norm w x p c).fin ∧
      (K.norm w x p c).val = if c.val ∈ anc then 16 else (z c : ℝ) * (2:ℝ) ^ (-10:ℤ) := by
  obtain ⟨h1, h2, h3⟩ := norm16 hK heps hd hw x p hx.fin hx.at_anc hx.budget c
  refine ⟨h1, ?_⟩
  by_cases hc : c.val ∈ anc
  · rw [if_pos hc]
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_16
    rw [h3 b hb1 hb2 (by rw [hx.at_anc c hc, hb3]; norm_num), hb3]
  · rw [if_neg hc]
    by_cases hz : z c = 0
    · rw [h2 (by rw [hx.at_code c hc, hz]; simp), hz]; simp
    · obtain ⟨b, hb1, hb2, hb3⟩ := exists_code (z c) (hx.small c) (-10) (by norm_num) (by norm_num) hz
      rw [h3 b hb1 hb2 (by
        rw [hx.at_code c hc, hb3, mul_assoc]
        congr 1
        rw [show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
        norm_num), hb3]

end TM.Parse
