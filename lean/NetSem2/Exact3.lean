/-
NetSem2.Exact3: normalised entries known bit for bit, for any row length and any rational eps, under contract v3.
The scale rho of a row is bracketed between two neighbouring multiples of 2^-40 by whole-number facts (`rho_bounds`); then the
tight norm clause (2^-16) and a whole-number check per entry give the stored result exactly (`rms_known`). Generalises stage one's
`rho_two` (64 entries, eps = 10^-6) and `known_entry` (2^-14).
-/
import NetSem2.Contract3
import NetSem.Bridge

open scoped BigOperators
open B16 NetSem

namespace NetSem2

/-- scale of a row between two neighbouring multiples of 2^-40, from whole numbers (row length n, eps = en / ed) -/
theorem rho_bounds {κ : Type} [Fintype κ] (x : κ → B16) {n en ed : ℕ} (hc : Fintype.card κ = n) (hn : 0 < n) (hed : 0 < ed) (R : ℤ)
    (hR : 0 ≤ R)
    (h1 : R ^ 2 * 2 ^ 186 * ((n : ℤ) * ed) ≤ (∑ c, (x c).ival ^ 2) * ed + (n : ℤ) * en * 2 ^ 266)
    (h2 : (∑ c, (x c).ival ^ 2) * ed + (n : ℤ) * en * 2 ^ 266 ≤ (R + 1) ^ 2 * 2 ^ 186 * ((n : ℤ) * ed)) :
    (R : ℝ) / 2 ^ 40 ≤ rho ((en : ℝ) / ed) x ∧ rho ((en : ℝ) / ed) x ≤ (R + 1 : ℝ) / 2 ^ 40 := by
  have hed' : (0:ℝ) < ed := by exact_mod_cast hed
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have heps : (0:ℝ) ≤ (en : ℝ) / ed := by positivity
  set S := ∑ c, (x c).ival ^ 2 with hS
  have hsq : ∑ c, (x c).val ^ 2 = (S : ℝ) * (2:ℝ) ^ (-266:ℤ) := by rw [hS]; exact sumsq x
  have hS0 : (0:ℝ) ≤ S := by
    have : (0:ℤ) ≤ S := Finset.sum_nonneg fun c _ => sq_nonneg _
    exact_mod_cast this
  -- rho^2 * (n * ed * 2^266) = S * ed + n * en * 2^266
  have hrho2 : rho ((en : ℝ) / ed) x ^ 2 * ((n : ℝ) * ed * 2 ^ 266) = (S : ℝ) * ed + n * en * 2 ^ 266 := by
    unfold rho
    rw [Real.sq_sqrt (by
      have : (0:ℝ) ≤ (∑ c, (x c).val ^ 2) / Fintype.card κ := by positivity
      linarith)]
    rw [hsq, hc]
    have e266 : (2:ℝ) ^ (-266:ℤ) * 2 ^ 266 = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    field_simp
  have hp : 0 ≤ rho ((en : ℝ) / ed) x := Real.sqrt_nonneg _
  have hR0 : (0:ℝ) ≤ R := by exact_mod_cast hR
  have h1' : (R:ℝ) ^ 2 * 2 ^ 186 * ((n : ℝ) * ed) ≤ (S:ℝ) * ed + n * en * 2 ^ 266 := by exact_mod_cast h1
  have h2' : (S:ℝ) * ed + n * en * 2 ^ 266 ≤ ((R:ℝ) + 1) ^ 2 * 2 ^ 186 * ((n : ℝ) * ed) := by exact_mod_cast h2
  have hk : (0:ℝ) < (n : ℝ) * ed * 2 ^ 266 := by positivity
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hp (two_ne_zero)).mp
    apply le_of_mul_le_mul_right _ hk
    rw [hrho2]; refine le_trans (le_of_eq ?_) h1'
    rw [div_pow]; field_simp
  · apply (pow_le_pow_iff_left₀ hp (by positivity) (two_ne_zero)).mp
    apply le_of_mul_le_mul_right _ hk
    rw [hrho2]; refine h2'.trans (le_of_eq ?_)
    rw [div_pow]; field_simp

/-- the normalised value of a known entry is known bit for bit, with the tight clause (relative error at most 2^-16) -/
theorem known_entry16 {e b : B16} {ρ : ℝ} {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ ρ) (h2 : ρ ≤ (R + 1 : ℝ) / 2 ^ 40) (hb : b.fin)
    (hex : 2 ≤ b.ex)
    (hc : 2 * (65536 * max |e.ival * 2 ^ 40 - b.ival * R| |e.ival * 2 ^ 40 - b.ival * (R + 1)| + |e.ival| * 2 ^ 40) < lgap b * R * 65536)
    {s : ℝ} {r : B16} (hs : |s - e.val / ρ| ≤ |e.val / ρ| / 65536) (hr : IsRound s r) : r.val = b.val := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h1
  apply round_known hb hex hr
  set u := (2:ℝ) ^ (-133:ℤ) with hu
  have hu0 : 0 < u := unit_pos
  have hv : ∀ a : B16, a.val = a.ival * u := fun a => rfl
  have hc' : 2 * (65536 * max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| + |(e.ival:ℝ)| * 2 ^ 40) <
      lgap b * R * 65536 := by exact_mod_cast hc
  have hm : |(e.ival:ℝ) * 2 ^ 40 - b.ival * (ρ * 2 ^ 40)| ≤ max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| := by
    have a1 : (R:ℝ) ≤ ρ * 2 ^ 40 := by rwa [div_le_iff₀ (by positivity)] at h1
    have a2 : ρ * 2 ^ 40 ≤ R + 1 := by rwa [le_div_iff₀ (by positivity)] at h2
    rcases le_total 0 (b.ival:ℝ) with hb0 | hb0
    · rw [max_comm]; exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
    · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  have h3 : |e.val / ρ - b.val| = |(e.ival:ℝ) * 2 ^ 40 - b.ival * (ρ * 2 ^ 40)| * u / (ρ * 2 ^ 40) := by
    have : e.val / ρ - b.val = ((e.ival:ℝ) * 2 ^ 40 - b.ival * (ρ * 2 ^ 40)) * u / (ρ * 2 ^ 40) := by
      rw [hv e, hv b]; field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos (show 0 < ρ * 2 ^ 40 by positivity)]
  have h4 : |e.val / ρ| = |(e.ival:ℝ)| * 2 ^ 40 * u / (ρ * 2 ^ 40) := by
    rw [hv e, abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hρ]; field_simp
  have h5 := abs_sub_le s (e.val / ρ) b.val
  have h6 : |s - b.val| ≤ (|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|) * u / (ρ * 2 ^ 40) := by
    refine h5.trans ?_
    rw [h3]; rw [h4] at hs
    have : |(e.ival:ℝ) * 2 ^ 40 - b.ival * (ρ * 2 ^ 40)| * u / (ρ * 2 ^ 40) ≤
        max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| * u / (ρ * 2 ^ 40) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hu0.le) (by positivity)
    calc _ ≤ |(e.ival:ℝ)| * 2 ^ 40 * u / (ρ * 2 ^ 40) / 65536 + _ := add_le_add hs this
      _ = _ := by ring
  have h7 : 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) < lgap b * R := by
    have key : ∀ M E G : ℝ, 2 * (65536 * M + E) < G * 65536 → 2 * (E / 65536 + M) < G := by intro M E G h; linarith
    exact key _ _ _ hc'
  have hlg : (0:ℝ) ≤ lgap b := by unfold lgap; split_ifs <;> positivity
  calc 2 * |s - b.val| ≤ 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|) * u / (ρ * 2 ^ 40)) := by linarith
    _ = 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) * u / (ρ * 2 ^ 40) := by ring
    _ < lgap b * R * u / (ρ * 2 ^ 40) := by
        apply div_lt_div_of_pos_right _ (by positivity); exact mul_lt_mul_of_pos_right h7 hu0
    _ ≤ lgap b * u := by
        rw [div_le_iff₀ (by positivity)]
        have a1 : (R:ℝ) ≤ ρ * 2 ^ 40 := by rwa [div_le_iff₀ (by positivity)] at h1
        have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hlg hu0.le)
        linarith

/-- under contract v3: a norm output is known bit for bit from whole-number facts about the row (its scale bracket R) and the entry -/
theorem rms_known {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ rho eps (x i)) (h2 : rho eps (x i) ≤ (R + 1 : ℝ) / 2 ^ 40) {b : B16} (hb : b.fin)
    (hex : 2 ≤ b.ex)
    (hc : 2 * (65536 * max |(x i c).ival * 2 ^ 40 - b.ival * R| |(x i c).ival * 2 ^ 40 - b.ival * (R + 1)| + |(x i c).ival| * 2 ^ 40) <
      lgap b * R * 65536) (hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)|) :
    (K.rms x i c).val = b.val := by
  obtain ⟨t, ht, hr⟩ := hK.rms_tight x i hsz hfin hbig c hnormal
  have ht' : |t - (x i c).val / rho eps (x i)| ≤ |(x i c).val / rho eps (x i)| / 65536 := by
    have : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
    rw [this] at ht; linarith
  exact known_entry16 hR h1 h2 hb hex hc ht' hr

end NetSem2
