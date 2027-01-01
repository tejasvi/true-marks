/-
NetSem.Bridge: from facts about whole numbers, which the kernel can check, to the real-number conditions of the theorems.
-/
import NetSem.Rot

open scoped BigOperators
open B16

set_option exponentiation.threshold 600

namespace NetSem

theorem val_int {a : B16} {z : ℤ} {n : ℕ} (h : a.ival = z * 2 ^ n) : a.val = z * (2:ℝ) ^ ((n:ℤ) - 133) := by
  unfold B16.val; rw [h, show ((n:ℤ) - 133) = (n:ℤ) + (-133) by ring, zpow_add₀ two_ne, zpow_natCast]; push_cast; ring

theorem abs_val_le {a : B16} {n : ℕ} (h : |a.ival| ≤ 2 ^ n) : |a.val| ≤ (2:ℝ) ^ ((n:ℤ) - 133) := by
  unfold B16.val
  rw [abs_mul, abs_of_pos unit_pos, show ((n:ℤ) - 133) = (n:ℤ) + (-133) by ring, zpow_add₀ two_ne, zpow_natCast]
  have : |(a.ival : ℝ)| ≤ 2 ^ n := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this unit_pos.le

theorem unit_sq : (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ) = (2:ℝ) ^ (-266:ℤ) := by rw [← zpow_add₀ two_ne]; norm_num

theorem sum2 {κ : Type} [Fintype κ] (a b : κ → B16) :
    ∑ i, (a i).val * (b i).val = ((∑ i, (a i).ival * (b i).ival : ℤ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  unfold B16.val; rw [← unit_sq]; ring

theorem sum2abs {κ : Type} [Fintype κ] (a b : κ → B16) :
    ∑ i, |(a i).val * (b i).val| = ((∑ i, |(a i).ival * (b i).ival| : ℤ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  have : (a i).val * (b i).val = (a i).ival * (b i).ival * (2:ℝ) ^ (-266:ℤ) := by unfold B16.val; rw [← unit_sq]; ring
  rw [this, abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ (-266:ℤ) by positivity)]

theorem sum1abs {κ : Type} [Fintype κ] (a : κ → B16) : ∑ i, |(a i).val| = ((∑ i, |(a i).ival| : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  unfold B16.val; rw [abs_mul, abs_of_pos unit_pos]

theorem sumsq {κ : Type} [Fintype κ] (a : κ → B16) : ∑ i, (a i).val ^ 2 = ((∑ i, (a i).ival ^ 2 : ℤ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
  push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  unfold B16.val; rw [← unit_sq]; ring

/-- smallest distance (in units of 2^-133) from a normal number to any other number -/
def lgap (b : B16) : ℤ := if b.fr = 0 then 2 ^ (b.ex - 2) else 2 ^ (b.ex - 1)

theorem ival_lgap (b b' : B16) (hex : 2 ≤ b.ex) (h : b.ival ≠ b'.ival) : lgap b ≤ |b.ival - b'.ival| := by
  have hfr := b.fr_lt
  obtain ⟨k, hk⟩ : ∃ k, b.ex = k + 2 := ⟨b.ex - 2, by omega⟩
  have hb : (b.mag : ℤ) = (128 + b.fr) * 2 * 2 ^ k := by
    unfold B16.mag; rw [ite_eq_right (by omega), hk, show k + 2 - 1 = k + 1 by omega, pow_succ]; push_cast; ring
  have hp : (0:ℤ) < 2 ^ k := by positivity
  have hlg : lgap b ≤ 2 * 2 ^ k ∧ (b.fr = 0 → lgap b = 2 ^ k) := by
    unfold lgap; rw [hk]
    constructor
    · split_ifs
      · rw [show k + 2 - 2 = k by omega]; linarith
      · rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; linarith
    · intro h0; rw [ite_eq_left h0, show k + 2 - 2 = k by omega]
  have hfr0 : (0:ℤ) ≤ b.fr := by positivity
  have hb'0 : (0:ℤ) ≤ b'.mag := by positivity
  have hbig : lgap b ≤ b.mag := by rw [hb]; nlinarith [hlg.1]
  by_cases hs : b.neg = b'.neg
  · have hm : (b.mag : ℤ) ≠ b'.mag := by
      intro hh; apply h; unfold B16.ival; rw [hs]; split_ifs <;> rw [hh]
    have e : |b.ival - b'.ival| = |(b.mag : ℤ) - b'.mag| := by
      unfold B16.ival; rw [hs]; split_ifs
      · rw [show -(b.mag : ℤ) - -(b'.mag : ℤ) = -((b.mag : ℤ) - b'.mag) by ring, abs_neg]
      · rfl
    rw [e]
    obtain ⟨m', k', hb', hm', _⟩ := b'.mag_shape
    have hb'' : (b'.mag : ℤ) = m' * 2 ^ k' := by rw [hb']; push_cast; ring
    have hm'z : (m' : ℤ) ≤ 255 := by exact_mod_cast hm'
    rcases le_or_gt (k + 1) k' with hle | hlt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
      have e1 : (b.mag : ℤ) - b'.mag = ((128 + b.fr) - m' * 2 ^ j) * (2 * 2 ^ k) := by rw [hb, hb'', pow_add, pow_succ]; ring
      rw [e1] ; rw [abs_mul, abs_of_pos (show (0:ℤ) < 2 * 2 ^ k by positivity)]
      have h0 : (128 + (b.fr:ℤ)) - m' * 2 ^ j ≠ 0 := by
        intro hh; apply hm
        have : (b.mag : ℤ) - b'.mag = 0 := by rw [e1, hh, zero_mul]
        linarith
      have h1 := Int.one_le_abs h0
      nlinarith [hlg.1]
    · have h2 : (2:ℤ) ^ k' ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (b'.mag : ℤ) ≤ 255 * 2 ^ k := by rw [hb'']; nlinarith [show (0:ℤ) ≤ m' by positivity]
      have h4 : lgap b ≤ (b.mag : ℤ) - b'.mag := by
        rw [hb] at *
        rcases Nat.eq_zero_or_pos b.fr with h0 | h0
        · rw [hlg.2 h0, h0]; push_cast; linarith
        · have : (1:ℤ) ≤ b.fr := by exact_mod_cast h0
          nlinarith [hlg.1]
      exact h4.trans (le_abs_self _)
  · have e : |b.ival - b'.ival| = (b.mag : ℤ) + b'.mag := by
      unfold B16.ival
      cases hb1 : b.neg <;> cases hb2 : b'.neg <;> simp [hb1, hb2] at hs ⊢
      · positivity
      · rw [show -(b.mag : ℤ) - (b'.mag : ℤ) = -((b.mag : ℤ) + b'.mag) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [e]; linarith

/-- a value closer to `b` than half of its smallest gap rounds to `b` -/
theorem round_known {b r : B16} {s : ℝ} (hb : b.fin) (hex : 2 ≤ b.ex) (hr : IsRound s r)
    (h : 2 * |s - b.val| < lgap b * (2:ℝ) ^ (-133:ℤ)) : r.val = b.val := by
  by_contra hne
  have hi : b.ival ≠ r.ival := fun hh => hne (by unfold B16.val; rw [hh])
  have h1 : (lgap b : ℝ) ≤ |(b.ival : ℝ) - r.ival| := by exact_mod_cast ival_lgap b r hex hi
  have h2 : (lgap b : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ |b.val - r.val| := by
    unfold B16.val; rw [← sub_mul, abs_mul, abs_of_pos unit_pos]; exact mul_le_mul_of_nonneg_right h1 unit_pos.le
  have h3 := hr.2 b hb
  have h4 : |b.val - r.val| ≤ |s - b.val| + |s - r.val| := by have := abs_sub_le b.val s r.val; rwa [abs_sub_comm b.val s] at this
  linarith

/-- scale of a row between two neighbouring multiples of 2^-40, from whole numbers -/
theorem rho_two {κ : Type} [Fintype κ] (x : κ → B16) (hc : Fintype.card κ = 64) (R : ℤ) (hR : 0 ≤ R)
    (h1 : R ^ 2 * 2 ^ 186 * (64 * 10 ^ 6) ≤ (∑ c, (x c).ival ^ 2) * 10 ^ 6 + 64 * 2 ^ 266)
    (h2 : (∑ c, (x c).ival ^ 2) * 10 ^ 6 + 64 * 2 ^ 266 ≤ (R + 1) ^ 2 * 2 ^ 186 * (64 * 10 ^ 6)) :
    (R:ℝ) / 2 ^ 40 ≤ rho (1 / 10 ^ 6) x ∧ rho (1 / 10 ^ 6) x ≤ (R + 1 : ℝ) / 2 ^ 40 := by
  have hp := rho_pos (eps := 1 / 10 ^ 6) (by norm_num) x
  have hs := rho_sq (eps := 1 / 10 ^ 6) (by norm_num) x
  rw [sumsq, hc] at hs
  set S := ∑ c, (x c).ival ^ 2 with hS
  have h1' : (R:ℝ) ^ 2 * 2 ^ 186 * (64 * 10 ^ 6) ≤ (S:ℝ) * 10 ^ 6 + 64 * 2 ^ 266 := by exact_mod_cast h1
  have h2' : (S:ℝ) * 10 ^ 6 + 64 * 2 ^ 266 ≤ ((R:ℝ) + 1) ^ 2 * 2 ^ 186 * (64 * 10 ^ 6) := by exact_mod_cast h2
  have e : rho (1 / 10 ^ 6) x ^ 2 * (64 * 10 ^ 6 * 2 ^ 266) = (S:ℝ) * 10 ^ 6 + 64 * 2 ^ 266 := by
    rw [hs, zpow_neg]
    have : ((2:ℝ) ^ (266:ℤ)) = 2 ^ 266 := by norm_cast
    rw [this]; push_cast; field_simp
  have hR0 : (0:ℝ) ≤ R := by exact_mod_cast hR
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) hp.le (two_ne_zero)).mp
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 64 * 10 ^ 6 * 2 ^ 266 by positivity)
    rw [e]; refine le_trans (le_of_eq ?_) h1'
    rw [div_pow]; field_simp
  · apply (pow_le_pow_iff_left₀ hp.le (by positivity) (two_ne_zero)).mp
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 64 * 10 ^ 6 * 2 ^ 266 by positivity)
    rw [e]; refine h2'.trans (le_of_eq ?_)
    rw [div_pow]; field_simp

/-- the normalised value of a known entry is known bit for bit -/
theorem known_entry {e b : B16} {ρ : ℝ} {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ ρ) (h2 : ρ ≤ (R + 1 : ℝ) / 2 ^ 40) (hb : b.fin)
    (hex : 2 ≤ b.ex)
    (hc : 2 * (16384 * max |e.ival * 2 ^ 40 - b.ival * R| |e.ival * 2 ^ 40 - b.ival * (R + 1)| + |e.ival| * 2 ^ 40) < lgap b * R * 16384)
    {s : ℝ} {r : B16} (hs : |s - e.val / ρ| ≤ |e.val / ρ| / 16384) (hr : IsRound s r) : r.val = b.val := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h1
  apply round_known hb hex hr
  set u := (2:ℝ) ^ (-133:ℤ) with hu
  have hu0 : 0 < u := unit_pos
  have hv : ∀ a : B16, a.val = a.ival * u := fun a => rfl
  have hc' : 2 * (16384 * max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| + |(e.ival:ℝ)| * 2 ^ 40) < lgap b * R * 16384 := by
    exact_mod_cast hc
  -- linear in the scale, so the larger end counts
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
  have h6 : |s - b.val| ≤ (|(e.ival:ℝ)| * 2 ^ 40 / 16384 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|) * u / (ρ * 2 ^ 40) := by
    refine h5.trans ?_
    rw [h3]; rw [h4] at hs
    have : |(e.ival:ℝ) * 2 ^ 40 - b.ival * (ρ * 2 ^ 40)| * u / (ρ * 2 ^ 40) ≤
        max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| * u / (ρ * 2 ^ 40) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hu0.le) (by positivity)
    calc _ ≤ |(e.ival:ℝ)| * 2 ^ 40 * u / (ρ * 2 ^ 40) / 16384 + _ := add_le_add hs this
      _ = _ := by ring
  have h7 : 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 16384 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) < lgap b * R := by
    have key : ∀ M E G : ℝ, 2 * (16384 * M + E) < G * 16384 → 2 * (E / 16384 + M) < G := by intro M E G h; linarith
    exact key _ _ _ hc'
  have hlg : (0:ℝ) ≤ lgap b := by unfold lgap; split_ifs <;> positivity
  calc 2 * |s - b.val| ≤ 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 16384 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|) * u / (ρ * 2 ^ 40)) := by linarith
    _ = 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 16384 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) * u / (ρ * 2 ^ 40) := by ring
    _ < lgap b * R * u / (ρ * 2 ^ 40) := by
        apply div_lt_div_of_pos_right _ (by positivity); exact mul_lt_mul_of_pos_right h7 hu0
    _ ≤ lgap b * u := by
        rw [div_le_iff₀ (by positivity)]
        have a1 : (R:ℝ) ≤ ρ * 2 ^ 40 := by rwa [div_le_iff₀ (by positivity)] at h1
        have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hlg hu0.le)
        linarith

end NetSem
