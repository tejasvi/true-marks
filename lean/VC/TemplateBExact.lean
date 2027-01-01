/-
VC.TemplateBExact: a copy, for the own token of a class gate, of the earlier stage's lemmas that a normalised entry is known bit for
bit (NetSem2.Exact3 of the R1 tree: rho_bounds, known_entry16, rms_known, here rho_bounds3, known_entry16x, rms_known3), so that the vc
tree builds without that tree.
Source: the earlier work's lean/cert4b/r1/src/NetSem2/Exact3.lean, sha256 d8aa7b01990a8d4e021d59d6920fb2b12f93a340e317c554f82fca68921cc06c (bodies unchanged, names renamed).
Below the copy, new and not from that file: mag_out_gap, round_known_out, out_side, known_entry16_out, rms_known3_out (an entry just
beyond a power of two, rounded with the outer gap).
-/
import NetSem2.Contract3
import NetSem.Bridge

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC.TB

theorem rho_bounds3 {κ : Type} [Fintype κ] (x : κ → B16) {n en ed : ℕ} (hc : Fintype.card κ = n) (hn : 0 < n) (hed : 0 < ed) (R : ℤ)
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
theorem known_entry16x {e b : B16} {ρ : ℝ} {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ ρ) (h2 : ρ ≤ (R + 1 : ℝ) / 2 ^ 40) (hb : b.fin)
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
theorem rms_known3 {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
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
  exact known_entry16x hR h1 h2 hb hex hc ht' hr

/-! ## Below the copy (new): an entry just beyond a power of two, rounded with the outer gap -/

/-- a magnitude larger than that of a normal number b is larger by at least one unit of b's binade -/
theorem mag_out_gap (r b : B16) (hex : 2 ≤ b.ex) (h : b.mag < r.mag) : b.mag + 2 ^ (b.ex - 1) ≤ r.mag := by
  have hbf := b.fr_lt
  have hbm : b.mag = (128 + b.fr) * 2 ^ (b.ex - 1) := by
    unfold B16.mag
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  obtain ⟨m, k, hmk, hm, -⟩ := r.mag_shape
  have hk : b.ex - 1 ≤ k := by
    by_contra hk0
    have hk : k < b.ex - 1 := by omega
    have hp : 0 < 2 ^ k := by positivity
    have h1 : r.mag < 2 ^ k * 256 := by
      rw [hmk]
      have : m < 256 := by omega
      nlinarith
    have h2 : 2 ^ k * 256 ≤ 128 * 2 ^ (b.ex - 1) := by
      have : 2 ^ (k + 1) ≤ 2 ^ (b.ex - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this
      linarith
    have h3 : 128 * 2 ^ (b.ex - 1) ≤ b.mag := by rw [hbm]; exact Nat.mul_le_mul (by omega) le_rfl
    linarith
  have hd1 : 2 ^ (b.ex - 1) ∣ r.mag := by
    rw [hmk]; exact Dvd.dvd.mul_left (pow_dvd_pow 2 hk) m
  have hd2 : 2 ^ (b.ex - 1) ∣ b.mag := by rw [hbm]; exact dvd_mul_left _ _
  obtain ⟨a1, ha1⟩ := hd1
  obtain ⟨a2, ha2⟩ := hd2
  rw [ha1, ha2] at h ⊢
  have : a2 < a1 := lt_of_mul_lt_mul_left h (Nat.zero_le _)
  calc 2 ^ (b.ex - 1) * a2 + 2 ^ (b.ex - 1) = 2 ^ (b.ex - 1) * (a2 + 1) := by ring
    _ ≤ 2 ^ (b.ex - 1) * a1 := Nat.mul_le_mul le_rfl (by omega)

/-- **a value beyond b (same sign, farther from 0) by less than half a unit of b's binade rounds to b** -/
theorem round_known_out {b r : B16} {s : ℝ} (hb : b.fin) (hex : 2 ≤ b.ex) (hr : IsRound s r)
    (hside : (0 < b.ival ∧ b.val ≤ s) ∨ (b.ival < 0 ∧ s ≤ b.val))
    (h : 2 * |s - b.val| < (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ)) : r.val = b.val := by
  by_contra hne
  have h3 := hr.2 b hb
  have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := unit_pos
  have hv : ∀ a : B16, a.val = a.ival * (2:ℝ) ^ (-133:ℤ) := fun a => rfl
  have habs : ∀ a : B16, |a.ival| = (a.mag : ℤ) := fun a => B16.abs_ival a
  rcases hside with ⟨hbp, hbs⟩ | ⟨hbn, hbs⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- r below b: farther from s than b is
      have : |s - b.val| < |s - r.val| := by
        rw [abs_of_nonneg (show 0 ≤ s - r.val by linarith), abs_of_nonneg (show 0 ≤ s - b.val by linarith)]
        linarith
      linarith
    · -- r above b: at least one unit of b's binade above b
      have hi : b.ival < r.ival := by
        have h4 : (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) < (r.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) := hgt
        exact_mod_cast lt_of_mul_lt_mul_right h4 hu.le
      have h1 := habs b
      have h2 := habs r
      rw [abs_of_pos hbp] at h1
      rw [abs_of_pos (show 0 < r.ival by omega)] at h2
      have hbm : b.mag < r.mag := by omega
      have hival : b.ival + 2 ^ (b.ex - 1) ≤ r.ival := by
        have h4 : ((b.mag + 2 ^ (b.ex - 1) : ℕ) : ℤ) ≤ (r.mag : ℤ) := by exact_mod_cast mag_out_gap r b hex hbm
        push_cast at h4
        linarith
      have hrv : b.val + (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ) ≤ r.val := by
        have h4 : ((b.ival + 2 ^ (b.ex - 1) : ℤ) : ℝ) ≤ (r.ival : ℝ) := by exact_mod_cast hival
        push_cast at h4
        have h5 := mul_le_mul_of_nonneg_right h4 hu.le
        rw [hv b, hv r]; linarith
      have h6 : r.val - s ≤ |s - r.val| := by rw [abs_sub_comm]; exact le_abs_self _
      have h7 : |s - b.val| = s - b.val := abs_of_nonneg (by linarith)
      rw [h7] at h3 h
      linarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- r below b (farther from 0): at least one unit of b's binade below b
      have hi : r.ival < b.ival := by
        have h4 : (r.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) < (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) := hlt
        exact_mod_cast lt_of_mul_lt_mul_right h4 hu.le
      have h1 := habs b
      have h2 := habs r
      rw [abs_of_neg hbn] at h1
      rw [abs_of_neg (show r.ival < 0 by omega)] at h2
      have hbm : b.mag < r.mag := by omega
      have hival : r.ival ≤ b.ival - 2 ^ (b.ex - 1) := by
        have h4 : ((b.mag + 2 ^ (b.ex - 1) : ℕ) : ℤ) ≤ (r.mag : ℤ) := by exact_mod_cast mag_out_gap r b hex hbm
        push_cast at h4
        linarith
      have hrv : r.val ≤ b.val - (2:ℝ) ^ (b.ex - 1) * (2:ℝ) ^ (-133:ℤ) := by
        have h4 : (r.ival : ℝ) ≤ ((b.ival - 2 ^ (b.ex - 1) : ℤ) : ℝ) := by exact_mod_cast hival
        push_cast at h4
        have h5 := mul_le_mul_of_nonneg_right h4 hu.le
        rw [hv b, hv r]; linarith
      have h6 : s - r.val ≤ |s - r.val| := le_abs_self _
      have h7 : |s - b.val| = b.val - s := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [h7] at h3 h
      linarith
    · -- r above b: farther from s than b is
      have : |s - b.val| < |s - r.val| := by
        rw [abs_sub_comm s r.val, abs_sub_comm s b.val, abs_of_nonneg (show 0 ≤ r.val - s by linarith),
          abs_of_nonneg (show 0 ≤ b.val - s by linarith)]
        linarith
      linarith

/-- the side of b on which the norm's exact value lies, from whole numbers: beyond b (same sign, farther from 0) -/
theorem out_side {e b : B16} {ρ : ℝ} {R : ℤ} (hR : 0 < R) (hρ : 0 < ρ) (h2 : ρ ≤ (R + 1 : ℝ) / 2 ^ 40)
    (hfar : (0 < b.ival ∧ b.ival * (R + 1) * 65536 ≤ e.ival * 2 ^ 40 * 65535) ∨
      (b.ival < 0 ∧ e.ival * 2 ^ 40 * 65535 ≤ b.ival * (R + 1) * 65536))
    {s : ℝ} (hs : |s - e.val / ρ| ≤ |e.val / ρ| / 65536) :
    (0 < b.ival ∧ b.val ≤ s) ∨ (b.ival < 0 ∧ s ≤ b.val) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hu0 : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := unit_pos
  have hv : ∀ a : B16, a.val = a.ival * (2:ℝ) ^ (-133:ℤ) := fun a => rfl
  have h40 : (0:ℝ) < 2 ^ 40 := by positivity
  rcases hfar with ⟨hbp, hf⟩ | ⟨hbn, hf⟩
  · left
    refine ⟨hbp, ?_⟩
    have hf' : (b.ival : ℝ) * (R + 1) * 65536 ≤ (e.ival : ℝ) * 2 ^ 40 * 65535 := by exact_mod_cast hf
    have hbR : (0:ℝ) < b.ival := by exact_mod_cast hbp
    have hbR1 : (0:ℝ) < (b.ival : ℝ) * (R + 1) := mul_pos hbR (by linarith)
    have hep : (0:ℝ) < e.ival := by
      by_contra hcon0
      have hcon := not_lt.mp hcon0
      linarith
    have hqp : 0 < e.val / ρ := by rw [hv e]; exact div_pos (mul_pos hep hu0) hρ
    have hqlb : b.val * 65536 ≤ e.val / ρ * 65535 := by
      rw [hv e, hv b, div_mul_eq_mul_div, le_div_iff₀ hρ]
      have k1 : (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ρ ≤
          (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ((R + 1) / 2 ^ 40) :=
        mul_le_mul_of_nonneg_left h2 (mul_pos (mul_pos hbR hu0) (by norm_num)).le
      have k2 : (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ((R + 1) / 2 ^ 40) ≤ (e.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65535 := by
        rw [mul_div_assoc', div_le_iff₀ h40]
        have := mul_le_mul_of_nonneg_right hf' hu0.le
        linarith
      exact k1.trans k2
    rw [abs_of_pos hqp] at hs
    have := (abs_le.mp hs).1
    linarith
  · right
    refine ⟨hbn, ?_⟩
    have hf' : (e.ival : ℝ) * 2 ^ 40 * 65535 ≤ (b.ival : ℝ) * (R + 1) * 65536 := by exact_mod_cast hf
    have hbR : (b.ival : ℝ) < 0 := by exact_mod_cast hbn
    have hbR1 : (b.ival : ℝ) * (R + 1) < 0 := mul_neg_of_neg_of_pos hbR (by linarith)
    have hen : (e.ival : ℝ) < 0 := by
      by_contra hcon0
      have hcon := not_lt.mp hcon0
      linarith
    have hqn : e.val / ρ < 0 := by rw [hv e]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hen hu0) hρ
    have hqub : e.val / ρ * 65535 ≤ b.val * 65536 := by
      rw [hv e, hv b, div_mul_eq_mul_div, div_le_iff₀ hρ]
      have k1 : (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ((R + 1) / 2 ^ 40) ≤
          (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ρ :=
        mul_le_mul_of_nonpos_left h2 (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hbR hu0) (by norm_num)).le
      have k2 : (e.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65535 ≤ (b.ival : ℝ) * (2:ℝ) ^ (-133:ℤ) * 65536 * ((R + 1) / 2 ^ 40) := by
        rw [mul_div_assoc', le_div_iff₀ h40]
        have := mul_le_mul_of_nonneg_right hf' hu0.le
        linarith
      exact k2.trans k1
    rw [abs_of_neg hqn] at hs
    have := (abs_le.mp hs).2
    linarith

/-- the normalised value of a known entry just beyond a power of two is known bit for bit (outer gap, tight clause) -/
theorem known_entry16_out {e b : B16} {ρ : ℝ} {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ ρ) (h2 : ρ ≤ (R + 1 : ℝ) / 2 ^ 40)
    (hb : b.fin) (hex : 2 ≤ b.ex)
    (hc : 2 * (65536 * max |e.ival * 2 ^ 40 - b.ival * R| |e.ival * 2 ^ 40 - b.ival * (R + 1)| + |e.ival| * 2 ^ 40) <
      2 ^ (b.ex - 1) * R * 65536)
    (hfar : (0 < b.ival ∧ b.ival * (R + 1) * 65536 ≤ e.ival * 2 ^ 40 * 65535) ∨
      (b.ival < 0 ∧ e.ival * 2 ^ 40 * 65535 ≤ b.ival * (R + 1) * 65536))
    {s : ℝ} {r : B16} (hs : |s - e.val / ρ| ≤ |e.val / ρ| / 65536) (hr : IsRound s r) : r.val = b.val := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) h1
  apply round_known_out hb hex hr (out_side hR hρ h2 hfar hs)
  set u := (2:ℝ) ^ (-133:ℤ) with hu
  have hu0 : 0 < u := unit_pos
  have hv : ∀ a : B16, a.val = a.ival * u := fun a => rfl
  have hc' : 2 * (65536 * max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)| + |(e.ival:ℝ)| * 2 ^ 40) <
      (2:ℝ) ^ (b.ex - 1) * R * 65536 := by exact_mod_cast hc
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
  have h7 : 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) < (2:ℝ) ^ (b.ex - 1) * R := by
    have key : ∀ M E G : ℝ, 2 * (65536 * M + E) < G * 65536 → 2 * (E / 65536 + M) < G := by intro M E G h; linarith
    exact key _ _ _ hc'
  have hlg : (0:ℝ) ≤ (2:ℝ) ^ (b.ex - 1) := by positivity
  calc 2 * |s - b.val| ≤ 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|) * u / (ρ * 2 ^ 40)) := by linarith
    _ = 2 * ((|(e.ival:ℝ)| * 2 ^ 40 / 65536 + max |(e.ival:ℝ) * 2 ^ 40 - b.ival * R| |(e.ival:ℝ) * 2 ^ 40 - b.ival * (R + 1)|)) * u / (ρ * 2 ^ 40) := by ring
    _ < (2:ℝ) ^ (b.ex - 1) * R * u / (ρ * 2 ^ 40) := by
        apply div_lt_div_of_pos_right _ (by positivity); exact mul_lt_mul_of_pos_right h7 hu0
    _ ≤ (2:ℝ) ^ (b.ex - 1) * u := by
        rw [div_le_iff₀ (by positivity)]
        have a1 : (R:ℝ) ≤ ρ * 2 ^ 40 := by rwa [div_le_iff₀ (by positivity)] at h1
        have := mul_le_mul_of_nonneg_left a1 (mul_nonneg hlg hu0.le)
        linarith

/-- under contract v3: rms_known3 for an entry just beyond a power of two (outer gap) -/
theorem rms_known3_out {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    {R : ℤ} (hR : 0 < R) (h1 : (R:ℝ) / 2 ^ 40 ≤ rho eps (x i)) (h2 : rho eps (x i) ≤ (R + 1 : ℝ) / 2 ^ 40) {b : B16} (hb : b.fin)
    (hex : 2 ≤ b.ex)
    (hc : 2 * (65536 * max |(x i c).ival * 2 ^ 40 - b.ival * R| |(x i c).ival * 2 ^ 40 - b.ival * (R + 1)| + |(x i c).ival| * 2 ^ 40) <
      2 ^ (b.ex - 1) * R * 65536)
    (hfar : (0 < b.ival ∧ b.ival * (R + 1) * 65536 ≤ (x i c).ival * 2 ^ 40 * 65535) ∨
      (b.ival < 0 ∧ (x i c).ival * 2 ^ 40 * 65535 ≤ b.ival * (R + 1) * 65536))
    (hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho eps (x i)|) :
    (K.rms x i c).val = b.val := by
  obtain ⟨t, ht, hr⟩ := hK.rms_tight x i hsz hfin hbig c hnormal
  have ht' : |t - (x i c).val / rho eps (x i)| ≤ |(x i c).val / rho eps (x i)| / 65536 := by
    have : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
    rw [this] at ht; linarith
  exact known_entry16_out hR h1 h2 hb hex hc hfar ht' hr

end VC.TB
