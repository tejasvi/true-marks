/-
TM.Look.Keys: the keys of a look-up head at a plain row, from the veto margin alone (the host fact v40 of TM.Interface), in
place of the joint paper's "every key exactly -1" (EqRowsW) and of a whole-table certificate.

* `abs_div_rho_le_sqrt`: every normalised entry x_c / rho(x) is at most sqrt(d) in size.
* `norm_near_const`: a vector whose entries all lie within gamma |V| of one negative number V is normalised (weights 1) to
  entries within 3 gamma + 1/100 of -1 (contract v2's norm clause).
These are the two halves of the ordinary-key bound; the middle step (the raw keys of rows 2^6 v40 + a small rest, from the veto
margin and contract v3's 24-bit accumulation) is `raw_near_common`.
-/
import NetSem2.Bounds2
import NetSem2.Contract3

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Look

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- every normalised entry is at most sqrt(d) in size -/
theorem abs_div_rho_le_sqrt (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) (c : κ) :
    |(x c).val / rho eps x| ≤ Real.sqrt (Fintype.card κ) := by
  have hr := rho_pos heps x
  have hsq := rho_sq heps x
  have hcard : (0 : ℝ) < Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast this
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 :=
    Finset.single_le_sum (f := fun c' => (x c').val ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have h2 : (x c).val ^ 2 ≤ Fintype.card κ * rho eps x ^ 2 := by
    rw [hsq]
    have : ∑ c', (x c').val ^ 2 ≤ Fintype.card κ * ((∑ c', (x c').val ^ 2) / Fintype.card κ + eps) := by
      rw [mul_add, mul_div_cancel₀ _ hcard.ne']
      nlinarith
    linarith
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h3 : |(x c).val| ^ 2 ≤ (Real.sqrt (Fintype.card κ) * rho eps x) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hcard.le]
    exact h2
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h3

/-- **the norm of a near-constant vector**: entries within gamma |V| of a negative V (gamma ≤ 1/10, eps ≤ (gamma V)^2) are
normalised with the weights 1 to entries within 3 gamma + 1/100 of -1 -/
theorem norm_near_const (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] [Nonempty κ]
    (w : κ → B16) (hw : ∀ c, (w c).fin ∧ (w c).val = 1) (y : I → κ → B16) (i : I) (hy : ∀ c, (y i c).fin)
    (hyb : ∀ c, |(y i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) {V γ : ℝ} (hV : V < 0) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 10) (hclose : ∀ c, |(y i c).val - V| ≤ γ * |V|) (heV : eps ≤ (γ * V) ^ 2) (c : κ) :
    |(K.norm w y i c).val + 1| ≤ 3 * γ + 1 / 100 := by
  obtain ⟨_, _, h3⟩ := norm_one2 hK heps w y i c (hw c) hy hyb hn
  set ρ := rho eps (y i) with hρ
  have hρpos : 0 < ρ := rho_pos heps (y i)
  have hsq : ρ ^ 2 = (∑ c, (y i c).val ^ 2) / Fintype.card κ + eps := rho_sq heps (y i)
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have habsV : |V| = -V := abs_of_neg hV
  -- every entry lies between (1 + γ) V and (1 - γ) V
  have hlo : ∀ c, (1 + γ) * V ≤ (y i c).val := fun c => by
    have := (abs_le.mp (hclose c)).1; rw [habsV] at this; linarith
  have hhi : ∀ c, (y i c).val ≤ (1 - γ) * V := fun c => by
    have := (abs_le.mp (hclose c)).2; rw [habsV] at this; linarith
  -- the squares lie between (1 - γ)^2 V^2 and (1 + γ)^2 V^2
  have hsq_lo : ∀ c, (1 - γ) ^ 2 * V ^ 2 ≤ (y i c).val ^ 2 := fun c => by
    have a := hlo c; have b := hhi c
    have hb' : (y i c).val - (1 - γ) * V ≤ 0 := by linarith
    have hb'' : (y i c).val + (1 - γ) * V ≤ 0 := by nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hb' hb'']
  have hsq_hi : ∀ c, (y i c).val ^ 2 ≤ (1 + γ) ^ 2 * V ^ 2 := fun c => by
    have a := hlo c; have b := hhi c
    have ha' : 0 ≤ (y i c).val - (1 + γ) * V := by linarith
    have ha'' : (y i c).val + (1 + γ) * V ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha' ha'']
  have hmean_lo : (1 - γ) ^ 2 * V ^ 2 ≤ (∑ c, (y i c).val ^ 2) / Fintype.card κ := by
    rw [le_div_iff₀ hcard]
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hsq_lo c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hmean_hi : (∑ c, (y i c).val ^ 2) / Fintype.card κ ≤ (1 + γ) ^ 2 * V ^ 2 := by
    rw [div_le_iff₀ hcard]
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hsq_hi c)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  -- so (1 - γ) |V| ≤ ρ ≤ (1 + 2 γ) |V|
  have hVne : V ≠ 0 := hV.ne
  have h1γ : 1 - γ ≠ 0 := by linarith
  have h2γ : 1 + 2 * γ ≠ 0 := by linarith
  have hρlo : (1 - γ) * (-V) ≤ ρ := by
    have h : ((1 - γ) * (-V)) ^ 2 ≤ ρ ^ 2 := by rw [hsq]; nlinarith
    have hpos : 0 ≤ (1 - γ) * (-V) := by nlinarith
    exact (pow_le_pow_iff_left₀ hpos hρpos.le two_ne_zero).1 h
  have hρhi : ρ ≤ (1 + 2 * γ) * (-V) := by
    have h : ρ ^ 2 ≤ ((1 + 2 * γ) * (-V)) ^ 2 := by
      rw [hsq]
      have : eps ≤ γ ^ 2 * V ^ 2 := by nlinarith
      nlinarith
    have hpos : 0 ≤ (1 + 2 * γ) * (-V) := by nlinarith
    exact (pow_le_pow_iff_left₀ hρpos.le hpos two_ne_zero).1 h
  -- the exact normalised entry lies within 3 γ of -1
  have hx1 : |(y i c).val / ρ + 1| ≤ 3 * γ := by
    have hρ1 : 0 < (1 - γ) * (-V) := by nlinarith
    rw [abs_le]
    constructor
    · -- y / ρ ≥ (1 + γ) V / ((1 - γ) |V|) = -(1 + γ) / (1 - γ)
      have h1 : (1 + γ) * V / ρ ≤ (y i c).val / ρ := div_le_div_of_nonneg_right (hlo c) hρpos.le
      have h2 : (1 + γ) * V / ((1 - γ) * (-V)) ≤ (1 + γ) * V / ρ := by
        rw [div_le_div_iff₀ hρ1 hρpos]
        have hneg : (1 + γ) * V ≤ 0 := by nlinarith
        nlinarith
      have h3 : (1 + γ) * V / ((1 - γ) * (-V)) = -((1 + γ) / (1 - γ)) := by
        rw [neg_div', div_eq_div_iff (mul_ne_zero h1γ (neg_ne_zero.2 hVne)) h1γ]
        ring
      have h4 : (1 + γ) / (1 - γ) ≤ 1 + 3 * γ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    · have h1 : (y i c).val / ρ ≤ (1 - γ) * V / ρ := div_le_div_of_nonneg_right (hhi c) hρpos.le
      have hpos2 : 0 < (1 + 2 * γ) * (-V) := by nlinarith
      have h2 : (1 - γ) * V / ρ ≤ (1 - γ) * V / ((1 + 2 * γ) * (-V)) := by
        rw [div_le_div_iff₀ hρpos hpos2]
        have hneg : (1 - γ) * V ≤ 0 := by nlinarith
        nlinarith
      have h3 : (1 - γ) * V / ((1 + 2 * γ) * (-V)) = -((1 - γ) / (1 + 2 * γ)) := by
        rw [neg_div', div_eq_div_iff (mul_ne_zero h2γ (neg_ne_zero.2 hVne)) h2γ]
        ring
      have h4 : 1 - 3 * γ ≤ (1 - γ) / (1 + 2 * γ) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      linarith
  -- the stored entry is within 1/200 of the exact one
  have habs : |(y i c).val / ρ| ≤ 1 + 3 * γ := by
    have := abs_le.mp hx1
    rw [abs_le]; constructor <;> linarith
  have htiny : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 10000 := by
    calc (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-14:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1 / 10000 := by norm_num
  have hstore : |(K.norm w y i c).val - (y i c).val / ρ| ≤ (1 + 3 * γ) / 200 + 1 / 10000 := by
    calc |(K.norm w y i c).val - (y i c).val / ρ| ≤ |(y i c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := h3
      _ ≤ (1 + 3 * γ) / 200 + 1 / 10000 := by
        have := div_le_div_of_nonneg_right habs (by norm_num : (0:ℝ) ≤ 200)
        linarith
  calc |(K.norm w y i c).val + 1| = |((K.norm w y i c).val - (y i c).val / ρ) + ((y i c).val / ρ + 1)| := by ring_nf
    _ ≤ |(K.norm w y i c).val - (y i c).val / ρ| + |(y i c).val / ρ + 1| := abs_add_le _ _
    _ ≤ ((1 + 3 * γ) / 200 + 1 / 10000) + 3 * γ := add_le_add hstore hx1
    _ ≤ 3 * γ + 1 / 100 := by nlinarith

end TM.Look
