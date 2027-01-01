/-
TM.Look.Norm16X: TM.Parse.Norm16 (at a MARK row the norm returns exactly 16 times every entry) for the slightly
larger budget 0.03563 in place of 0.0356: the bound 16 rho <= 1.001908 still holds ((16 rho)^2 = 1 + S/10 + 0.000256
<= 1.0038193 <= 1.001908^2), and the rest of the proof is unchanged.  Layer 10 needs it at a MARK row after its attention,
whose copies (at most 2^-40 each) add a tiny amount to the budget of the row after the parse.
-/
import TM.Parse.Norm16

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.Parse

namespace TM.Look

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the scale of a MARK row, for the budget 0.03563: 1/16 <= rho and 16 rho <= 1.001908 -/
theorem rho_markX (heps : eps = 1 / 1000000) (x : Fin 2560 → B16) (hanc : ∀ c : Fin 2560, c.val ∈ anc → (x c).val = 1)
    (hS : restSq x ≤ 3563 / 100000) : 1 ≤ 16 * rho eps x ∧ 16 * rho eps x ≤ 1001908 / 1000000 := by
  have hS0 := restSq_nonneg x
  have hsum := sumsq_anc x hanc
  unfold rho
  rw [hsum, Fintype.card_fin, heps]
  set v : ℝ := (10 + restSq x) / (2560 : ℕ) + 1 / 1000000 with hv
  have hv' : v = (10 + restSq x) / 2560 + 1 / 1000000 := by rw [hv]; norm_num
  have hv0 : 0 ≤ v := by rw [hv']; positivity
  have e16 : 16 * Real.sqrt v = Real.sqrt (256 * v) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 256), show (256:ℝ) = 16 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)]
  rw [e16]
  constructor
  · rw [show (1:ℝ) = Real.sqrt 1 by rw [Real.sqrt_one]]
    apply Real.sqrt_le_sqrt
    rw [hv']; nlinarith
  · rw [show (1001908 / 1000000 : ℝ) = Real.sqrt ((1001908 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [hv']; nlinarith

/-- **the norm at a MARK row**: every entry 16 x_c that is a normal bf16 number comes back exactly, and 0 stays 0 -/
theorem norm16X (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hd : Sz2 Ns 2560)
    {w : Fin 2560 → B16} (hw : ∀ c, (w c).fin ∧ (w c).val = 1) {T : ℕ} (x : Fin T → Fin 2560 → B16) (p : Fin T)
    (hfin : ∀ c, (x p c).fin) (hanc : ∀ c : Fin 2560, c.val ∈ anc → (x p c).val = 1) (hS : restSq (x p) ≤ 3563 / 100000)
    (c : Fin 2560) :
    (K.norm w x p c).fin ∧ ((x p c).val = 0 → (K.norm w x p c).val = 0) ∧
      (∀ b : B16, b.fin → 2 ≤ b.ex → (x p c).val * 16 = b.val → (K.norm w x p c).val = b.val) := by
  obtain ⟨hr1, hr2⟩ := rho_markX heps (x p) hanc hS
  set ρ := rho eps (x p) with hρ
  have hρpos : 0 < ρ := by linarith
  have hd' : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  -- every entry is at most 1 in size
  have hxle : ∀ c, |(x p c).val| ≤ 1 := by
    intro c
    by_cases hc : c.val ∈ anc
    · rw [hanc c hc]; norm_num
    · have h1 : (x p c).val ^ 2 ≤ restSq (x p) := by
        unfold restSq
        have := Finset.single_le_sum (f := fun c : Fin 2560 => if c.val ∈ anc then (0:ℝ) else (x p c).val ^ 2)
          (fun c _ => by split_ifs <;> positivity) (Finset.mem_univ c)
        simpa [hc] using this
      have h2 : (x p c).val ^ 2 ≤ 1 := by linarith
      exact (sq_le_one_iff_abs_le_one _).mp h2
  have hxb : ∀ c, |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxle c).trans (by norm_num)
  -- x / rho is at most 16 in size
  have hq : |(x p c).val / ρ| ≤ 16 := by
    rw [abs_div, abs_of_pos hρpos, div_le_iff₀ hρpos]
    have := hxle c
    nlinarith
  -- the rms entry (contract v2's clause): finite, at most 18 in size
  obtain ⟨t0, ht0, hr0⟩ := hK.rms_ok x p hd' hfin hxb c
  set r := K.rms x p c with hr
  have hrfin : r.fin := hr0.fin
  have ht0b : |t0| ≤ 17 := by
    have h1 := abs_sub_abs_le_abs_sub t0 ((x p c).val / ρ)
    have h2 : (2:ℝ) ^ (-10:ℤ) * |(x p c).val / ρ| ≤ 16 / 1024 := by
      rw [show (2:ℝ) ^ (-10:ℤ) = 1 / 1024 by norm_num]; linarith
    linarith
  have hrb : |r.val| ≤ 18 := by
    have h1 := hr0.err (by linarith [show (17:ℝ) ≤ 2 ^ (120:ℤ) by norm_num])
    have h2 := abs_sub_abs_le_abs_sub r.val t0
    have h3 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 := by norm_num
    have h4 : |t0| / 256 ≤ 17 / 256 := by linarith
    linarith
  -- the norm is the rms entry times the weight 1: its value is the rms entry's
  have hm := hK.mul_ok (fun ic : Fin T × Fin 2560 => w ic.2) (fun ic => K.rms x ic.1 ic.2) (p, c) (hw c).1 hrfin (by
    show |(w c).val * r.val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [(hw c).2, one_mul]; linarith [show (18:ℝ) ≤ 2 ^ (120:ℤ) by norm_num])
  have hnorm : K.norm w x p c = K.mul (fun ic : Fin T × Fin 2560 => w ic.2) (fun ic => K.rms x ic.1 ic.2) (p, c) := rfl
  have hval : (K.norm w x p c).val = r.val := by
    rw [hnorm]
    exact hm.exact hrfin (by show (w c).val * r.val = r.val; rw [(hw c).2, one_mul])
  refine ⟨by rw [hnorm]; exact hm.fin, ?_, ?_⟩
  · -- an entry 0
    intro h0
    rw [hval]
    have : t0 = 0 := by
      rw [h0, zero_div, abs_zero, mul_zero, sub_zero] at ht0
      exact abs_nonpos_iff.mp ht0
    rw [this] at hr0
    exact hr0.zero
  · -- an entry b / 16 with b normal
    intro b hbf hbex hb16
    rw [hval]
    have hb0 : 0 < |b.val| := by
      have : (2:ℝ) ^ (-125:ℤ) ≤ |b.val| := by
        have hmag : (2 : ℕ) ^ 8 ≤ b.mag := by
          unfold B16.mag; rw [if_neg (by omega)]
          calc 2 ^ 8 = 128 * 2 ^ 1 := by norm_num
            _ ≤ (128 + b.fr) * 2 ^ (b.ex - 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold B16.val
        rw [abs_mul, abs_of_pos unit_pos]
        have h1 : |((b.ival : ℤ) : ℝ)| = (b.mag : ℝ) := by
          rw [← Int.cast_abs, B16.abs_ival, Int.cast_natCast]
        rw [h1]
        have h2 : ((2 : ℕ) ^ 8 : ℝ) ≤ (b.mag : ℝ) := by exact_mod_cast hmag
        calc (2:ℝ) ^ (-125:ℤ) = 2 ^ 8 * (2:ℝ) ^ (-133:ℤ) := by norm_num
          _ ≤ (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
            apply mul_le_mul_of_nonneg_right _ unit_pos.le; exact_mod_cast h2
      exact lt_of_lt_of_le (by positivity) this
    -- x / rho = b / (16 rho)
    have hxq : (x p c).val / ρ = b.val / (16 * ρ) := by
      rw [← hb16]; field_simp
    have hy1 : 0 < 16 * ρ := by linarith
    have hqb : |(x p c).val / ρ| ≤ |b.val| := by
      rw [hxq, abs_div, abs_of_pos hy1, div_le_iff₀ hy1]
      nlinarith [abs_nonneg b.val]
    have hqlo : (2:ℝ) ^ (-126:ℤ) ≤ |(x p c).val / ρ| := by
      rw [hxq, abs_div, abs_of_pos hy1, le_div_iff₀ hy1]
      have : (2:ℝ) ^ (-125:ℤ) ≤ |b.val| := by
        have hmag : (2 : ℕ) ^ 8 ≤ b.mag := by
          unfold B16.mag; rw [if_neg (by omega)]
          calc 2 ^ 8 = 128 * 2 ^ 1 := by norm_num
            _ ≤ (128 + b.fr) * 2 ^ (b.ex - 1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        unfold B16.val
        rw [abs_mul, abs_of_pos unit_pos]
        have h1 : |((b.ival : ℤ) : ℝ)| = (b.mag : ℝ) := by
          rw [← Int.cast_abs, B16.abs_ival, Int.cast_natCast]
        rw [h1]
        have h2 : ((2 : ℕ) ^ 8 : ℝ) ≤ (b.mag : ℝ) := by exact_mod_cast hmag
        calc (2:ℝ) ^ (-125:ℤ) = 2 ^ 8 * (2:ℝ) ^ (-133:ℤ) := by norm_num
          _ ≤ (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
            apply mul_le_mul_of_nonneg_right _ unit_pos.le; exact_mod_cast h2
      have h3 : (2:ℝ) ^ (-126:ℤ) * (16 * ρ) ≤ (2:ℝ) ^ (-126:ℤ) * (1001908 / 1000000) :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h4 : (2:ℝ) ^ (-126:ℤ) * (1001908 / 1000000) ≤ (2:ℝ) ^ (-125:ℤ) := by
        rw [show (2:ℝ) ^ (-125:ℤ) = 2 * (2:ℝ) ^ (-126:ℤ) by
          rw [show (-125:ℤ) = 1 + (-126) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num]
        nlinarith [show (0:ℝ) < (2:ℝ) ^ (-126:ℤ) by positivity]
      calc (2:ℝ) ^ (-126:ℤ) * (16 * ρ) ≤ (2:ℝ) ^ (-126:ℤ) * (1001908 / 1000000) := h3
        _ ≤ (2:ℝ) ^ (-125:ℤ) := h4
        _ ≤ |b.val| := this
    obtain ⟨t, ht, hrt⟩ := hK.rms_tight x p hd' hfin hxb c hqlo
    -- the scale error: |b / (16 rho) - b| <= 0.001908 |b|
    have hsc : |b.val / (16 * ρ) - b.val| ≤ 1908 / 1000000 * |b.val| := by
      have e : b.val / (16 * ρ) - b.val = b.val * (1 - 16 * ρ) / (16 * ρ) := by field_simp
      rw [e, abs_div, abs_mul, abs_of_pos hy1, div_le_iff₀ hy1]
      have h1 : |1 - 16 * ρ| ≤ 1908 / 1000000 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : 1908 / 1000000 * |b.val| ≤ 1908 / 1000000 * |b.val| * (16 * ρ) := by
        nlinarith [abs_nonneg b.val]
      nlinarith [abs_nonneg b.val, abs_nonneg (1 - 16 * ρ)]
    have hclose : |t - b.val| < |b.val| / 512 := by
      have h1 : |t - b.val| ≤ |t - (x p c).val / ρ| + |(x p c).val / ρ - b.val| := abs_sub_le _ _ _
      have h2 : |t - (x p c).val / ρ| ≤ (2:ℝ) ^ (-16:ℤ) * |b.val| :=
        ht.trans (mul_le_mul_of_nonneg_left hqb (by positivity))
      rw [hxq] at h1 h2
      have h3 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num
      rw [h3] at h2
      linarith
    apply round_known hbf hbex hrt
    have := abs_le_lgap hbex
    linarith

end TM.Look
