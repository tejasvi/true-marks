/-
TM.Arith.Exact: what the machine contract (Kernel.Ok3) gives at a MARK row for the MLP-only layers 12 to 14, as generic
lemmas without data (DESIGN_ARITH.md section 7 and section 8a, part 1).
* Rounding near a known number (`round_rel`): within 2^-9 of a normal bf16 number b, relatively, every rounding gives b.
* The norm at a MARK (`norm16`, the uniform bound): in a row of 2560 entries whose squares add up to between 10 and
  10.0363, every entry x that is 0 or at least 2^-126 in size normalises (weight 1) to exactly 16 x (rms_tight).
* One unit (`unit_exact`): gate products 128 times whole numbers with sum n <= 256, up products whole numbers with sum b,
  sizes at most 2^24, b and every n b (n >= 1) with at most 8 significant bits: the hidden value is exactly 128 max(n, 0) b
  (lin_exact24, silu_neg / silu_zero / silu_pos, mul_ok).  Copied from the joint paper (M3.MlpCore, VC.UnitHidden).
* Down rows (`lin_exact_val`) and residual additions (`res_exact`).
-/
import NetSem2.Contract3

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ### Rounding near a known number -/

/-- smallest distance (in units of 2^-133) from a normal number to any other number (as the joint paper's NetSem.Bridge) -/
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

/-- the size of a bf16 number from its magnitude -/
theorem abs_val_eq (b : B16) : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  unfold B16.val
  rw [abs_mul, abs_of_pos unit_pos]
  have : |((b.ival : ℤ) : ℝ)| = (b.mag : ℝ) := by rw [← Int.cast_abs, abs_ival, Int.cast_natCast]
  rw [this]

/-- the smallest gap of a normal number is at least 1/256 of its magnitude -/
theorem mag_le_lgap {b : B16} (hex : 2 ≤ b.ex) : (b.mag : ℝ) ≤ 256 * (lgap b : ℝ) := by
  have hfr := b.fr_lt
  obtain ⟨k, hk⟩ : ∃ k, b.ex = k + 2 := ⟨b.ex - 2, by omega⟩
  have hm : (b.mag : ℝ) = (128 + (b.fr : ℝ)) * 2 * 2 ^ k := by
    unfold B16.mag; rw [if_neg (by omega), hk, show k + 2 - 1 = k + 1 by omega, pow_succ]; push_cast; ring
  have hp : (0:ℝ) < 2 ^ k := by positivity
  unfold lgap
  rw [hm, hk]
  split_ifs with h0
  · rw [h0, show k + 2 - 2 = k by omega]; push_cast; nlinarith
  · rw [show k + 2 - 1 = k + 1 by omega]
    push_cast
    have : (b.fr : ℝ) ≤ 127 := by exact_mod_cast (show b.fr ≤ 127 by omega)
    rw [pow_succ]
    nlinarith

/-- **rounding near a known number**: a value within 2^-9 of a normal number b, relatively, rounds to b -/
theorem round_rel {b r : B16} {s : ℝ} (hb : b.fin) (hex : 2 ≤ b.ex) (hr : IsRound s r)
    (h : |s - b.val| < |b.val| / 512) : r.val = b.val := by
  apply round_known hb hex hr
  have h1 := mag_le_lgap hex
  rw [abs_val_eq] at h
  have hu := unit_pos
  generalize (2:ℝ) ^ (-133:ℤ) = u at h hu ⊢
  generalize (b.mag : ℝ) = M at h h1
  generalize (lgap b : ℝ) = L at h1 ⊢
  have h2 : M * u ≤ 256 * (L * u) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hu.le
  linarith

/-- a number at least 2^-126 in size is normal -/
theorem one_le_ex {b : B16} (h : (2:ℝ) ^ (-126:ℤ) ≤ |b.val|) : 1 ≤ b.ex := by
  by_contra hc
  have h0 : b.ex = 0 := by omega
  have hm : b.mag ≤ 127 := by
    have := b.fr_lt
    unfold B16.mag
    rw [if_pos h0, h0]
    simp only [Nat.zero_sub, pow_zero, mul_one]
    omega
  rw [abs_val_eq] at h
  have h1 : (b.mag : ℝ) ≤ 127 := by exact_mod_cast hm
  have e : (2:ℝ) ^ (-126:ℤ) = 128 * (2:ℝ) ^ (-133:ℤ) := by
    rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e] at h
  have hu := unit_pos
  nlinarith

/-- a number at least 2^-125 in size has exponent field at least 2 -/
theorem two_le_ex {b : B16} (h : (2:ℝ) ^ (-125:ℤ) ≤ |b.val|) : 2 ≤ b.ex := by
  by_contra hc
  have hm : b.mag ≤ 255 := by
    have := b.fr_lt
    unfold B16.mag
    have e : b.ex - 1 = 0 := by omega
    rw [e, pow_zero, mul_one]
    split_ifs <;> omega
  rw [abs_val_eq] at h
  have h1 : (b.mag : ℝ) ≤ 255 := by exact_mod_cast hm
  have e : (2:ℝ) ^ (-125:ℤ) = 256 * (2:ℝ) ^ (-133:ℤ) := by
    rw [show (256:ℝ) = (2:ℝ) ^ (8:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e] at h
  have hu := unit_pos
  nlinarith

/-- a number at most 4 in size has exponent field at most 200 -/
theorem ex_le_of_abs {b : B16} (h : |b.val| ≤ 4) : b.ex ≤ 200 := by
  by_contra hc
  have hm : 128 * 2 ^ 200 ≤ b.mag := by
    unfold B16.mag
    rw [if_neg (by omega)]
    have : 2 ^ 200 ≤ 2 ^ (b.ex - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  rw [abs_val_eq] at h
  have h1 : ((128 * 2 ^ 200 : ℕ) : ℝ) ≤ (b.mag : ℝ) := by exact_mod_cast hm
  have e : ((128 * 2 ^ 200 : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = 2 ^ 74 := by
    norm_num [zpow_neg]
  have hu := unit_pos
  have h2 : ((128 * 2 ^ 200 : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) :=
    mul_le_mul_of_nonneg_right h1 hu.le
  rw [e] at h2
  have : (2:ℝ) ^ 74 > 4 := by norm_num
  linarith

/-- the signed mantissa of a bf16 number with exponent field at least 1 (as the joint paper's M3.MlpCore) -/
def mantZ (b : B16) : ℤ := if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ)

theorem abs_mantZ (b : B16) : |mantZ b| ≤ 255 := by
  have hfr := b.fr_lt
  unfold mantZ
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; omega
  · rw [abs_of_nonneg (by positivity)]; push_cast; omega

theorem val_mant (b : B16) (h1 : 1 ≤ b.ex) : b.val = (mantZ b : ℝ) * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
  have hm : (b.mag : ℝ) = (128 + (b.fr : ℝ)) * (2:ℝ) ^ ((b.ex : ℤ) - 1) := by
    unfold B16.mag
    rw [if_neg (by omega)]
    push_cast
    rw [show ((b.ex : ℤ) - 1) = ((b.ex - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  unfold B16.val B16.ival mantZ
  have e : (2:ℝ) ^ ((b.ex : ℤ) - 134) = (2:ℝ) ^ ((b.ex : ℤ) - 1) * (2:ℝ) ^ (-133:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring
  split_ifs with hn
  · push_cast; rw [hm, e]; ring
  · push_cast; rw [hm, e]; ring

/-- sixteen times a normal number of moderate size is a bf16 number -/
theorem exists_mul16 {b : B16} (h1 : 1 ≤ b.ex) (h2 : b.ex ≤ 200) : ∃ b' : B16, b'.fin ∧ b'.val = 16 * b.val := by
  obtain ⟨b', hb1, hb2⟩ := exists_val (mantZ b) ((b.ex : ℤ) - 130) ((abs_mantZ b).trans (by norm_num)) (by omega)
    (by omega)
  refine ⟨b', hb1, ?_⟩
  rw [hb2, val_mant b h1, show ((b.ex : ℤ) - 130) = ((b.ex : ℤ) - 134) + 4 by ring,
    zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

/-! ### The norm at a MARK -/

theorem rho_pos' {eps : ℝ} (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) : 0 < rho eps x := by
  unfold rho
  apply Real.sqrt_pos.mpr
  have : 0 ≤ (∑ c, (x c).val ^ 2) / Fintype.card κ := by positivity
  linarith

theorem rho_sq' {eps : ℝ} (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) :
    rho eps x ^ 2 = (∑ c, (x c).val ^ 2) / Fintype.card κ + eps := by
  unfold rho
  rw [Real.sq_sqrt]
  have : 0 ≤ (∑ c, (x c).val ^ 2) / Fintype.card κ := by positivity
  linarith

/-- **the uniform bound** (DESIGN_ARITH.md section 7): in a row of 2560 entries whose squares add up to between 10 and
10.0363, an entry that is 0 or at least 2^-126 in size normalises, with a weight that is exactly 1, to exactly 16 times
itself -/
theorem norm16 (hK : K.Ok3 (1 / 1000000) base m0 Tmax Pmax Ws Ns) {I : Type} (w : Fin 2560 → B16)
    (x : I → Fin 2560 → B16) (i : I) (c : Fin 2560) (hw : (w c).fin ∧ (w c).val = 1) (hNs : Sz2 Ns 2560)
    (hfin : ∀ c, (x i c).fin) (hnrm : Nrm (x i c))
    (hlo : 10 ≤ ∑ c, (x i c).val ^ 2) (hhi : ∑ c, (x i c).val ^ 2 ≤ 10 + 363 / 10000) :
    (K.norm w x i c).fin ∧ (K.norm w x i c).val = 16 * (x i c).val := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ : 0 < rho (1 / 1000000) (x i) := rho_pos' heps (x i)
  have hsq : rho (1 / 1000000) (x i) ^ 2 = (∑ c, (x i c).val ^ 2) / 2560 + 1 / 1000000 := by
    rw [rho_sq' heps (x i), Fintype.card_fin]; push_cast; ring
  generalize hS : ∑ c, (x i c).val ^ 2 = S at hlo hhi hsq
  generalize hr : rho (1 / 1000000) (x i) = ρ at hρ hsq
  have hu1 : 1 ≤ 16 * ρ := by nlinarith
  have hu2 : 16 * ρ ≤ 10019413 / 10000000 := by nlinarith
  -- every entry is at most 4 in size
  have hbig : ∀ c', |(x i c').val| ≤ 4 := by
    intro c'
    have h1 : (x i c').val ^ 2 ≤ S := by
      rw [← hS]; exact Finset.single_le_sum (fun c _ => sq_nonneg ((x i c).val)) (Finset.mem_univ c')
    nlinarith [sq_abs ((x i c').val), abs_nonneg ((x i c').val)]
  have h56 : ∀ c', |(x i c').val| ≤ (2:ℝ) ^ (56:ℤ) := fun c' => (hbig c').trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hNs
  -- the rms entry
  have hrms : (K.rms x i c).fin ∧ (K.rms x i c).val = 16 * (x i c).val := by
    rcases hnrm with h0 | hn
    · obtain ⟨t, ht, hrd⟩ := hK.rms_ok x i hcard hfin h56 c
      rw [h0, zero_div, abs_zero, mul_zero, sub_zero] at ht
      have ht0 : t = 0 := abs_nonpos_iff.mp ht
      rw [ht0] at hrd
      exact ⟨hrd.fin, by rw [hrd.zero, h0]; ring⟩
    · have hpos : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
      have hx0 : 0 < |(x i c).val| := lt_of_lt_of_le hpos hn
      have hex1 := one_le_ex hn
      have hex2 := ex_le_of_abs (hbig c)
      obtain ⟨b, hb, hbv⟩ := exists_mul16 hex1 hex2
      have hbabs : |b.val| = 16 * |(x i c).val| := by rw [hbv, abs_mul]; norm_num
      have hbex : 2 ≤ b.ex := by
        apply two_le_ex
        rw [hbabs]
        have e : (2:ℝ) ^ (-125:ℤ) ≤ 16 * (2:ℝ) ^ (-126:ℤ) := by
          rw [show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith
      have hρ1 : ρ ≤ 1 := by linarith
      have e1 : |(x i c).val / ρ| = |(x i c).val| / ρ := by rw [abs_div, abs_of_pos hρ]
      have hy : (2:ℝ) ^ (-126:ℤ) ≤ |(x i c).val / rho (1 / 1000000) (x i)| := by
        rw [hr, e1, le_div_iff₀ hρ]
        nlinarith
      obtain ⟨t, ht, hrd⟩ := hK.rms_tight x i hcard hfin h56 c hy
      rw [hr] at ht
      refine ⟨hrd.fin, ?_⟩
      rw [← hbv]
      apply round_rel hb hbex hrd
      have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
      rw [h16, e1] at ht
      have e2 : |(x i c).val / ρ - 16 * (x i c).val| = |(x i c).val| * (16 * ρ - 1) / ρ := by
        have : (x i c).val / ρ - 16 * (x i c).val = (x i c).val * (1 - 16 * ρ) / ρ := by field_simp
        rw [this, abs_div, abs_mul, abs_of_pos hρ, abs_of_nonpos (by linarith : 1 - 16 * ρ ≤ 0)]
        ring
      have key : 1 / 65536 * (|(x i c).val| / ρ) + |(x i c).val| * (16 * ρ - 1) / ρ < |b.val| / 512 := by
        have e3 : 1 / 65536 * (|(x i c).val| / ρ) + |(x i c).val| * (16 * ρ - 1) / ρ =
            |(x i c).val| * (1 / 65536 + 16 * ρ - 1) / ρ := by field_simp; ring
        rw [e3, hbabs, div_lt_iff₀ hρ]
        have hneg : 1 / 65536 + 16 * ρ - 1 - ρ / 32 < 0 := by linarith
        have := mul_neg_of_pos_of_neg hx0 hneg
        linarith
      have h3 := abs_sub_le t ((x i c).val / ρ) (b.val)
      rw [hbv] at h3 key ⊢
      linarith
  obtain ⟨hr1, hr2⟩ := hrms
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have hm := hK.mul_ok (fun ic : I × Fin 2560 => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw.1 hr1 (by
    show |(w c).val * (K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hw.2, one_mul, hr2, abs_mul, h120]
    have := hbig c
    norm_num
    linarith)
  have hm' : IsRound ((w c).val * (K.rms x i c).val) (K.norm w x i c) := hm
  have hex : (K.norm w x i c).val = (K.rms x i c).val := hm'.exact hr1 (by rw [hw.2, one_mul])
  exact ⟨hm'.fin, by rw [hex, hr2]⟩

/-! ### Exact sums, units, down rows, residual additions (the joint paper's M3.MlpCore and VC.UnitHidden) -/

/-- products that are whole numbers whose sizes add up to at most 2^24: the rounding of their exact sum -/
theorem gate_exact (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin) (hx : ∀ c, (x p c).fin) (z : κ → ℤ)
    (hz : ∀ c, (w i c).val * (x p c).val = z c) (hnrm : ∀ c, z c = 0 ∨ (Nrm (w i c) ∧ Nrm (x p c)))
    (hsz : ∑ c, |z c| ≤ 2 ^ 24) : IsRound ((∑ c, z c : ℤ) : ℝ) (K.lin w x p i) := by
  have hs : ∑ c, |(w i c).val * (x p c).val| = ((∑ c, |z c| : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun c _ => by rw [hz c]
  have hs2 : ((∑ c, |z c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsz
  have e24 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (0:ℤ) = 2 ^ 24 := by norm_num
  have e120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h := hK.lin_exact24 w x p i hsh hw hx 0 (by norm_num)
    (fun c => by
      rcases hnrm c with h | h
      · left; rw [hz c, h]; simp
      · right; exact h)
    (fun c => ⟨z c, by rw [hz c]; simp⟩)
    (by rw [hs, e24]; exact hs2)
    (by rw [hs, e120]; linarith)
  have e : ∑ c, (w i c).val * (x p c).val = ((∑ c, z c : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun c _ => hz c
  rwa [e] at h

/-- whole multiples of one power of two whose sizes add up to at most 2^24 units, with a representable sum: exact -/
theorem lin_exact_val (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ c, (w i c).fin)
    (hx : ∀ c, (x p c).fin) (e : ℤ) (he : -126 ≤ e) (he2 : e ≤ 90) (z : κ → ℤ)
    (hz : ∀ c, (w i c).val * (x p c).val = z c * (2:ℝ) ^ e) (hnrm : ∀ c, z c = 0 ∨ (Nrm (w i c) ∧ Nrm (x p c)))
    (hsz : ∑ c, |z c| ≤ 2 ^ 24) (hrep : |∑ c, z c| ≤ 256) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = ((∑ c, z c : ℤ) : ℝ) * (2:ℝ) ^ e := by
  have hp : (0:ℝ) < (2:ℝ) ^ e := by positivity
  have hs : ∑ c, |(w i c).val * (x p c).val| = ((∑ c, |z c| : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hz c, abs_mul, abs_of_pos hp]
  have hs2 : ((∑ c, |z c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsz
  have h3 : ∑ c, |(w i c).val * (x p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := by
    rw [hs]; have := mul_le_mul_of_nonneg_right hs2 hp.le; norm_num at this ⊢; linarith
  have h4 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h := hK.lin_exact24 w x p i hsh hw hx e he
    (fun c => by
      rcases hnrm c with h | h
      · left; rw [hz c, h]; simp
      · right; exact h)
    (fun c => ⟨z c, hz c⟩) h3 (h3.trans h4)
  have h6 : ∑ c, (w i c).val * (x p c).val = ((∑ c, z c : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => hz c
  rw [h6] at h
  exact ⟨h.fin, h.of_int _ e hrep (by omega) (by omega) rfl⟩

/-- gate exactly 0 or at most -128, up finite: the hidden value is 0 -/
theorem hidden_off (hK : K.Ok2 eps m0 Tmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F} (b : Fin T → Fin d → B16)
    (p : Fin T) (j : Fin F) (hg : (K.lin L.g b p j).fin) (hg0 : (K.lin L.g b p j).val = 0 ∨ (K.lin L.g b p j).val ≤ -128)
    (hu : (K.lin L.u b p j).fin) : (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = 0 := by
  have hs : (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).fin ∧
      (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val = 0 := by
    rcases hg0 with h | h
    · exact hK.silu_zero (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg h
    · exact hK.silu_neg (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg h
  have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2)) (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2)
    (p, j) hs.1 hu (by rw [hs.2, zero_mul, abs_zero]; positivity)
  have hm' : IsRound ((K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
      (K.hidden L b p j) := hm
  rw [hs.2, zero_mul] at hm'
  exact ⟨hm'.fin, hm'.zero⟩

/-- **one unit at a MARK** (the joint paper's VC.unit_at_mark_rep): gate products 128 times whole numbers with sum n <= 256,
up products whole numbers with sum bu = mb 2^tb (|mb| <= 256), every n bu with n >= 1 of 8 significant bits: the hidden
value is exactly 128 max(n, 0) bu -/
theorem unit_exact (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) {d H G m F T : ℕ} {L : Layer d H G m F}
    (hsg : Sh2 Ws (Fin F) (Fin d)) (b : Fin T → Fin d → B16) (p : Fin T) (j : Fin F)
    (hgf : ∀ c, (L.g j c).fin) (huf : ∀ c, (L.u j c).fin) (hbf : ∀ c, (b p c).fin)
    (zg : Fin d → ℤ) (hzg : ∀ c, (L.g j c).val * (b p c).val = (zg c : ℝ) * (2:ℝ) ^ (7:ℤ))
    (hng : ∀ c, zg c = 0 ∨ (Nrm (L.g j c) ∧ Nrm (b p c))) (hsg24 : ∑ c, |zg c| ≤ 2 ^ 24)
    (n : ℤ) (hn : ∑ c, zg c = n) (hn256 : n ≤ 256)
    (zu : Fin d → ℤ) (hzu : ∀ c, (L.u j c).val * (b p c).val = (zu c : ℝ))
    (hnu : ∀ c, zu c = 0 ∨ (Nrm (L.u j c) ∧ Nrm (b p c))) (hsu24 : ∑ c, |zu c| ≤ 2 ^ 24)
    (bu : ℤ) (hbu : ∑ c, zu c = bu) (hbuR : ∃ (mb : ℤ) (tb : ℕ), bu = mb * 2 ^ tb ∧ |mb| ≤ 256 ∧ tb ≤ 100)
    (hprod : 0 < n → ∃ (mm : ℤ) (t : ℕ), n * bu = mm * 2 ^ t ∧ |mm| ≤ 256 ∧ t ≤ 100) :
    (K.hidden L b p j).fin ∧ (K.hidden L b p j).val = ((128 * max n 0 * bu : ℤ) : ℝ) := by
  -- the gate is the rounding of the exact sum 128 n
  have hp7 : (0:ℝ) < (2:ℝ) ^ (7:ℤ) := by positivity
  have hsum : ∑ c, |(L.g j c).val * (b p c).val| = ((∑ c, |zg c| : ℤ) : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hzg c, abs_mul, abs_of_pos hp7]
  have hz24 : ((∑ c, |zg c| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hsg24
  have hb24 : ∑ c, |(L.g j c).val * (b p c).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) := by
    rw [hsum, show (2:ℝ) ^ (24:ℤ) = 2 ^ 24 by norm_num]
    exact mul_le_mul_of_nonneg_right hz24 hp7.le
  have hb120 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (7:ℤ) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  have hg := hK.lin_exact24 L.g b p j hsg hgf hbf 7 (by norm_num)
    (fun c => by
      rcases hng c with h | h
      · left; rw [hzg c, h]; simp
      · right; exact h)
    (fun c => ⟨zg c, hzg c⟩) hb24 (hb24.trans hb120)
  have es : ∑ c, (L.g j c).val * (b p c).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) := by
    rw [← hn]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => hzg c
  rw [es] at hg
  -- the up value is exactly bu, a bf16 number
  obtain ⟨mb, tb, hmb, hmb256, htb⟩ := hbuR
  have hu0 := gate_exact hK L.u b p j hsg huf hbf zu hzu hnu hsu24
  rw [hbu] at hu0
  have hbu' : (bu : ℝ) = (mb : ℝ) * (2:ℝ) ^ (tb : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast hmb
  have huv : (K.lin L.u b p j).val = (bu : ℝ) := by
    rw [hu0.of_int mb tb hmb256 (by omega) (by omega) hbu', hbu']
  have hu : (K.lin L.u b p j).fin := hu0.fin
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · -- the unit is off: the gate is at most -128
    obtain ⟨m128, hm1, hm2⟩ := exists_val (-1) 7 (by norm_num) (by norm_num) (by norm_num)
    have hgv : (K.lin L.g b p j).val ≤ -128 := by
      have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := hg.le hm1 (by rw [hm2]; push_cast; nlinarith)
      rw [hm2] at this
      norm_num at this
      linarith
    have hh := hidden_off hK.toOk2 b p j hg.fin (Or.inr hgv) hu
    refine ⟨hh.1, ?_⟩
    rw [hh.2, max_eq_right hneg.le]
    simp
  · -- the gate is exactly 0
    subst hzero
    have hg0 : IsRound 0 (K.lin L.g b p j) := by simpa using hg
    have hh := hidden_off hK.toOk2 b p j hg.fin (Or.inl hg0.zero) hu
    refine ⟨hh.1, ?_⟩
    rw [hh.2]
    simp
  · -- the unit is on: the gate is exactly 128 n >= 128
    have hgv : (K.lin L.g b p j).val = (n : ℝ) * (2:ℝ) ^ (7:ℤ) :=
      hg.of_int n 7 (by rw [abs_le]; omega) (by norm_num) (by norm_num) rfl
    have h128 : (128:ℝ) ≤ (K.lin L.g b p j).val := by
      rw [hgv]
      have : (1:ℝ) ≤ n := by exact_mod_cast hpos
      rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
      linarith
    have hs := hK.silu_pos (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j) hg.fin h128
    obtain ⟨mm, t, hmm, hmm256, ht⟩ := hprod hpos
    have hp2 : (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val =
        (mm : ℝ) * (2:ℝ) ^ ((t : ℤ) + 7) := by
      rw [hs.2]
      show (K.lin L.g b p j).val * (K.lin L.u b p j).val = _
      rw [hgv, huv, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
      have : (n : ℝ) * (bu : ℝ) = (mm : ℝ) * (2:ℝ) ^ t := by exact_mod_cast hmm
      calc (n : ℝ) * (2:ℝ) ^ (7:ℤ) * (bu : ℝ) = ((n : ℝ) * (bu : ℝ)) * (2:ℝ) ^ (7:ℤ) := by ring
        _ = (mm : ℝ) * (2:ℝ) ^ t * (2:ℝ) ^ (7:ℤ) := by rw [this]
        _ = (mm : ℝ) * ((2:ℝ) ^ t * (2:ℝ) ^ (7:ℤ)) := by ring
    have hbig : |(mm : ℝ) * (2:ℝ) ^ ((t : ℤ) + 7)| ≤ (2:ℝ) ^ (120:ℤ) := by
      have hm : |(mm : ℝ)| ≤ 256 := by exact_mod_cast hmm256
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((t : ℤ) + 7))]
      have h2 : (2:ℝ) ^ ((t : ℤ) + 7) ≤ (2:ℝ) ^ (107:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc |(mm : ℝ)| * (2:ℝ) ^ ((t : ℤ) + 7) ≤ 256 * (2:ℝ) ^ (107:ℤ) :=
            mul_le_mul hm h2 (by positivity) (by norm_num)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2))
      (fun i : Fin T × Fin F => K.lin L.u b i.1 i.2) (p, j) hs.1 hu (by
        show |(K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val| ≤ _
        rw [hp2]
        exact hbig)
    have hm' : IsRound ((K.silu (fun i : Fin T × Fin F => K.lin L.g b i.1 i.2) (p, j)).val * (K.lin L.u b p j).val)
        (K.hidden L b p j) := hm
    rw [hp2] at hm'
    refine ⟨hm'.fin, ?_⟩
    rw [hm'.of_int mm ((t : ℤ) + 7) hmm256 (by omega) (by omega) rfl, max_eq_left hpos.le]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
    have : (n : ℝ) * (bu : ℝ) = (mm : ℝ) * (2:ℝ) ^ t := by exact_mod_cast hmm
    push_cast
    rw [show (2:ℝ) ^ (7:ℤ) = 128 by norm_num]
    nlinarith [this]

/-- adding a value to a finite entry whose exact sum is the finite bf16 number b gives b -/
theorem res_exact (hK : K.Ok2 eps m0 Tmax Ws Ns) {T d : ℕ} (x y : Fin T → Fin d → B16) (p : Fin T) (c : Fin d)
    (hx : (x p c).fin) (hy : (y p c).fin) {b : B16} (hb : b.fin) (hsum : (x p c).val + (y p c).val = b.val)
    (h120 : |b.val| ≤ (2:ℝ) ^ (120:ℤ)) : (K.res x y p c).fin ∧ (K.res x y p c).val = b.val := by
  have h := hK.add_ok (fun i : Fin T × Fin d => x i.1 i.2) (fun i => y i.1 i.2) (p, c) hx hy (by
    show |(x p c).val + (y p c).val| ≤ _; rw [hsum]; exact h120)
  have h' : IsRound ((x p c).val + (y p c).val) (K.res x y p c) := h
  rw [hsum] at h'
  exact ⟨h'.fin, h'.exact hb rfl⟩

end TM.Arith

#print axioms TM.Arith.round_rel
#print axioms TM.Arith.norm16
#print axioms TM.Arith.unit_exact
#print axioms TM.Arith.lin_exact_val
#print axioms TM.Arith.res_exact
