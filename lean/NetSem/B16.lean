/-
NetSem.B16: bfloat16 bit patterns, their exact values, and rounding to nearest.
No statement here depends on a tie-breaking rule: `IsRound t r` only says that `r` is a finite bit pattern
whose value is as close to `t` as any other finite one.
-/
import Mathlib

/-- A bfloat16 number, as the 16 bits that are stored. -/
abbrev B16 := BitVec 16

namespace B16

/-- exponent field (0..255) -/
def ex (a : B16) : ℕ := a.toNat / 128 % 256
/-- fraction field (0..127) -/
def fr (a : B16) : ℕ := a.toNat % 128
/-- sign bit -/
def neg (a : B16) : Bool := decide (32768 ≤ a.toNat)
/-- magnitude in units of 2^-133, the smallest positive bfloat16 -/
def mag (a : B16) : ℕ := (if a.ex = 0 then a.fr else 128 + a.fr) * 2 ^ (a.ex - 1)
/-- signed value in units of 2^-133 -/
def ival (a : B16) : ℤ := if a.neg then -(a.mag : ℤ) else (a.mag : ℤ)
/-- neither infinite nor NaN -/
def fin (a : B16) : Prop := a.ex ≠ 255
instance (a : B16) : Decidable a.fin := inferInstanceAs (Decidable (a.ex ≠ 255))
/-- the real number that the bit pattern stands for -/
noncomputable def val (a : B16) : ℝ := (a.ival : ℝ) * (2 : ℝ) ^ (-133 : ℤ)

/-- `r` is a nearest finite bfloat16 to the real number `t`. -/
def IsRound (t : ℝ) (r : B16) : Prop := r.fin ∧ ∀ b : B16, b.fin → |t - r.val| ≤ |t - b.val|

/-! ### shape of magnitudes -/

theorem fr_lt (a : B16) : a.fr < 128 := Nat.mod_lt _ (by norm_num)
theorem ex_lt (a : B16) : a.ex < 256 := Nat.mod_lt _ (by norm_num)

/-- every magnitude is `m * 2^k` with `m ≤ 255`, and `m ≥ 128` unless `k = 0` -/
theorem mag_shape (a : B16) : ∃ m k : ℕ, a.mag = m * 2 ^ k ∧ m ≤ 255 ∧ (128 ≤ m ∨ k = 0) := by
  have h := a.fr_lt
  unfold mag
  by_cases h0 : a.ex = 0
  · exact ⟨a.fr, 0, by simp [h0], by omega, Or.inr rfl⟩
  · exact ⟨128 + a.fr, a.ex - 1, by simp [h0], by omega, Or.inl (by omega)⟩

/-- two different magnitudes are at least 1/510 of the first apart -/
theorem mag_gap (a b : B16) (h : a.mag ≠ b.mag) : (a.mag : ℤ) ≤ 510 * |(a.mag : ℤ) - b.mag| := by
  obtain ⟨m, k, ha, hm, hk⟩ := a.mag_shape
  obtain ⟨m', k', hb, hm', hk'⟩ := b.mag_shape
  rw [ha, hb] at h ⊢
  rcases le_or_gt k k' with hle | hlt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : m' * 2 ^ (k + j) = (m' * 2 ^ j) * 2 ^ k := by rw [pow_add]; ring
    rw [e] at h ⊢
    have hne : m ≠ m' * 2 ^ j := fun hh => h (by rw [← hh])
    have hpos : (0 : ℤ) < 2 ^ k := by positivity
    push_cast
    have e2 : (m : ℤ) * 2 ^ k - (m' : ℤ) * 2 ^ j * 2 ^ k = ((m : ℤ) - (m' : ℤ) * 2 ^ j) * 2 ^ k := by ring
    rw [e2, abs_mul, abs_of_pos hpos]
    have hne' : (m : ℤ) - (m' : ℤ) * 2 ^ j ≠ 0 := by
      intro hh; apply hne; have : (m : ℤ) = (m' : ℤ) * 2 ^ j := by linarith
      exact_mod_cast this
    have h1 : 1 ≤ |(m : ℤ) - (m' : ℤ) * 2 ^ j| := Int.one_le_abs hne'
    have hmz : (m : ℤ) ≤ 255 := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le, mul_le_mul_of_nonneg_right hmz hpos.le]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hm128 : 128 ≤ m := by rcases hk with h | h; exact h; omega
    have e : m * 2 ^ (k' + j + 1) = (m * 2 ^ j * 2) * 2 ^ k' := by rw [pow_succ, pow_add]; ring
    rw [e]
    have hpos : (0 : ℤ) < 2 ^ k' := by positivity
    have hj : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    push_cast
    have e2 : (m : ℤ) * 2 ^ j * 2 * 2 ^ k' - (m' : ℤ) * 2 ^ k' = ((m : ℤ) * 2 ^ j * 2 - (m' : ℤ)) * 2 ^ k' := by ring
    rw [e2, abs_mul, abs_of_pos hpos]
    have hm1 : (128 : ℤ) ≤ m := by exact_mod_cast hm128
    have hm2 : (m : ℤ) ≤ 255 := by exact_mod_cast hm
    have hm3 : (m' : ℤ) ≤ 255 := by exact_mod_cast hm'
    have h3 : (0 : ℤ) < (m : ℤ) * 2 ^ j * 2 - (m' : ℤ) := by nlinarith
    rw [abs_of_pos h3]
    have h4 : (m : ℤ) * 2 ^ j * 2 ≤ 510 * ((m : ℤ) * 2 ^ j * 2 - (m' : ℤ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 hpos.le]

theorem toNat_split (a : B16) : a.toNat = (if a.neg then 32768 else 0) + a.ex * 128 + a.fr := by
  have h := a.isLt
  unfold neg ex fr
  by_cases hs : 32768 ≤ a.toNat <;> simp [hs] <;> omega

/-- the magnitude determines exponent and fraction -/
theorem mag_inj (a b : B16) (h : a.mag = b.mag) : a.ex = b.ex ∧ a.fr = b.fr := by
  have ha := a.fr_lt; have hb := b.fr_lt
  unfold mag at h
  by_cases h0 : a.ex = 0 <;> by_cases h1 : b.ex = 0
  · simp [h0, h1] at h; exact ⟨by omega, h⟩
  · exfalso
    simp [h0, h1] at h
    have : 1 ≤ 2 ^ (b.ex - 1) := Nat.one_le_two_pow
    nlinarith
  · exfalso
    simp [h0, h1] at h
    have : 1 ≤ 2 ^ (a.ex - 1) := Nat.one_le_two_pow
    nlinarith
  · simp only [h0, h1, ite_false] at h
    rcases lt_trichotomy a.ex b.ex with hl | he | hl
    · exfalso
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (show a.ex - 1 < b.ex - 1 by omega)
      rw [hj, show a.ex - 1 + j + 1 = (a.ex - 1) + (j + 1) by ring, pow_add] at h
      have h2 : 2 ≤ 2 ^ (j + 1) := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp : 0 < 2 ^ (a.ex - 1) := by positivity
      have h3 : 128 + a.fr = (128 + b.fr) * 2 ^ (j + 1) := by
        apply Nat.eq_of_mul_eq_mul_right hp; rw [h]; ring
      nlinarith
    · rw [he] at h
      have hp : 0 < 2 ^ (b.ex - 1) := by positivity
      exact ⟨he, by have := Nat.eq_of_mul_eq_mul_right hp h; omega⟩
    · exfalso
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (show b.ex - 1 < a.ex - 1 by omega)
      rw [hj, show b.ex - 1 + j + 1 = (b.ex - 1) + (j + 1) by ring, pow_add] at h
      have h2 : 2 ≤ 2 ^ (j + 1) := by calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp : 0 < 2 ^ (b.ex - 1) := by positivity
      have h3 : 128 + b.fr = (128 + a.fr) * 2 ^ (j + 1) := by
        apply Nat.eq_of_mul_eq_mul_right hp; rw [← h]; ring
      nlinarith

theorem abs_ival (a : B16) : |a.ival| = a.mag := by
  unfold ival; split_ifs <;> simp

theorem ival_inj {a b : B16} (h : a.ival = b.ival) (h0 : a.ival ≠ 0) : a = b := by
  have hm : a.mag = b.mag := by
    have h1 := a.abs_ival; have h2 := b.abs_ival
    rw [h] at h1; have : (a.mag : ℤ) = b.mag := by rw [← h1, h2]
    exact_mod_cast this
  have hpos : (0 : ℤ) < a.mag := by rw [← a.abs_ival]; exact abs_pos.mpr h0
  obtain ⟨he, hf⟩ := mag_inj a b hm
  have hn : a.neg = b.neg := by
    unfold ival at h
    rw [← hm] at h
    cases ha : a.neg <;> cases hb : b.neg <;> simp [ha, hb] at h ⊢ <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [a.toNat_split, b.toNat_split, hn, he, hf]

theorem ival_gap (a b : B16) (h : a.ival ≠ b.ival) : |a.ival| ≤ 510 * |a.ival - b.ival| := by
  rw [a.abs_ival]
  have hb0 : (0 : ℤ) ≤ b.mag := by positivity
  have ha0 : (0 : ℤ) ≤ a.mag := by positivity
  by_cases hm : a.mag = b.mag
  · -- opposite signs
    unfold ival at h ⊢
    rw [← hm] at h ⊢
    cases ha : a.neg <;> cases hb : b.neg <;> simp [ha, hb] at h ⊢
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  · have hg := mag_gap a b hm
    unfold ival
    cases ha : a.neg <;> cases hb : b.neg <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · exact hg
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [show -(a.mag : ℤ) - -(b.mag : ℤ) = -((a.mag : ℤ) - b.mag) by ring, abs_neg]; exact hg

/-! ### the same facts for real values -/

theorem unit_pos : (0 : ℝ) < (2 : ℝ) ^ (-133 : ℤ) := by positivity

theorem val_eq_zero {a : B16} : a.val = 0 ↔ a.ival = 0 := by
  unfold val; constructor
  · intro h; rcases mul_eq_zero.mp h with h | h
    · exact_mod_cast h
    · exact absurd h unit_pos.ne'
  · intro h; rw [h]; simp

theorem val_inj {a b : B16} (h : a.val = b.val) (h0 : a.val ≠ 0) : a = b := by
  have : a.ival = b.ival := by
    unfold val at h; have := mul_right_cancel₀ unit_pos.ne' h; exact_mod_cast this
  exact ival_inj this (fun hh => h0 (val_eq_zero.mpr hh))

theorem val_gap {a b : B16} (h : a.val ≠ b.val) : |a.val| ≤ 510 * |a.val - b.val| := by
  have hi : a.ival ≠ b.ival := fun hh => h (by unfold val; rw [hh])
  have hg : (|a.ival| : ℝ) ≤ 510 * |(a.ival : ℝ) - b.ival| := by exact_mod_cast ival_gap a b hi
  unfold val
  rw [← sub_mul, abs_mul, abs_mul, abs_of_pos unit_pos]
  nlinarith [mul_le_mul_of_nonneg_right hg unit_pos.le]

/-- every `m * 2^k` with `m < 256` is a magnitude -/
theorem exists_mag (k : ℕ) : ∀ m : ℕ, m < 256 → k ≤ 253 → ∀ s : Bool, ∃ a : B16, a.neg = s ∧ a.fin ∧ a.mag = m * 2 ^ k := by
  have mk : ∀ (s : Bool) (e f : ℕ), e < 255 → f < 128 → ∃ a : B16, a.neg = s ∧ a.ex = e ∧ a.fr = f := by
    intro s e f he hf
    refine ⟨BitVec.ofNat 16 ((if s then 32768 else 0) + e * 128 + f), ?_, ?_, ?_⟩ <;>
      cases s <;> simp [neg, ex, fr, BitVec.toNat_ofNat] <;> omega
  induction k with
  | zero =>
    intro m hm _ s
    by_cases h : m < 128
    · obtain ⟨a, h1, h2, h3⟩ := mk s 0 m (by norm_num) h
      exact ⟨a, h1, by simp [fin, h2], by simp [mag, h2, h3]⟩
    · obtain ⟨a, h1, h2, h3⟩ := mk s 1 (m - 128) (by norm_num) (by omega)
      exact ⟨a, h1, by simp [fin, h2], by simp [mag, h2, h3]; omega⟩
  | succ k ih =>
    intro m hm hk s
    by_cases h : m < 128
    · obtain ⟨a, h1, h2, h3⟩ := ih (2 * m) (by omega) (by omega) s
      exact ⟨a, h1, h2, by rw [h3, pow_succ]; ring⟩
    · obtain ⟨a, h1, h2, h3⟩ := mk s (k + 2) (m - 128) (by omega) (by omega)
      refine ⟨a, h1, by simp [fin, h2]; omega, ?_⟩
      have : 128 + (m - 128) = m := by omega
      simp [mag, h2, h3, this]

/-- whole numbers up to 256 times a power of two are bfloat16 values -/
theorem exists_val (z e : ℤ) (hz : |z| ≤ 256) (he : -133 ≤ e) (he' : e ≤ 119) : ∃ a : B16, a.fin ∧ a.val = z * (2 : ℝ) ^ e := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + 133 by omega)
  have key : ∀ (m k : ℕ) (z : ℤ), m < 256 → k ≤ 253 → |z| = m → ∃ a : B16, a.fin ∧ a.ival = z * 2 ^ k := by
    intro m k z hm hk hzm
    obtain ⟨a, h1, h2, h3⟩ := exists_mag k m hm hk (decide (z < 0))
    refine ⟨a, h2, ?_⟩
    unfold ival; rw [h1, h3]
    by_cases hneg : z < 0
    · simp [hneg]; rw [abs_of_neg hneg] at hzm; rw [← hzm]; ring
    · simp [hneg]; rw [abs_of_nonneg (by omega)] at hzm; rw [← hzm]
  have fin' : ∃ a : B16, a.fin ∧ a.ival = z * 2 ^ k := by
    by_cases h256 : |z| = 256
    · obtain ⟨a, h1, h2⟩ := key 128 (k + 1) (z / 2) (by norm_num) (by omega) (by
        rcases abs_eq (by norm_num : (0:ℤ) ≤ 256) |>.mp h256 with h | h <;> rw [h] <;> norm_num)
      refine ⟨a, h1, ?_⟩
      rw [h2, pow_succ]
      rcases abs_eq (by norm_num : (0:ℤ) ≤ 256) |>.mp h256 with h | h <;> rw [h] <;> norm_num <;> ring
    · have h9 : (z.natAbs : ℤ) = |z| := (Int.abs_eq_natAbs z).symm
      exact key z.natAbs k z (by omega) (by omega) (by simp)
  obtain ⟨a, h1, h2⟩ := fin'
  refine ⟨a, h1, ?_⟩
  unfold val
  rw [h2]
  have : e = (k : ℤ) + (-133) := by omega
  rw [this, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  push_cast; rw [zpow_natCast]; ring

/-! ### rounding -/

theorem IsRound.fin {t : ℝ} {r : B16} (h : IsRound t r) : r.fin := h.1

/-- a value that is representable is returned exactly -/
theorem IsRound.exact {t : ℝ} {r b : B16} (h : IsRound t r) (hb : b.fin) (ht : t = b.val) : r.val = b.val := by
  have := h.2 b hb
  rw [ht, sub_self, abs_zero] at this
  have := abs_nonpos_iff.mp this
  linarith

/-- anything within 1/1024 of a representable number rounds to its bit pattern -/
theorem IsRound.snap {t : ℝ} {r b : B16} (h : IsRound t r) (hb : b.fin) (h0 : b.val ≠ 0)
    (ht : |t - b.val| ≤ |b.val| / 1024) : r = b := by
  by_contra hne
  have hv : b.val ≠ r.val := fun hh => hne (val_inj hh h0).symm
  have hg := val_gap hv
  have h1 := h.2 b hb
  have h2 : |b.val - r.val| ≤ |t - b.val| + |t - r.val| := by
    have := abs_sub_le b.val t r.val
    rwa [abs_sub_comm b.val t] at this
  have h3 : 0 < |b.val| := abs_pos.mpr h0
  linarith

/-- adding something below the last bits changes nothing -/
theorem IsRound.absorb {x y : ℝ} {r b : B16} (h : IsRound (x + y) r) (hb : b.fin) (hx : x = b.val) (h0 : b.val ≠ 0)
    (hy : |y| ≤ |b.val| / 1024) : r = b :=
  h.snap hb h0 (by rw [hx]; simpa using hy)

theorem IsRound.zero {r : B16} (h : IsRound 0 r) : r.val = 0 := by
  have := h.exact (b := 0#16) (by decide) (by simp [val, ival, mag, ex, fr, neg])
  simpa [val, ival, mag, ex, fr, neg] using this

theorem IsRound.of_int {t : ℝ} {r : B16} (h : IsRound t r) (z e : ℤ) (hz : |z| ≤ 256) (he : -133 ≤ e) (he' : e ≤ 119)
    (ht : t = z * (2:ℝ) ^ e) : r.val = z * (2:ℝ) ^ e := by
  obtain ⟨b, h1, h2⟩ := exists_val z e hz he he'
  rw [h.exact h1 (by rw [ht, h2]), h2]

/-- rounding cannot cross a representable number -/
theorem IsRound.le {t : ℝ} {r b : B16} (h : IsRound t r) (hb : b.fin) (ht : t ≤ b.val) : r.val ≤ b.val := by
  by_contra hlt; rw [not_le] at hlt
  have := h.2 b hb
  rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at this
  linarith

/-- relative error of rounding: at most 2^-8, plus half of the smallest unit -/
theorem IsRound.err {t : ℝ} {r : B16} (h : IsRound t r) (ht : |t| ≤ (2:ℝ) ^ (120:ℤ)) :
    |r.val - t| ≤ |t| / 256 + (2:ℝ) ^ (-134 : ℤ) := by
  have main : ∀ e : ℤ, -133 ≤ e → e ≤ 119 → |t| < 256 * (2:ℝ) ^ e → |r.val - t| ≤ (2:ℝ) ^ e / 2 := by
    intro e h1 h2 h3
    have hp : (0:ℝ) < (2:ℝ) ^ e := by positivity
    have hz : |round (t / (2:ℝ) ^ e)| ≤ 256 := by
      have h4 : |t / (2:ℝ) ^ e| < 256 := by rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]; exact h3
      have h5 := abs_sub_round (t / (2:ℝ) ^ e)
      have h6 : |(round (t / (2:ℝ) ^ e) : ℝ)| < 257 := by
        have := abs_sub_abs_le_abs_sub ((round (t / (2:ℝ) ^ e) : ℝ)) (t / (2:ℝ) ^ e)
        rw [abs_sub_comm] at this
        linarith
      have h7 : |round (t / (2:ℝ) ^ e)| < 257 := by exact_mod_cast h6
      omega
    obtain ⟨b, hb1, hb2⟩ := exists_val _ e hz h1 h2
    have h8 := h.2 b hb1
    rw [abs_sub_comm]
    refine h8.trans ?_
    rw [hb2]
    have h5 := abs_sub_round (t / (2:ℝ) ^ e)
    have : t - (round (t / (2:ℝ) ^ e) : ℝ) * (2:ℝ) ^ e = (t / (2:ℝ) ^ e - round (t / (2:ℝ) ^ e)) * (2:ℝ) ^ e := by
      field_simp
    rw [this, abs_mul, abs_of_pos hp]
    nlinarith
  have hq : (0:ℝ) < (2:ℝ) ^ (-134 : ℤ) := by positivity
  by_cases hs : |t| < (2:ℝ) ^ (-126 : ℤ)
  · have := main (-133) (by norm_num) (by norm_num) (by
      calc |t| < (2:ℝ) ^ (-126 : ℤ) := hs
        _ ≤ 256 * (2:ℝ) ^ (-133 : ℤ) := by norm_num [zpow_neg])
    have e1 : (2:ℝ) ^ (-133 : ℤ) / 2 = (2:ℝ) ^ (-134 : ℤ) := by
      rw [show (-133 : ℤ) = -134 + 1 by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [e1] at this
    exact this.trans (le_add_of_nonneg_left (by positivity))
  · rw [not_lt] at hs
    have hpos : 0 < |t| := lt_of_lt_of_le (by positivity) hs
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hpos (by norm_num : (1:ℝ) < 2)
    have hn3 : -127 < n := by
      have : (2:ℝ) ^ (-126 : ℤ) < (2:ℝ) ^ (n + 1) := lt_of_le_of_lt hs hn2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
      omega
    have hn4 : n ≤ 120 := by
      have : (2:ℝ) ^ n ≤ (2:ℝ) ^ (120:ℤ) := hn1.trans ht
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    have e2 : (2:ℝ) ^ n = 128 * (2:ℝ) ^ (n - 7) := by
      rw [show (128:ℝ) = (2:ℝ) ^ (7:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring
    have e3 : (2:ℝ) ^ (n + 1) = 256 * (2:ℝ) ^ (n - 7) := by
      rw [show (256:ℝ) = (2:ℝ) ^ (8:ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring
    have := main (n - 7) (by omega) (by omega) (by rw [← e3]; exact hn2)
    rw [e2] at hn1
    linarith

end B16
