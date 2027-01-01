/-
Chip.ArithModel: the rules about single operations can be met.  The rounding of 16-bit floats (eight significant bits, to the nearest, ties to the even one), taken for all rational
numbers, together with two simple activation functions satisfies every rule of `Arith`.
-/
import Chip.Arith

namespace Chip

/-! ### the nearest whole number, ties to the even one -/

/-- the nearest whole number; in the middle between two, the even one -/
def near (x : ℚ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋ else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1 else if ⌊x⌋ % 2 = 0 then ⌊x⌋ else ⌊x⌋ + 1

theorem near_spec (x : ℚ) : |x - near x| ≤ 1 / 2 ∧ (|x - near x| = 1 / 2 → near x % 2 = 0) := by
  have h0 : (⌊x⌋ : ℚ) ≤ x := Int.floor_le x
  have h1 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  unfold near
  split_ifs with a b c
  · rw [abs_of_nonneg (by linarith)]
    exact ⟨a.le, fun h => absurd h (ne_of_lt a)⟩
  · push_cast
    rw [abs_of_nonpos (by linarith)]
    exact ⟨by linarith, fun h => by exfalso; linarith⟩
  · have e : x - ⌊x⌋ = 1 / 2 := le_antisymm (not_lt.mp b) (not_lt.mp a)
    rw [e]; exact ⟨by norm_num [abs_of_pos], fun _ => c⟩
  · have e : x - ⌊x⌋ = 1 / 2 := le_antisymm (not_lt.mp b) (not_lt.mp a)
    push_cast
    rw [show x - (⌊x⌋ + 1) = -(1 / 2) by linarith, abs_neg]
    exact ⟨by norm_num [abs_of_pos], fun _ => by omega⟩

/-- the two properties of `near_spec` hold for one whole number only -/
theorem near_unique {x : ℚ} {z : ℤ} (h : |x - z| ≤ 1 / 2) (ht : |x - z| = 1 / 2 → z % 2 = 0) : near x = z := by
  obtain ⟨a, b⟩ := near_spec x
  by_contra hne
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hq : ((near x : ℤ) : ℚ) + 1 ≤ z := by exact_mod_cast hlt
    have e1 : x - near x = 1 / 2 := by linarith
    have e2 : x - z = -(1 / 2) := by linarith
    have b' := b (by rw [e1]; norm_num [abs_of_pos])
    have t' := ht (by rw [e2, abs_neg]; norm_num [abs_of_pos])
    have : ((z : ℤ) : ℚ) = near x + 1 := by linarith
    have : z = near x + 1 := by exact_mod_cast this
    omega
  · have hq : ((z : ℤ) : ℚ) + 1 ≤ near x := by exact_mod_cast hlt
    have e1 : x - near x = -(1 / 2) := by linarith
    have e2 : x - z = 1 / 2 := by linarith
    have b' := b (by rw [e1, abs_neg]; norm_num [abs_of_pos])
    have t' := ht (by rw [e2]; norm_num [abs_of_pos])
    have : ((near x : ℤ) : ℚ) = z + 1 := by linarith
    have : near x = z + 1 := by exact_mod_cast this
    omega

theorem near_close {x : ℚ} {z : ℤ} (h : |x - z| < 1 / 2) : near x = z := near_unique h.le fun e => absurd e (ne_of_lt h)
theorem near_int (z : ℤ) : near z = z := near_close (by rw [sub_self, abs_zero]; norm_num)
theorem near_neg (x : ℚ) : near (-x) = -near x := by
  obtain ⟨a, b⟩ := near_spec x
  have e : |-x - ((-near x : ℤ) : ℚ)| = |x - near x| := by push_cast; rw [show -x - -(near x : ℚ) = -(x - near x) by ring, abs_neg]
  exact near_unique (by rw [e]; exact a) fun h => by rw [e] at h; have := b h; omega
theorem near_mono {x y : ℚ} (h : x ≤ y) : near x ≤ near y := by
  by_contra hc
  have hc : near y + 1 ≤ near x := by omega
  have hq : ((near y : ℤ) : ℚ) + 1 ≤ near x := by exact_mod_cast hc
  have a := (abs_le.mp (near_spec x).1).1
  have b := (abs_le.mp (near_spec y).1).2
  have : x = y := by linarith
  rw [this] at hc; omega

/-! ### eight significant bits -/

/-- the step between neighbouring numbers of eight significant bits at the size of `y` -/
def step8 (y : ℚ) : ℚ := (2 : ℚ) ^ (Int.log 2 |y| - 7)

/-- `y` rounded to eight significant bits: to the nearest such number, ties to the even one -/
def round8 (y : ℚ) : ℚ := if y = 0 then 0 else near (y / step8 y) * step8 y

theorem step8_pos (y : ℚ) : 0 < step8 y := by unfold step8; positivity
theorem round8_zero : round8 0 = 0 := by unfold round8; rw [ite_eq_left rfl]
theorem round8_neg (y : ℚ) : round8 (-y) = -round8 y := by
  by_cases h : y = 0
  · subst h; simp [round8_zero]
  · unfold round8
    have e : step8 (-y) = step8 y := by unfold step8; rw [abs_neg]
    rw [ite_eq_right (neg_ne_zero.mpr h), ite_eq_right h, e, neg_div, near_neg]; push_cast; ring

theorem log_of {y : ℚ} {e : ℤ} (h1 : (2 : ℚ) ^ e ≤ y) (h2 : y < (2 : ℚ) ^ (e + 1)) : Int.log 2 y = e := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) h1
  have a : e ≤ Int.log 2 y := (Int.zpow_le_iff_le_log (b := 2) (by norm_num) y0).mp (by exact_mod_cast h1)
  have b : Int.log 2 y < e + 1 := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) y0).mp (by exact_mod_cast h2)
  omega

/-- the rounded value of a positive number whose size is known -/
theorem round8_of {y : ℚ} {e : ℤ} (h1 : (2 : ℚ) ^ e ≤ y) (h2 : y < (2 : ℚ) ^ (e + 1)) : round8 y = near (y / (2 : ℚ) ^ (e - 7)) * (2 : ℚ) ^ (e - 7) := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) h1
  unfold round8 step8
  rw [ite_eq_right (ne_of_gt y0), abs_of_pos y0, log_of h1 h2]

theorem size_of {y : ℚ} (h : 0 < y) : ∃ e : ℤ, (2 : ℚ) ^ e ≤ y ∧ y < (2 : ℚ) ^ (e + 1) :=
  ⟨Int.log 2 y, by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) h, by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) y⟩

/-- a number with at most eight significant bits is a whole number of steps of any number that is not smaller -/
theorem grid {z k e : ℤ} (hz : |z| ≤ 256) (h : (2 : ℚ) ^ e ≤ z * (2 : ℚ) ^ k) : ∃ m : ℤ, (z : ℚ) * (2 : ℚ) ^ k = m * (2 : ℚ) ^ (e - 7) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  by_cases hk : e - 7 ≤ k
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (e - 7) + n := ⟨(k - (e - 7)).toNat, by omega⟩
    refine ⟨z * 2 ^ n, ?_⟩
    rw [hn, zpow_add₀ two, zpow_natCast]; push_cast; ring
  · have hk : k + 8 ≤ e := by omega
    have z1 : (z : ℚ) ≤ 256 := by exact_mod_cast (abs_le.mp hz).2
    have p : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have a : (z : ℚ) * (2 : ℚ) ^ k ≤ 256 * (2 : ℚ) ^ k := mul_le_mul_of_nonneg_right z1 p.le
    have b : 256 * (2 : ℚ) ^ k = (2 : ℚ) ^ (k + 8) := by rw [zpow_add₀ two]; norm_num; ring
    have c : (2 : ℚ) ^ (k + 8) ≤ (2 : ℚ) ^ e := zpow_le_zpow_right₀ (by norm_num) hk
    refine ⟨128, ?_⟩
    have d : (128 : ℚ) * (2 : ℚ) ^ (e - 7) = (2 : ℚ) ^ e := by rw [zpow_sub₀ two]; norm_num; ring
    push_cast
    rw [d]; exact le_antisymm (by linarith) h

/-- rounding does not cross a number with at most eight significant bits, upwards … -/
theorem round8_le {y : ℚ} {z k : ℤ} (hz : |z| ≤ 256) (h : y ≤ z * (2 : ℚ) ^ k) : round8 y ≤ z * (2 : ℚ) ^ k := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  rcases lt_trichotomy y 0 with hy | hy | hy
  · -- a negative number: either the bound is not negative, or it is a whole number of steps too, or it lies above `- 2 ^ e`
    obtain ⟨e, e1, e2⟩ := size_of (neg_pos.mpr hy)
    have r : round8 y = -(near (-y / (2 : ℚ) ^ (e - 7)) * (2 : ℚ) ^ (e - 7)) := by rw [← round8_of e1 e2, round8_neg, neg_neg]
    have p : (0 : ℚ) < (2 : ℚ) ^ (e - 7) := by positivity
    have d : (128 : ℚ) * (2 : ℚ) ^ (e - 7) = (2 : ℚ) ^ e := by rw [zpow_sub₀ two]; norm_num; ring
    rw [r]
    by_cases hg : (2 : ℚ) ^ e ≤ ((-z : ℤ) : ℚ) * (2 : ℚ) ^ k
    · obtain ⟨m, hm⟩ := grid (z := -z) (by rwa [abs_neg]) hg
      push_cast at hm
      have a : (m : ℚ) ≤ -y / (2 : ℚ) ^ (e - 7) := by rw [le_div_iff₀ p, ← hm]; linarith
      have b := near_mono a
      rw [near_int] at b
      have b' : (m : ℚ) ≤ near (-y / (2 : ℚ) ^ (e - 7)) := by exact_mod_cast b
      have := mul_le_mul_of_nonneg_right b' p.le
      linarith
    · have a : ((128 : ℤ) : ℚ) ≤ -y / (2 : ℚ) ^ (e - 7) := by rw [le_div_iff₀ p]; push_cast; rw [d]; exact e1
      have b := near_mono a
      rw [near_int] at b
      have b' : ((128 : ℤ) : ℚ) ≤ near (-y / (2 : ℚ) ^ (e - 7)) := by exact_mod_cast b
      have := mul_le_mul_of_nonneg_right b' p.le
      push_cast at this hg
      rw [d] at this
      have := not_le.mp hg
      linarith
  · subst hy; rwa [round8_zero]
  · obtain ⟨e, e1, e2⟩ := size_of hy
    have p : (0 : ℚ) < (2 : ℚ) ^ (e - 7) := by positivity
    obtain ⟨m, hm⟩ := grid hz (e1.trans h)
    rw [round8_of e1 e2, hm]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    have a : y / (2 : ℚ) ^ (e - 7) ≤ m := by rw [div_le_iff₀ p, ← hm]; exact h
    have b := near_mono a
    rw [near_int] at b
    exact_mod_cast b

/-- … and downwards -/
theorem le_round8 {y : ℚ} {z k : ℤ} (hz : |z| ≤ 256) (h : z * (2 : ℚ) ^ k ≤ y) : z * (2 : ℚ) ^ k ≤ round8 y := by
  have := round8_le (y := -y) (z := -z) (k := k) (by rwa [abs_neg]) (by push_cast; linarith)
  rw [round8_neg] at this
  push_cast at this
  linarith

theorem round8_exact {z k : ℤ} (hz : |z| ≤ 256) : round8 (z * (2 : ℚ) ^ k) = z * (2 : ℚ) ^ k := le_antisymm (round8_le hz le_rfl) (le_round8 hz le_rfl)

theorem round8_mono_pos {y y' : ℚ} (h0 : 0 < y) (h : y ≤ y') : round8 y ≤ round8 y' := by
  obtain ⟨e, e1, e2⟩ := size_of h0
  obtain ⟨f, f1, f2⟩ := size_of (h0.trans_le h)
  have p : (0 : ℚ) < (2 : ℚ) ^ (e - 7) := by positivity
  by_cases hf : y' < (2 : ℚ) ^ (e + 1)
  · rw [round8_of e1 e2, round8_of (e1.trans h) hf]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    exact_mod_cast near_mono (div_le_div_of_nonneg_right h p.le)
  · have a := round8_le (y := y) (z := 1) (k := e + 1) (by norm_num) (by push_cast; linarith)
    have b := le_round8 (y := y') (z := 1) (k := e + 1) (by norm_num) (by push_cast; linarith [not_lt.mp hf])
    exact a.trans b

theorem round8_mono {y y' : ℚ} (h : y ≤ y') : round8 y ≤ round8 y' := by
  rcases lt_or_ge 0 y with h0 | h0
  · exact round8_mono_pos h0 h
  · rcases lt_or_ge y' 0 with h1 | h1
    · have := round8_mono_pos (y := -y') (y' := -y) (by linarith) (by linarith)
      rw [round8_neg, round8_neg] at this
      linarith
    · have a := round8_le (y := y) (z := 0) (k := 0) (by norm_num) (by simpa using h0)
      have b := le_round8 (y := y') (z := 0) (k := 0) (by norm_num) (by simpa using h1)
      exact a.trans b

/-- a number within less than half a step of a whole number of steps -/
theorem round8_close {y : ℚ} {m e : ℤ} (h1 : (2 : ℚ) ^ e ≤ y) (h2 : y < (2 : ℚ) ^ (e + 1)) (h : |y - m * (2 : ℚ) ^ (e - 7)| < (2 : ℚ) ^ (e - 7) / 2) :
    round8 y = m * (2 : ℚ) ^ (e - 7) := by
  have p : (0 : ℚ) < (2 : ℚ) ^ (e - 7) := by positivity
  rw [round8_of h1 h2, near_close (z := m)]
  have : y / (2 : ℚ) ^ (e - 7) - m = (y - m * (2 : ℚ) ^ (e - 7)) / (2 : ℚ) ^ (e - 7) := by field_simp
  rw [this, abs_div, abs_of_pos p, div_lt_iff₀ p]; linarith

theorem round8_near_pos {y y' : ℚ} {z k : ℤ} (hz : |z| ≤ 256) (hy : y = z * (2 : ℚ) ^ k) (y0 : 0 < y) (h : |y' - y| ≤ y / 600) : round8 y' = y := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨e, e1, e2⟩ := size_of y0
  obtain ⟨m, hm⟩ := grid hz (by rw [← hy]; exact e1)
  rw [← hy] at hm
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (2 : ℚ) ^ (e - 7) := ⟨_, rfl⟩
  have p : 0 < u := by rw [hu]; positivity
  have d0 : (2 : ℚ) ^ e = 128 * u := by rw [hu, zpow_sub₀ two]; norm_num; ring
  have d1 : (2 : ℚ) ^ (e + 1) = 256 * u := by rw [zpow_add₀ two, d0]; norm_num; ring
  rw [← hu] at hm
  rw [hm, d0] at e1
  rw [hm, d1] at e2
  have m1 : (128 : ℤ) ≤ m := by exact_mod_cast le_of_mul_le_mul_right e1 p
  have m2 : m < 256 := by exact_mod_cast lt_of_mul_lt_mul_right e2 p.le
  have m3 : (m : ℚ) ≤ 255 := by exact_mod_cast (show m ≤ 255 by omega)
  have m4 : (m : ℚ) * u ≤ 255 * u := mul_le_mul_of_nonneg_right m3 p.le
  obtain ⟨a, b⟩ := abs_le.mp h
  rw [hm] at a b h
  by_cases hl : (2 : ℚ) ^ e ≤ y'
  · have r := round8_close (y := y') (m := m) (e := e) hl (by rw [d1]; linarith) (by rw [← hu]; exact lt_of_le_of_lt h (by linarith))
    rw [r, ← hu, hm]
  · -- just below a power of two the steps are half as wide
    have hl := not_le.mp hl
    rw [d0] at hl
    have m5 : m = 128 := by
      by_contra hc
      have : (129 : ℚ) ≤ m := by exact_mod_cast (show 129 ≤ m by omega)
      have : 129 * u ≤ m * u := mul_le_mul_of_nonneg_right this p.le
      linarith
    subst m5
    push_cast at a b h hm
    have v : (2 : ℚ) ^ (e - 1 - 7) = u / 2 := by rw [hu, show e - 1 - 7 = (e - 7) - 1 by ring, zpow_sub₀ two]; norm_num
    have c0 : (2 : ℚ) ^ (e - 1) = 64 * u := by rw [zpow_sub₀ two, d0]; norm_num; ring
    have r := round8_close (y := y') (m := 256) (e := e - 1) (by rw [c0]; linarith) (by rw [show e - 1 + 1 = e by ring, d0]; exact hl)
      (by rw [v]; push_cast; rw [show y' - 256 * (u / 2) = y' - 128 * u by ring]; exact lt_of_le_of_lt h (by linarith))
    rw [r, v, hm]; push_cast; ring

/-! ### the model -/

/-- **An arithmetic that follows all rules**: rounding to eight significant bits, to the nearest number and in the middle to the even one; `max y 0` for the activation; a step from 0 to 1 for the
write gate. -/
def model : Arith where
  rb := round8
  rb_short := by
    rintro y ⟨z, e, hz, _, _, rfl⟩
    exact round8_exact hz
  rb_mono _ _ h := round8_mono h
  rb_near := by
    rintro y y' ⟨z, e, hz, _, _, hy⟩ h
    rcases lt_trichotomy y 0 with h0 | h0 | h0
    · have := round8_near_pos (y := -y) (y' := -y') (z := -z) (k := e) (by rwa [abs_neg]) (by rw [hy]; push_cast; ring) (by linarith)
        (by rw [show -y' - -y = -(y' - y) by ring, abs_neg, ← abs_of_neg h0]; exact h)
      rw [round8_neg] at this
      linarith
    · rw [h0] at h ⊢
      rw [abs_zero, zero_div, sub_zero] at h
      rw [abs_nonpos_iff.mp h, round8_zero]
    · exact round8_near_pos hz hy h0 (by rwa [abs_of_pos h0] at h)
  rb_tie := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [round8_of (e := 9) (by norm_num) (by norm_num), near_unique (z := 224) (by norm_num [abs_of_neg]) (by norm_num)]; norm_num
    · rw [round8_of (e := 9) (by norm_num) (by norm_num), near_unique (z := 192) (by norm_num [abs_of_neg]) (by norm_num)]; norm_num
    · rw [round8_of (e := -1) (by norm_num) (by norm_num), near_unique (z := 256) (by norm_num [abs_of_neg]) (by norm_num)]; norm_num
    · rw [round8_of (e := 0) (by norm_num) (by norm_num), near_close (z := 128) (by norm_num [abs_of_pos])]; norm_num
  silu16 y := max y 0
  silu16_id y h := max_eq_left (by linarith)
  silu16_zero y h := max_eq_right (by rcases h with h | h <;> linarith)
  silu y := max y 0
  silu_id y h := max_eq_left (by linarith)
  silu_zero y h := max_eq_right (by rcases h with h | h <;> linarith)
  sigm y := if 0 < y then 1 else 0
  sigm_one y h := ite_eq_left (by linarith)
  sigm_zero y h := ite_eq_right (by linarith)

theorem arith_exists : Nonempty Arith := ⟨model⟩

end Chip
