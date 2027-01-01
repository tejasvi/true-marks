/-
TM.Lib32Bridge: the sum and norm clauses of the kernel rules (NetSem2.Contract3) from the single plain statement of the proven
computer's library model (Chip.Lib32, copied unchanged with its imports into Chip/, sha256 in COPIED.sha256): the library adds
and multiplies in 32 bits, in any order; each rounding is exact where 24 bits suffice, and otherwise off by at most 2^-23
relative; a 32-bit result is rounded to 16 bits to the nearest number (`Chip.LibRow`).
* glue: the rational value `qv` of a bf16 number; every bf16 number has at most 8 significant bits; `round8` is a nearest
  number with 8 bits, so a kernel result equal to `round8 s` is a nearest finite bf16 number to s (`isRound_of_round8`);
* `sum32_err`: the error of a 32-bit sum (with the limits of the format) of terms with at most 24 bits, with one factor
  1 + 2^-23 less than the number of terms that are not 0 (products of two bf16 numbers are exact in 32 bits), and 2^-125 for
  every operation at the floor of the range.
Caveats of the library model: its exponents are those of the formats only through `Lim` (below 2^-126 a result may become 0:
squares of very small numbers become 0 in 32 bits, which is harmless here); and the statement is false on ARM Neoverse-V2 with
PyTorch 2.6-2.11.
-/
import Chip.LibRange
import NetSem2.Contract3

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Lib32

/-! ## 1. bf16 numbers as rational numbers -/

/-- the value of a bf16 number as a rational number -/
def qv (a : B16) : ℚ := (a.ival : ℚ) * (2 : ℚ) ^ (-133 : ℤ)

theorem qv_val (a : B16) : ((qv a : ℚ) : ℝ) = a.val := by
  unfold qv B16.val
  rw [Rat.cast_mul, Rat.cast_zpow, Rat.cast_intCast, Rat.cast_ofNat]

/-- every bf16 number has at most 8 significant bits -/
theorem qv_bits8 (a : B16) : Chip.BitsP 8 (qv a) := by
  have hfr := a.fr_lt
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = if a.ex = 0 then a.fr else 128 + a.fr := ⟨_, rfl⟩
  have hm8 : m ≤ 2 ^ 8 := by rw [hm]; split_ifs <;> omega
  have hmag : a.mag = m * 2 ^ (a.ex - 1) := by unfold B16.mag; rw [hm]
  refine ⟨if a.neg then -(m : ℤ) else (m : ℤ), ((a.ex - 1 : ℕ) : ℤ) + (-133), ?_, ?_⟩
  · split_ifs
    · rw [abs_neg]; simp only [Nat.abs_cast]; exact_mod_cast hm8
    · simp only [Nat.abs_cast]; exact_mod_cast hm8
  · unfold qv B16.ival
    rw [hmag, zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), zpow_natCast]
    split_ifs <;> push_cast <;> ring

/-- a bf16 number below 2^128 in size is finite (infinities and NaNs have the exponent field 255) -/
theorem fin_of_small (a : B16) (h : |a.val| < (2:ℝ) ^ (128:ℤ)) : a.fin := by
  by_contra hf
  have h255 : a.ex = 255 := by unfold B16.fin at hf; push Not at hf; exact hf
  have hmag : 128 * 2 ^ 254 ≤ a.mag := by
    unfold B16.mag
    rw [h255, if_neg (by norm_num)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hv : |a.val| = (a.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
    have := B16.abs_ival a
    rw [show |(a.ival : ℝ)| = ((|a.ival| : ℤ) : ℝ) by push_cast; rfl, this]
    push_cast; rfl
  have h2 : (2:ℝ) ^ (128:ℤ) ≤ |a.val| := by
    rw [hv]
    have : ((128 * 2 ^ 254 : ℕ) : ℝ) ≤ (a.mag : ℝ) := by exact_mod_cast hmag
    calc (2:ℝ) ^ (128:ℤ) = ((128 * 2 ^ 254 : ℕ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by norm_num
      _ ≤ (a.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
  linarith

/-- **`round8` is a nearest number with eight significant bits** (the proof of `Chip.ieee32_round` for eight bits) -/
theorem round8_nearest (x : ℚ) : ∀ z, Chip.BitsP 8 z → |Chip.round8 x - x| ≤ |z - x| := by
  rw [← Chip.roundP_eight]
  by_cases h0 : x = 0
  · subst h0; intro z _; rw [Chip.roundP_zero]; simp
  obtain ⟨e, h1, h2⟩ := Chip.size_of (abs_pos.mpr h0)
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have hy := Chip.roundP_of (p := 8) h1 h2
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = (2 : ℚ) ^ (e - (8 : ℕ) + 1) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at hy
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = x / q := ⟨_, rfl⟩
  have hx : x = t * q := by rw [ht, div_mul_cancel₀ _ (ne_of_gt q0)]
  rw [← ht] at hy
  obtain ⟨s1, -⟩ := Chip.near_spec t
  have dist : ∀ m : ℤ, |(m : ℚ) * q - x| = |t - m| * q := fun m => by
    rw [hx, ← sub_mul, abs_mul, abs_of_pos q0, abs_sub_comm]
  have dy : |Chip.roundP 8 x - x| = |t - Chip.near t| * q := by rw [hy]; exact dist _
  have other : ∀ m : ℤ, m ≠ Chip.near t → 1 / 2 ≤ |t - m| := fun m hm => by
    have a : (1 : ℚ) ≤ |((m - Chip.near t : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm)
    have b : |((m - Chip.near t : ℤ) : ℚ)| ≤ |t - m| + |t - Chip.near t| := by
      have : ((m - Chip.near t : ℤ) : ℚ) = -(t - m) + (t - Chip.near t) := by push_cast; ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have whole : ∀ m : ℤ, |Chip.roundP 8 x - x| ≤ |(m : ℚ) * q - x| := fun m => by
    rw [dy, dist]
    by_cases hm : m = Chip.near t
    · rw [hm]
    · exact mul_le_mul_of_nonneg_right (s1.trans (other m hm)) q0.le
  have e7 : (2 : ℚ) ^ e = 2 ^ 7 * q := by
    rw [hq, show (2:ℚ) ^ 7 = (2:ℚ) ^ (7:ℤ) by norm_num, ← zpow_add₀ two]
    congr 1; push_cast; ring
  have below : ∀ z : ℚ, |z| < (2 : ℚ) ^ e → |Chip.roundP 8 x - x| < |z - x| := fun z hz => by
    obtain ⟨z1, z2⟩ := abs_lt.mp hz
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at h1
      have := whole (-2 ^ 7)
      rw [show ((-2 ^ 7 : ℤ) : ℚ) * q = -(2 : ℚ) ^ e by rw [e7]; push_cast; ring] at this
      refine this.trans_lt ?_
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_pos hp] at h1
      have := whole (2 ^ 7)
      rw [show ((2 ^ 7 : ℤ) : ℚ) * q = (2 : ℚ) ^ e by rw [e7]; push_cast; ring] at this
      refine this.trans_lt ?_
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
      linarith
  intro z hz
  by_cases hl : (2 : ℚ) ^ e ≤ |z|
  · obtain ⟨w, k, hw, rfl⟩ := hz
    obtain ⟨m, hm⟩ := Chip.stepP_grid (p := 8) (by norm_num) hw hl
    rw [hm, ← hq]; exact whole m
  · exact (below z (not_le.mp hl)).le

/-- **a kernel result equal to `round8 s` is a nearest finite bf16 number to s** (s in the range) -/
theorem isRound_of_round8 (r : B16) (s : ℚ) (hs : |s| ≤ 2 ^ 127) (hr : qv r = Chip.round8 s) : IsRound (s : ℝ) r := by
  have hclose := Chip.roundP_close 8 s
  rw [Chip.roundP_eight] at hclose
  have hb : |Chip.round8 s| < 2 ^ 128 := by
    have h1 := abs_sub_abs_le_abs_sub (Chip.round8 s) s
    have h2 : |s| / 2 ^ 8 ≤ 2 ^ 127 / 2 ^ 8 := div_le_div_of_nonneg_right hs (by norm_num)
    have h3 : (2:ℚ) ^ 127 + 2 ^ 127 / 2 ^ 8 < 2 ^ 128 := by norm_num
    linarith
  refine ⟨fin_of_small r ?_, fun b _ => ?_⟩
  · rw [← qv_val, hr]
    rw [show (2:ℝ) ^ (128:ℤ) = (((2:ℚ) ^ 128 : ℚ) : ℝ) by norm_num]
    exact_mod_cast hb
  · rw [← qv_val r, ← qv_val b, hr, abs_sub_comm (s:ℝ), abs_sub_comm (s:ℝ)]
    exact_mod_cast round8_nearest s (qv b) (qv_bits8 b)

/-! ## 2. The error of a 32-bit sum -/

/-- the bound of `sum32_err` for n terms that are not 0, of sizes adding up to A -/
def errB (n : ℕ) (A : ℚ) : ℚ :=
  ((1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) - 1) * A + ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1)

theorem one_le_G (k : ℕ) : (1 : ℚ) ≤ (1 + 1 / 2 ^ 23 : ℚ) ^ k := one_le_pow₀ (by norm_num)

theorem G_mono {k l : ℕ} (h : k ≤ l) : (1 + 1 / 2 ^ 23 : ℚ) ^ k ≤ (1 + 1 / 2 ^ 23 : ℚ) ^ l :=
  pow_le_pow_right₀ (by norm_num) h

theorem errB_nonneg (n : ℕ) {A : ℚ} (hA : 0 ≤ A) : 0 ≤ errB n A := by
  unfold errB
  have h1 := one_le_G (n - 1)
  have h2 : (0 : ℚ) ≤ ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 := by positivity
  have h3 := mul_nonneg (sub_nonneg.mpr h1) hA
  have h4 := mul_nonneg h2 (le_trans (by norm_num) h1)
  linarith

theorem errB_mono {n m : ℕ} (h : n ≤ m) {A B : ℚ} (hA : 0 ≤ A) (hAB : A ≤ B) : errB n A ≤ errB m B := by
  unfold errB
  have g1 := G_mono (show n - 1 ≤ m - 1 by omega)
  have g0 := one_le_G (n - 1)
  have c1 : ((2 * n - 1 : ℕ) : ℚ) ≤ ((2 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 * n - 1 ≤ 2 * m - 1 by omega)
  have c0 : (0 : ℚ) ≤ ((2 * n - 1 : ℕ) : ℚ) := by positivity
  have t1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) - 1) * A ≤ ((1 + 1 / 2 ^ 23 : ℚ) ^ (m - 1) - 1) * B :=
    mul_le_mul (by linarith) hAB hA (by linarith)
  have t2 : ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) ≤
      ((2 * m - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (m - 1) :=
    mul_le_mul (div_le_div_of_nonneg_right c1 (by norm_num)) g1 (by linarith) (by positivity)
  linarith

/-- the errors of two partial sums add up within the bound of the joined list -/
theorem errB_add (na nb : ℕ) {A B : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B) : errB na A + errB nb B ≤ errB (na + nb) (A + B) := by
  unfold errB
  have ga := G_mono (show na - 1 ≤ na + nb - 1 by omega)
  have gb := G_mono (show nb - 1 ≤ na + nb - 1 by omega)
  have g0 := one_le_G (na - 1)
  have g1 := one_le_G (nb - 1)
  have c : ((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ) ≤ ((2 * (na + nb) - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * na - 1 + (2 * nb - 1) ≤ 2 * (na + nb) - 1 by omega)
  have ca : (0 : ℚ) ≤ ((2 * na - 1 : ℕ) : ℚ) := by positivity
  have cb : (0 : ℚ) ≤ ((2 * nb - 1 : ℕ) : ℚ) := by positivity
  set G := (1 + 1 / 2 ^ 23 : ℚ) ^ (na + nb - 1)
  have t1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (na - 1) - 1) * A ≤ (G - 1) * A := mul_le_mul_of_nonneg_right (by linarith) hA
  have t2 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (nb - 1) - 1) * B ≤ (G - 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have t3 : ((2 * na - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (na - 1) ≤ ((2 * na - 1 : ℕ) : ℚ) / 2 ^ 125 * G :=
    mul_le_mul_of_nonneg_left ga (by positivity)
  have t4 : ((2 * nb - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (nb - 1) ≤ ((2 * nb - 1 : ℕ) : ℚ) / 2 ^ 125 * G :=
    mul_le_mul_of_nonneg_left gb (by positivity)
  have t5 : (((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ)) / 2 ^ 125 * G ≤ ((2 * (na + nb) - 1 : ℕ) : ℚ) / 2 ^ 125 * G :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (by norm_num)) (le_trans (by norm_num) (one_le_G _))
  have e : ((2 * na - 1 : ℕ) : ℚ) / 2 ^ 125 * G + ((2 * nb - 1 : ℕ) : ℚ) / 2 ^ 125 * G =
      (((2 * na - 1 : ℕ) : ℚ) + ((2 * nb - 1 : ℕ) : ℚ)) / 2 ^ 125 * G := by ring
  linarith [t1, t2, t3, t4, t5, e]

/-- a partial sum that is not 0 has a term that is not 0 -/
theorem nz_pos_of {a : List ℚ} {x : ℚ} (e : |x - a.sum| ≤ errB (Chip.nz a) (a.map abs).sum) (x0 : x ≠ 0) :
    1 ≤ Chip.nz a := by
  by_contra h
  have h0 : Chip.nz a = 0 := by omega
  obtain ⟨s1, s2⟩ := Chip.sizes_zero (Chip.nz_zero h0)
  rw [s1, s2, h0] at e
  unfold errB at e
  norm_num at e
  exact x0 e

/-- the error of a partial sum and of the joined sum: |z - (Σa + Σb)| through x + y -/
theorem join_err (x y z sa sb : ℚ) : |z - (sa + sb)| ≤ |z - (x + y)| + (|x - sa| + |y - sb|) := by
  have h1 := abs_add_le (z - (x + y)) ((x - sa) + (y - sb))
  rw [show z - (x + y) + ((x - sa) + (y - sb)) = z - (sa + sb) by ring] at h1
  exact h1.trans (add_le_add le_rfl (abs_add_le _ _))

/-- **the error of a 32-bit sum** (with the limits of the format) of terms with at most 24 bits, of sizes adding up to at
most 2^120, at most 2^22 of them not 0: one factor 1 + 2^-23 less than the number of terms that are not 0, and 2^-125 for every
operation at the floor of the range -/
theorem sum32_err {ts : List ℚ} {s : ℚ} (h : Chip.Sum32 (Chip.Lim Chip.Op32) ts s) :
    (∀ t ∈ ts, Chip.Bits24 t) → (ts.map abs).sum ≤ 2 ^ 120 → Chip.nz ts ≤ 2 ^ 22 →
    |s - ts.sum| ≤ errB (Chip.nz ts) (ts.map abs).sum := by
  induction h with
  | none =>
    intro _ _ _
    simp only [List.sum_nil, sub_zero, abs_zero, List.map_nil]
    exact errB_nonneg _ le_rfl
  | one t =>
    intro _ _ _
    rw [List.sum_singleton, sub_self, abs_zero]
    exact errB_nonneg _ (Chip.sizes_nonneg _)
  | @prod t y hy =>
    intro hb hs _
    by_cases t0 : t = 0
    · subst t0
      rw [Chip.Lim.zero Chip.op32_rounds hy, List.sum_singleton, sub_self, abs_zero]
      exact errB_nonneg _ (Chip.sizes_nonneg _)
    · have n1 : Chip.nz [t] = 1 := by unfold Chip.nz; simp [t0]
      have hts : ([t].map abs).sum = |t| := by simp
      rw [n1, hts, List.sum_singleton]
      have hE : errB 1 |t| = 1 / 2 ^ 125 := by unfold errB; norm_num
      rw [hE]
      have ht120 : |t| ≤ 2 ^ 120 := by rw [hts] at hs; exact hs
      by_cases hlo : 1 / 2 ^ 126 ≤ |t|
      · have hin : Chip.InRange t := Or.inr ⟨hlo, ht120.trans (by norm_num)⟩
        rw [(hy.inside hin).exact (hb t (List.mem_singleton_self t)), sub_self, abs_zero]
        positivity
      · have hsm : |t| ≤ 1 / 2 ^ 126 := (not_le.mp hlo).le
        have hy2 := hy.below hsm
        calc |y - t| ≤ |y| + |t| := abs_sub _ _
          _ ≤ 1 / 2 ^ 126 + 1 / 2 ^ 126 := add_le_add hy2 hsm
          _ = 1 / 2 ^ 125 := by norm_num
  | @add a b x y _ _ iha ihb =>
    intro hb hs hn
    simp only [List.map_append, List.sum_append, Chip.nz_split] at hs hn ⊢
    have A := Chip.sizes_nonneg a
    have B := Chip.sizes_nonneg b
    have ea := iha (fun t ht => hb t (List.mem_append_left b ht)) (by linarith) (by omega)
    have eb := ihb (fun t ht => hb t (List.mem_append_right a ht)) (by linarith) (by omega)
    calc |x + y - (a.sum + b.sum)| = |(x - a.sum) + (y - b.sum)| := by congr 1; ring
      _ ≤ |x - a.sum| + |y - b.sum| := abs_add_le _ _
      _ ≤ errB (Chip.nz a) (a.map abs).sum + errB (Chip.nz b) (b.map abs).sum := add_le_add ea eb
      _ ≤ errB (Chip.nz a + Chip.nz b) ((a.map abs).sum + (b.map abs).sum) := errB_add _ _ A B
  | @radd a b x y z _ _ x0 y0 hz iha ihb =>
    intro hb hs hn
    simp only [List.map_append, List.sum_append, Chip.nz_split] at hs hn ⊢
    have A := Chip.sizes_nonneg a
    have B := Chip.sizes_nonneg b
    have ea := iha (fun t ht => hb t (List.mem_append_left b ht)) (by linarith) (by omega)
    have eb := ihb (fun t ht => hb t (List.mem_append_right a ht)) (by linarith) (by omega)
    have na := nz_pos_of ea x0
    have nb := nz_pos_of eb y0
    obtain ⟨n, hn_def⟩ : ∃ n, n = Chip.nz a + Chip.nz b := ⟨_, rfl⟩
    rw [← hn_def]
    rw [← hn_def] at hn
    obtain ⟨P, hP⟩ : ∃ P : ℚ, P = (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 2) := ⟨_, rfl⟩
    have gP : (1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz a - 1) ≤ P := by rw [hP]; exact G_mono (by omega)
    have gQ : (1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz b - 1) ≤ P := by rw [hP]; exact G_mono (by omega)
    have P1 : 1 ≤ P := by rw [hP]; exact one_le_G _
    have Ptop : P ≤ 16 / 9 := by rw [hP]; exact Chip.pow_top (by omega)
    obtain ⟨SA, hSA⟩ : ∃ S, S = (a.map abs).sum := ⟨_, rfl⟩
    obtain ⟨SB, hSB⟩ : ∃ S, S = (b.map abs).sum := ⟨_, rfl⟩
    rw [← hSA] at ea A
    rw [← hSB] at eb B
    rw [← hSA, ← hSB] at hs
    rw [← hSA, ← hSB]
    have ca : ((2 * Chip.nz a - 1 : ℕ) : ℚ) + ((2 * Chip.nz b - 1 : ℕ) : ℚ) = ((2 * n - 2 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 * Chip.nz a - 1 + (2 * Chip.nz b - 1) = 2 * n - 2 by omega)
    have c0 : (0 : ℚ) ≤ ((2 * n - 2 : ℕ) : ℚ) := by positivity
    -- the two errors, within one power P
    have eab : |x - a.sum| + |y - b.sum| ≤ (P - 1) * (SA + SB) + ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P := by
      unfold errB at ea eb
      have e1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz a - 1) - 1) * SA ≤ (P - 1) * SA :=
        mul_le_mul_of_nonneg_right (by linarith) A
      have e2 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz b - 1) - 1) * SB ≤ (P - 1) * SB :=
        mul_le_mul_of_nonneg_right (by linarith) B
      have e3 : ((2 * Chip.nz a - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz a - 1) ≤
          ((2 * Chip.nz a - 1 : ℕ) : ℚ) / 2 ^ 125 * P := mul_le_mul_of_nonneg_left gP (by positivity)
      have e4 : ((2 * Chip.nz b - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (Chip.nz b - 1) ≤
          ((2 * Chip.nz b - 1 : ℕ) : ℚ) / 2 ^ 125 * P := mul_le_mul_of_nonneg_left gQ (by positivity)
      have e5 : ((2 * Chip.nz a - 1 : ℕ) : ℚ) / 2 ^ 125 * P + ((2 * Chip.nz b - 1 : ℕ) : ℚ) / 2 ^ 125 * P =
          ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P := by rw [← ca]; ring
      linarith
    -- the true sum and the partial sums
    have hsum : |a.sum + b.sum| ≤ SA + SB := by
      rw [hSA, hSB]
      exact (abs_add_le _ _).trans (add_le_add (Chip.abs_sum_le a) (Chip.abs_sum_le b))
    have hxy_le : |x + y| ≤ (SA + SB) + (|x - a.sum| + |y - b.sum|) := by
      have h1 := abs_add_le (a.sum + b.sum) ((x - a.sum) + (y - b.sum))
      rw [show a.sum + b.sum + ((x - a.sum) + (y - b.sum)) = x + y by ring] at h1
      have h3 := abs_add_le (x - a.sum) (y - b.sum)
      linarith
    have small : |x + y| ≤ 2 ^ 127 := by
      have h1 : (P - 1) * (SA + SB) ≤ 7 / 9 * 2 ^ 120 :=
        mul_le_mul (by linarith) hs (by linarith) (by norm_num)
      have h2 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P ≤ 2 ^ 24 / 2 ^ 125 * (16 / 9) := by
        have : ((2 * n - 2 : ℕ) : ℚ) ≤ 2 ^ 24 := by exact_mod_cast (show 2 * n - 2 ≤ 2 ^ 24 by omega)
        exact mul_le_mul (div_le_div_of_nonneg_right this (by norm_num)) Ptop (by linarith) (by positivity)
      have h3 : (2:ℚ) ^ 120 + 7 / 9 * 2 ^ 120 + 2 ^ 24 / 2 ^ 125 * (16 / 9) ≤ 2 ^ 127 := by norm_num
      linarith
    have hG : (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) = (1 + 1 / 2 ^ 23) * P := by
      rw [hP, ← pow_succ']; congr 1; omega
    have hcomb : ((2 * n - 2 : ℕ) : ℚ) + 1 ≤ ((2 * n - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 2 * n - 2 + 1 ≤ 2 * n - 1 by omega)
    have hcP : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) ≤
        ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcomb (by norm_num)) (by positivity)
    have hPP : P ≤ (1 + 1 / 2 ^ 23) * P := by linarith
    unfold errB
    rw [hG]
    have hj := join_err x y z a.sum b.sum
    by_cases hlo : 1 / 2 ^ 126 ≤ |x + y|
    · -- in the range: one rounding of at most one part in 2^23
      have hin : Chip.InRange (x + y) := Or.inr ⟨hlo, small⟩
      have hzc := (hz.inside hin).close
      have h4 : |x + y| / 2 ^ 23 ≤ ((SA + SB) + (|x - a.sum| + |y - b.sum|)) / 2 ^ 23 :=
        div_le_div_of_nonneg_right hxy_le (by norm_num)
      have h5 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) ≤
          (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) (by positivity)
      have hE := mul_le_mul_of_nonneg_left eab (by norm_num : (0:ℚ) ≤ 1 + 1 / 2 ^ 23)
      linarith [hzc, h4, h5, hcP, hE, hj]
    · have hsm : |x + y| ≤ 1 / 2 ^ 126 := (not_le.mp hlo).le
      have hz2 := hz.below hsm
      have hzxy : |z - (x + y)| ≤ 1 / 2 ^ 125 := by
        calc |z - (x + y)| ≤ |z| + |x + y| := abs_sub _ _
          _ ≤ 1 / 2 ^ 126 + 1 / 2 ^ 126 := add_le_add hz2 hsm
          _ = 1 / 2 ^ 125 := by norm_num
      have h6 : (P - 1) * (SA + SB) ≤ ((1 + 1 / 2 ^ 23) * P - 1) * (SA + SB) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h7 : ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P + 1 / 2 ^ 125 ≤
          (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) := by
        have h8 : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * P ≤ (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * ((1 + 1 / 2 ^ 23) * P) :=
          mul_le_mul_of_nonneg_left hPP (by positivity)
        have h9 : (((2 * n - 2 : ℕ) : ℚ) + 1) / 2 ^ 125 * P = ((2 * n - 2 : ℕ) : ℚ) / 2 ^ 125 * P + P / 2 ^ 125 := by ring
        have h10 : 1 / 2 ^ 125 ≤ P / 2 ^ 125 := div_le_div_of_nonneg_right P1 (by norm_num)
        linarith
      linarith [hj, hzxy, eab, h6, h7, hcP]
  | @order a b x p _ ih =>
    intro hb hs hn
    rw [← Chip.nz_perm p, ← p.sum_eq, ← (p.map abs).sum_eq]
    exact ih (fun t ht => hb t (p.mem_iff.mp ht)) (by rw [(p.map abs).sum_eq]; exact hs) (by rw [Chip.nz_perm p]; exact hn)

/-! ## 3. Rows: the two sum clauses -/

/-- the products of a row w with a vector x, as rational numbers, in the order of `Finset.univ.toList` (a 32-bit sum takes them
in any order) -/
noncomputable def rowTerms {κ : Type} [Fintype κ] (w x : κ → B16) : List ℚ :=
  (Finset.univ : Finset κ).toList.map fun j => qv (w j) * qv (x j)

/-- **the library computes the matrix products**: every output of `K.lin` at a shape of `Ws`, for finite inputs, is a 32-bit sum
of the products, rounded to 16 bits (`Chip.LibRow`) -/
def LinLib (K : Kernel) (Ws : Finset (ℕ × ℕ)) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) → Chip.LibRow (rowTerms (w i) (x p)) (qv (K.lin w x p i))

theorem sum_toList_map {α β : Type} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

theorem nz_eq_sum (l : List ℚ) : Chip.nz l = (l.map fun t => if t ≠ 0 then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold Chip.nz at ih ⊢
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : t = 0
    · simp [h]
    · simp [h, Nat.add_comm]

theorem rowTerms_sum {κ : Type} [Fintype κ] (w x : κ → B16) :
    (((rowTerms w x).sum : ℚ) : ℝ) = ∑ j, (w j).val * (x j).val := by
  unfold rowTerms
  rw [sum_toList_map, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Rat.cast_mul, qv_val, qv_val]

theorem rowTerms_abs {κ : Type} [Fintype κ] (w x : κ → B16) :
    ((((rowTerms w x).map abs).sum : ℚ) : ℝ) = ∑ j, |(w j).val * (x j).val| := by
  unfold rowTerms
  rw [List.map_map, sum_toList_map, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [Function.comp_apply]; rw [Rat.cast_abs, Rat.cast_mul, qv_val, qv_val]

theorem rowTerms_bits {κ : Type} [Fintype κ] (w x : κ → B16) : ∀ t ∈ rowTerms w x, Chip.Bits24 t := by
  intro t ht
  unfold rowTerms at ht
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
  exact Chip.bits24_mul (qv_bits8 _) (qv_bits8 _)

theorem rowTerms_nz {κ : Type} [Fintype κ] (w x : κ → B16) :
    Chip.nz (rowTerms w x) = nnz (fun j => (w j).val * (x j).val) := by
  classical
  rw [nz_eq_sum]
  unfold rowTerms nnz
  rw [List.map_map, sum_toList_map, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((w j).val * (x j).val = 0) ↔ (qv (w j) * qv (x j) = 0) := by
    rw [← qv_val, ← qv_val, ← Rat.cast_mul, Rat.cast_eq_zero]
  by_cases h : qv (w j) * qv (x j) = 0
  · have h' : (w j).val * (x j).val = 0 := e.mpr h
    simp [Function.comp_apply, h, h']
  · have h' : ¬ (w j).val * (x j).val = 0 := fun hh => h (e.mp hh)
    simp [Function.comp_apply, h, h']

theorem multiple_sum {e : ℤ} : ∀ l : List ℚ, (∀ t ∈ l, Chip.Multiple e t) → Chip.Multiple e l.sum
  | [], _ => ⟨0, by simp⟩
  | t :: l, h => by
    obtain ⟨z, hz⟩ := h t (List.mem_cons_self ..)
    obtain ⟨z', hz'⟩ := multiple_sum l (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨z + z', by rw [List.sum_cons, hz, hz']; push_cast; ring⟩

/-- **lin_exact24 from the library** (Sum32.exactL and Round16) -/
theorem lin_exact24_of_lib {K : Kernel} {Ws : Finset (ℕ × ℕ)} (hL : LinLib K Ws) :
    ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) → ∀ e : ℤ, -126 ≤ e →
    (∀ j, (w i j).val * (x p j).val = 0 ∨ (Nrm (w i j) ∧ Nrm (x p j))) →
    (∀ j, ∃ z : ℤ, (w i j).val * (x p j).val = z * (2:ℝ) ^ e) → ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e →
    ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) → IsRound (∑ j, (w i j).val * (x p j).val) (K.lin w x p i) := by
  intro T ι κ _ _ w x p i hsh hw hx e he _ hz h24 h120
  obtain ⟨s, hs, hr⟩ := hL w x p i hsh hw hx
  have hmul : ∀ t ∈ rowTerms (w i) (x p), Chip.Multiple e t := by
    intro t ht
    unfold rowTerms at ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨z, hzj⟩ := hz j
    refine ⟨z, ?_⟩
    have : (((qv (w i j) * qv (x p j) : ℚ)) : ℝ) = (((z : ℚ) * (2:ℚ) ^ e : ℚ) : ℝ) := by
      rw [Rat.cast_mul, qv_val, qv_val, hzj, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow, Rat.cast_ofNat]
    exact_mod_cast this
  have hA := rowTerms_abs (w i) (x p)
  have hA24 : ((rowTerms (w i) (x p)).map abs).sum ≤ 2 ^ 24 * (2 : ℚ) ^ e := by
    have : ((((rowTerms (w i) (x p)).map abs).sum : ℚ) : ℝ) ≤ ((2 ^ 24 * (2 : ℚ) ^ e : ℚ) : ℝ) := by
      rw [hA, Rat.cast_mul, Rat.cast_pow, Rat.cast_zpow, Rat.cast_ofNat]
      calc ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := h24
        _ = (2:ℝ) ^ 24 * (2:ℝ) ^ e := by norm_num
    exact Rat.cast_le.mp this
  have hA120 : ((rowTerms (w i) (x p)).map abs).sum ≤ 2 ^ 120 := by
    have : ((((rowTerms (w i) (x p)).map abs).sum : ℚ) : ℝ) ≤ ((2 ^ 120 : ℚ) : ℝ) := by
      rw [hA, Rat.cast_pow, Rat.cast_ofNat]
      calc ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) := h120
        _ = (2:ℝ) ^ 120 := by norm_num
    exact Rat.cast_le.mp this
  have hex : Chip.Exact24 (rowTerms (w i) (x p)) := ⟨e, hmul, hA24, he, hA120.trans (by norm_num)⟩
  have hsum : s = (rowTerms (w i) (x p)).sum := Chip.Sum32.exactL Chip.op32_rounds hs hex
  have hle : |(rowTerms (w i) (x p)).sum| ≤ 2 ^ 127 :=
    (Chip.abs_sum_le _).trans (hA120.trans (by norm_num))
  have hin : Chip.InRange (rowTerms (w i) (x p)).sum := (multiple_sum _ hmul).inRange he hle
  have hout : qv (K.lin w x p i) = Chip.round8 (rowTerms (w i) (x p)).sum := by
    rw [hr.inside (hsum ▸ hin), hsum]
  have h := isRound_of_round8 _ _ hle hout
  rwa [rowTerms_sum] at h

/-- the bound of `sum32_err` for at most 4096 terms, in the simple form of lin_fp32 -/
theorem errB_le {n : ℕ} (hn : n ≤ 4096) {A : ℚ} (hA : 0 ≤ A) :
    errB n A ≤ n * A / 2 ^ 23 + ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 11) := by
  unfold errB
  have h1 := Chip.pow_old hn
  have hn' : (n : ℚ) / 2 ^ 23 ≤ 1 / 2 ^ 11 := by
    have : (n : ℚ) ≤ 4096 := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have h2 : (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) ≤ 1 + 1 / 2 ^ 11 := by linarith
  have t1 : ((1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) - 1) * A ≤ n / 2 ^ 23 * A := mul_le_mul_of_nonneg_right h1 hA
  have t2 : ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 23 : ℚ) ^ (n - 1) ≤
      ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 11) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : (n : ℚ) / 2 ^ 23 * A = n * A / 2 ^ 23 := by ring
  linarith

/-- **lin_fp32 from the library** (the sharper error of `sum32_err`, the rounding to 16 bits, and the floor of the range) -/
theorem lin_fp32_of_lib {K : Kernel} {Ws : Finset (ℕ × ℕ)} (hL : LinLib K Ws) :
    ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → Fintype.card κ ≤ 4096 → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) →
    ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) →
    ∃ t, |t - ∑ j, (w i j).val * (x p j).val| ≤ nnz (fun j => (w i j).val * (x p j).val) *
        ((2:ℝ) ^ (-23:ℤ) * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (-123:ℤ)) +
        (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) ∧
      IsRound t (K.lin w x p i) := by
  intro T ι κ _ _ w x p i hsh hcard hw hx h120
  obtain ⟨s, hs, hr⟩ := hL w x p i hsh hw hx
  obtain ⟨ts, hts⟩ : ∃ ts, ts = rowTerms (w i) (x p) := ⟨_, rfl⟩
  rw [← hts] at hs
  have hsumR : ((ts.sum : ℚ) : ℝ) = ∑ j, (w i j).val * (x p j).val := by rw [hts]; exact rowTerms_sum _ _
  have hAR : (((ts.map abs).sum : ℚ) : ℝ) = ∑ j, |(w i j).val * (x p j).val| := by rw [hts]; exact rowTerms_abs _ _
  have hnz : Chip.nz ts = nnz (fun j => (w i j).val * (x p j).val) := by rw [hts]; exact rowTerms_nz _ _
  have hA : (ts.map abs).sum ≤ 2 ^ 120 := by
    have : (((ts.map abs).sum : ℚ) : ℝ) ≤ ((2 ^ 120 : ℚ) : ℝ) := by
      rw [hAR, Rat.cast_pow, Rat.cast_ofNat]
      calc ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ) := h120
        _ = (2:ℝ) ^ 120 := by norm_num
    exact Rat.cast_le.mp this
  have hn4096 : Chip.nz ts ≤ 4096 := by
    rw [hnz]
    have h1 : nnz (fun j => (w i j).val * (x p j).val) ≤ Fintype.card κ := by
      classical
      unfold nnz
      exact Finset.card_le_univ _
    omega
  have hbits : ∀ t ∈ ts, Chip.Bits24 t := by rw [hts]; exact rowTerms_bits _ _
  have herr := sum32_err hs hbits hA (by omega)
  have A0 := Chip.sizes_nonneg ts
  have hE := errB_le hn4096 A0
  obtain ⟨n, hn⟩ : ∃ n, n = Chip.nz ts := ⟨_, rfl⟩
  rw [← hn] at herr hE hn4096 hnz
  obtain ⟨A, hAdef⟩ : ∃ A, A = (ts.map abs).sum := ⟨_, rfl⟩
  rw [← hAdef] at herr hE hA A0 hAR
  have hc : ((2 * n - 1 : ℕ) : ℚ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  -- the error of the 32-bit sum, in the form of lin_fp32
  have key : |s - ts.sum| + 1 / 2 ^ 125 * (if n = 0 then 0 else 1) ≤ n * (A / 2 ^ 23 + 1 / 2 ^ 123) := by
    by_cases h0 : n = 0
    · subst h0
      have h0' : errB 0 A = 0 := by unfold errB; norm_num
      rw [h0'] at herr
      have h00 : (1:ℚ) / 2 ^ 125 * (if (0:ℕ) = 0 then 0 else 1) = 0 := by simp
      rw [h00]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact herr
    · rw [if_neg h0, mul_one]
      have h1 : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have h2 : ((2 * n - 1 : ℕ) : ℚ) / 2 ^ 125 * (1 + 1 / 2 ^ 11) + 1 / 2 ^ 125 ≤ n / 2 ^ 123 := by
        linarith [hc, h1]
      have e : (n : ℚ) * (A / 2 ^ 23 + 1 / 2 ^ 123) = n * A / 2 ^ 23 + n / 2 ^ 123 := by ring
      linarith
  have hW : (0 : ℝ) ≤ (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  have e23 : (2:ℝ) ^ (-23:ℤ) = 1 / 2 ^ 23 := by norm_num
  have e123 : (2:ℝ) ^ (-123:ℤ) = 1 / 2 ^ 123 := by norm_num
  have hcast : (n : ℝ) * ((2:ℝ) ^ (-23:ℤ) * (A : ℝ) + (2:ℝ) ^ (-123:ℤ)) = ((n * (A / 2 ^ 23 + 1 / 2 ^ 123) : ℚ) : ℝ) := by
    rw [e23, e123]; push_cast; ring
  rw [← hnz, ← hAR, ← hsumR, hcast]
  by_cases hin : Chip.InRange s
  · -- in the range: the nearest bf16 number to s
    have hs127 : |s| ≤ 2 ^ 127 := by
      rcases hin with h | h
      · rw [h, abs_zero]; norm_num
      · exact h.2
    refine ⟨(s : ℝ), ?_, isRound_of_round8 _ s hs127 (hr.inside hin)⟩
    have h1 : |s - ts.sum| ≤ n * (A / 2 ^ 23 + 1 / 2 ^ 123) := by
      have : (0 : ℚ) ≤ 1 / 2 ^ 125 * (if n = 0 then 0 else 1) := by split_ifs <;> norm_num
      linarith
    have h2 : |(s : ℝ) - (ts.sum : ℝ)| ≤ ((n * (A / 2 ^ 23 + 1 / 2 ^ 123) : ℚ) : ℝ) := by exact_mod_cast h1
    exact le_add_of_le_of_nonneg h2 hW
  · -- below the range: the bf16 result itself, at most 2^-126 from s
    have hsne : s ≠ 0 := fun h => hin (Or.inl h)
    have hn1 : n ≠ 0 := by
      intro h0
      subst h0
      have : errB 0 A = 0 := by unfold errB; norm_num
      rw [this] at herr
      have hz : ∀ t ∈ ts, t = 0 := Chip.nz_zero hn.symm
      rw [(Chip.sizes_zero hz).1, sub_zero] at herr
      exact hsne (abs_nonpos_iff.mp herr)
    have hsmall : |s| ≤ 1 / 2 ^ 126 := by
      by_contra hbig
      have hb : 1 / 2 ^ 126 ≤ |s| := (not_le.mp hbig).le
      have hs_le : |s| ≤ 2 ^ 127 := by
        have h1 := abs_sub_abs_le_abs_sub s ts.sum
        have h2 : |ts.sum| ≤ A := by rw [hAdef]; exact Chip.abs_sum_le ts
        have h3 : (n : ℚ) * (A / 2 ^ 23 + 1 / 2 ^ 123) ≤ 4096 * (2 ^ 120 / 2 ^ 23 + 1 / 2 ^ 123) := by
          have : (n : ℚ) ≤ 4096 := by exact_mod_cast hn4096
          exact mul_le_mul this (by linarith) (by linarith [A0]) (by norm_num)
        have h4 : (0 : ℚ) ≤ 1 / 2 ^ 125 * (if n = 0 then 0 else 1) := by split_ifs <;> norm_num
        have h5 : (2:ℚ) ^ 120 + 4096 * (2 ^ 120 / 2 ^ 23 + 1 / 2 ^ 123) ≤ 2 ^ 127 := by norm_num
        linarith
      exact hin (Or.inr ⟨hb, hs_le⟩)
    obtain ⟨hout, -⟩ := hr.below hsmall
    refine ⟨(K.lin w x p i).val, ?_, ?_⟩
    · have h1 : |qv (K.lin w x p i) - ts.sum| ≤ n * (A / 2 ^ 23 + 1 / 2 ^ 123) := by
        have h2 : |qv (K.lin w x p i) - ts.sum| ≤ |qv (K.lin w x p i)| + |s| + |s - ts.sum| := by
          have := abs_sub_le (qv (K.lin w x p i)) s ts.sum
          have h3 : |qv (K.lin w x p i) - s| ≤ |qv (K.lin w x p i)| + |s| := abs_sub _ _
          linarith
        rw [if_neg hn1] at key
        have h4 : (1:ℚ) / 2 ^ 126 + 1 / 2 ^ 126 = 1 / 2 ^ 125 * 1 := by norm_num
        linarith
      have h2 : |((qv (K.lin w x p i) : ℚ) : ℝ) - (ts.sum : ℝ)| ≤ ((n * (A / 2 ^ 23 + 1 / 2 ^ 123) : ℚ) : ℝ) := by
        exact_mod_cast h1
      rw [qv_val] at h2
      exact le_add_of_le_of_nonneg h2 hW
    · refine ⟨fin_of_small _ ?_, fun b _ => by rw [sub_self, abs_zero]; exact abs_nonneg _⟩
      rw [← qv_val]
      have : |qv (K.lin w x p i)| < 2 ^ 128 := lt_of_le_of_lt hout (by norm_num)
      rw [show (2:ℝ) ^ (128:ℤ) = (((2:ℚ) ^ 128 : ℚ) : ℝ) by norm_num]
      exact_mod_cast this

end TM.Lib32
