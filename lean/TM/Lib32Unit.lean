/-
TM.Lib32Unit: the two sum clauses for NVIDIA's matrix unit, after the bit-exact model of Khattak and Mikaitis (Chip.LibUnit16,
copied unchanged with Chip.LibBlock and Chip.LibBlockRange).  The unit adds a row block after block (at most 16 pairs of 16-bit
numbers each) and cuts everything off 23 + extra places behind the largest exponent of the block (extra = 1: A100 and Ada; 2:
H100 and B200).  Chip.unitRow_row says that such a row is a 32-bit sum as `Chip.LibRow` assumes it, for rows whose products are 0
or at least 2^-100 in size; with the per-row forms of TM.Lib32Bridge's proofs this gives lin_exact24 and lin_fp32 for the unit
on those rows.
-/
import TM.Lib32Bridge
import Chip.LibUnit16

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Lib32

open Chip

/-- the pairs of a row w with a vector x, as rational numbers, in the order of `Finset.univ.toList` -/
noncomputable def rowPairs {κ : Type} [Fintype κ] (w x : κ → B16) : List (ℚ × ℚ) :=
  (Finset.univ : Finset κ).toList.map fun j => (qv (w j), qv (x j))

/-- **the matrix unit computes the matrix products**: every output of `K.lin` at a shape of `Ws`, for finite inputs, is the
unit's sum of the row's pairs, taken in blocks of at most 16 in some order, rounded to 16 bits -/
def UnitLin (K : Kernel) (Ws : Finset (ℕ × ℕ)) (extra : ℕ) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι),
    Sh2 Ws ι κ → (∀ j, (w i j).fin) → (∀ j, (x p j).fin) →
    ∃ blocks : List (List (ℚ × ℚ)), (∀ ps ∈ blocks, ps.length ≤ 16) ∧ blocks.flatten.Perm (rowPairs (w i) (x p)) ∧
      Round16 (unitRow extra blocks) (qv (K.lin w x p i))

/-- **the unit's rows are library rows** (Chip.unitRow_row), for rows whose products are 0 or at least 2^-100 in size -/
theorem libRow_of_unit {K : Kernel} {Ws : Finset (ℕ × ℕ)} {extra : ℕ} (hx1 : 1 ≤ extra) (hx2 : extra ≤ 2)
    (hU : UnitLin K Ws extra) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hxf : ∀ j, (x p j).fin)
    (hlow : ∀ j, (w i j).val * (x p j).val = 0 ∨ (2:ℝ) ^ (-100:ℤ) ≤ |(w i j).val * (x p j).val|) :
    LibRow (rowTerms (w i) (x p)) (qv (K.lin w x p i)) := by
  obtain ⟨blocks, hn, hperm, ho⟩ := hU w x p i hsh hw hxf
  have hmem : ∀ ps ∈ blocks, ∀ q ∈ ps, ∃ j, q = (qv (w i j), qv (x p j)) := by
    intro ps hps q hq
    have h1 : q ∈ blocks.flatten := List.mem_flatten.mpr ⟨ps, hps, hq⟩
    have h2 := hperm.subset h1
    unfold rowPairs at h2
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp h2
    exact ⟨j, rfl⟩
  have hb : ∀ ps ∈ blocks, ∀ q ∈ ps, BitsP 8 q.1 ∧ BitsP 8 q.2 := by
    intro ps hps q hq
    obtain ⟨j, rfl⟩ := hmem ps hps q hq
    exact ⟨qv_bits8 _, qv_bits8 _⟩
  have hl : ∀ ps ∈ blocks, ∀ q ∈ ps, q.1 * q.2 = 0 ∨ 1 / 2 ^ 100 ≤ |q.1 * q.2| := by
    intro ps hps q hq
    obtain ⟨j, rfl⟩ := hmem ps hps q hq
    rcases hlow j with h | h
    · left
      have : ((qv (w i j) * qv (x p j) : ℚ) : ℝ) = 0 := by rw [Rat.cast_mul, qv_val, qv_val]; exact h
      exact_mod_cast this
    · right
      have : ((1 / 2 ^ 100 : ℚ) : ℝ) ≤ ((|qv (w i j) * qv (x p j)| : ℚ) : ℝ) := by
        rw [Rat.cast_abs, Rat.cast_mul, qv_val, qv_val]
        calc ((1 / 2 ^ 100 : ℚ) : ℝ) = (2:ℝ) ^ (-100:ℤ) := by norm_num
          _ ≤ _ := h
      exact Rat.cast_le.mp this
  obtain ⟨s, hs, hr⟩ := unitRow_row hx1 hx2 hn hb hl ho
  refine ⟨s, Sum32.order ?_ hs, hr⟩
  have e1 : rowProducts blocks = blocks.flatten.map (fun q : ℚ × ℚ => q.1 * q.2) := by
    unfold rowProducts; rw [List.map_flatten]
  have e2 : rowTerms (w i) (x p) = (rowPairs (w i) (x p)).map (fun q : ℚ × ℚ => q.1 * q.2) := by
    unfold rowTerms rowPairs; rw [List.map_map]; rfl
  rw [e1, e2]
  exact hperm.map _

/-- lin_exact24 for one row that is a library row (the proof of `lin_exact24_of_lib`) -/
theorem lin_exact24_of_row {K : Kernel} {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hrow : LibRow (rowTerms (w i) (x p)) (qv (K.lin w x p i))) (e : ℤ)
    (he : -126 ≤ e) (hz : ∀ j, ∃ z : ℤ, (w i j).val * (x p j).val = z * (2:ℝ) ^ e)
    (h24 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e)
    (h120 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ)) :
    IsRound (∑ j, (w i j).val * (x p j).val) (K.lin w x p i) := by
  obtain ⟨s, hs, hr⟩ := hrow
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


/-- lin_fp32 for one row that is a library row (the proof of `lin_fp32_of_lib`) -/
theorem lin_fp32_of_row {K : Kernel} {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16)
    (x : Fin T → κ → B16) (p : Fin T) (i : ι) (hrow : LibRow (rowTerms (w i) (x p)) (qv (K.lin w x p i)))
    (hcard : Fintype.card κ ≤ 4096) (h120 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ)) :
    ∃ t, |t - ∑ j, (w i j).val * (x p j).val| ≤ nnz (fun j => (w i j).val * (x p j).val) *
        ((2:ℝ) ^ (-23:ℤ) * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (-123:ℤ)) +
        (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) ∧
      IsRound t (K.lin w x p i) := by
  obtain ⟨s, hs, hr⟩ := hrow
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


/-- **lin_exact24 for the matrix unit**, on rows whose products are 0 or at least 2^-100 in size -/
theorem lin_exact24_of_unit {K : Kernel} {Ws : Finset (ℕ × ℕ)} {extra : ℕ} (hx1 : 1 ≤ extra) (hx2 : extra ≤ 2)
    (hU : UnitLin K Ws extra) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hxf : ∀ j, (x p j).fin)
    (hlow : ∀ j, (w i j).val * (x p j).val = 0 ∨ (2:ℝ) ^ (-100:ℤ) ≤ |(w i j).val * (x p j).val|) (e : ℤ) (he : -126 ≤ e)
    (hz : ∀ j, ∃ z : ℤ, (w i j).val * (x p j).val = z * (2:ℝ) ^ e)
    (h24 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e)
    (h120 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ)) :
    IsRound (∑ j, (w i j).val * (x p j).val) (K.lin w x p i) :=
  lin_exact24_of_row w x p i (libRow_of_unit hx1 hx2 hU w x p i hsh hw hxf hlow) e he hz h24 h120

/-- **lin_fp32 for the matrix unit**, on rows whose products are 0 or at least 2^-100 in size -/
theorem lin_fp32_of_unit {K : Kernel} {Ws : Finset (ℕ × ℕ)} {extra : ℕ} (hx1 : 1 ≤ extra) (hx2 : extra ≤ 2)
    (hU : UnitLin K Ws extra) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hsh : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hxf : ∀ j, (x p j).fin)
    (hlow : ∀ j, (w i j).val * (x p j).val = 0 ∨ (2:ℝ) ^ (-100:ℤ) ≤ |(w i j).val * (x p j).val|)
    (hcard : Fintype.card κ ≤ 4096) (h120 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (120:ℤ)) :
    ∃ t, |t - ∑ j, (w i j).val * (x p j).val| ≤ nnz (fun j => (w i j).val * (x p j).val) *
        ((2:ℝ) ^ (-23:ℤ) * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (-123:ℤ)) +
        (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) ∧
      IsRound t (K.lin w x p i) :=
  lin_fp32_of_row w x p i (libRow_of_unit hx1 hx2 hU w x p i hsh hw hxf hlow) hcard h120

end TM.Lib32
