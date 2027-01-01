/-
Cert.Sound: if `rowChk` says yes for a stored row, the row meets the table conditions of `NetSem2.Quiet2` / `NetSem2.VetoOK`:
every entry finite, nonzero, below 2^20 in size and at least its column's threshold, and
sum v_c E_c + (sum |v_c E_c|)/100 <= -(Kn / 2^Ks) * rho(E)  with eps = enum / eden.
-/
import Cert.Check
import NetSem2.Veto

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

/-! ### fields of packed numbers -/

theorem fld_lt (P c : Nat) : fld P c < 65536 := Nat.mod_lt _ (by norm_num)

theorem fld_mod {P c k : Nat} (h : c < k) : fld (P % 2 ^ (16 * k)) c = fld P c := by
  unfold fld
  have e : 2 ^ (16 * k) = 2 ^ (16 * c) * 2 ^ (16 * (k - c)) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  rw [show (65536 : ℕ) = 2 ^ 16 by norm_num]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem fld_div {P c k : Nat} : fld (P / 2 ^ (16 * k)) c = fld P (c + k) := by
  unfold fld
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

theorem go_eq (k : Nat) : ∀ P Q R, go k P Q R = ∑ c ∈ Finset.range (2 ^ k), leaf (fld P c) (fld Q c) (fld R c) := by
  induction k with
  | zero => intro P Q R; rw [go, pow_zero, Finset.sum_range_one]; simp only [fld, mul_zero, pow_zero, Nat.div_one]
  | succ k ih =>
    intro P Q R
    rw [go, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ c ∈ Finset.range (2 ^ k), leaf (fld (P % 2 ^ (16 * 2 ^ k)) c) (fld (Q % 2 ^ (16 * 2 ^ k)) c)
          (fld (R % 2 ^ (16 * 2 ^ k)) c) = ∑ c ∈ Finset.range (2 ^ k), leaf (fld P c) (fld Q c) (fld R c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [fld_mod hc, fld_mod hc, fld_mod hc]
    have h2 : ∑ c ∈ Finset.range (2 ^ k), leaf (fld (P / 2 ^ (16 * 2 ^ k)) c) (fld (Q / 2 ^ (16 * 2 ^ k)) c)
          (fld (R / 2 ^ (16 * 2 ^ k)) c) =
        ∑ c ∈ Finset.range (2 ^ k), leaf (fld P (2 ^ k + c)) (fld Q (2 ^ k + c)) (fld R (2 ^ k + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [fld_div, fld_div, fld_div, add_comm c]
    rw [h1, h2]

theorem rowGo_eq (n : Nat) : ∀ P Q R, rowGo n P Q R = ∑ c ∈ Finset.range (256 * n), leaf (fld P c) (fld Q c) (fld R c) := by
  induction n with
  | zero => intro P Q R; rw [rowGo, mul_zero, Finset.sum_range_zero]
  | succ n ih =>
    intro P Q R
    have e4096 : (2:ℕ) ^ 4096 = 2 ^ (16 * 256) := rfl
    rw [rowGo, go_eq, ih, show 256 * (n + 1) = 256 + 256 * n by ring, Finset.sum_range_add,
      show (2:ℕ) ^ 8 = 256 from rfl, e4096]
    have h1 : ∑ c ∈ Finset.range 256, leaf (fld (P % 2 ^ (16 * 256)) c) (fld (Q % 2 ^ (16 * 256)) c) (fld (R % 2 ^ (16 * 256)) c) =
        ∑ c ∈ Finset.range 256, leaf (fld P c) (fld Q c) (fld R c) :=
      Finset.sum_congr rfl fun c hc => by rw [Finset.mem_range] at hc; rw [fld_mod hc, fld_mod hc, fld_mod hc]
    have h2 : ∑ c ∈ Finset.range (256 * n), leaf (fld (P / 2 ^ (16 * 256)) c) (fld (Q / 2 ^ (16 * 256)) c) (fld (R / 2 ^ (16 * 256)) c) =
        ∑ c ∈ Finset.range (256 * n), leaf (fld P (256 + c)) (fld Q (256 + c)) (fld R (256 + c)) :=
      Finset.sum_congr rfl fun c _ => by rw [fld_div, fld_div, fld_div, add_comm c]
    rw [h1, h2]

/-! ### one entry -/

/-- same-sign product -/
def pp (b vb : Nat) : Nat := if b / 32768 = vb / 32768 then vb % 32768 * magOf b else 0
/-- opposite-sign product -/
def pn (b vb : Nat) : Nat := if b / 32768 = vb / 32768 then 0 else vb % 32768 * magOf b

theorem leaf_split (b vb tb : Nat) :
    leaf b vb tb = bad b tb + 2 ^ 512 * (pp b vb + 2 ^ 512 * (pn b vb + 2 ^ 512 * (magOf b * magOf b))) := by
  unfold leaf pp pn
  split_ifs <;> ring

/-- a sum of natural numbers whose value is below 2^512 in the lowest part can be read off part by part -/
theorem parts {B X Y Z : Nat} (hB : B < 2 ^ 512) :
    (B + 2 ^ 512 * (X + 2 ^ 512 * (Y + 2 ^ 512 * Z))) % 2 ^ 512 = B ∧
    (B + 2 ^ 512 * (X + 2 ^ 512 * (Y + 2 ^ 512 * Z))) / 2 ^ 512 = X + 2 ^ 512 * (Y + 2 ^ 512 * Z) := by
  have hp : 0 < 2 ^ 512 := by positivity
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hB, zero_add]

theorem bad_zero {b tb : Nat} (h : bad b tb = 0) : b / 128 % 256 ≤ 146 ∧ (b % 32768 ≠ 0 ∨ b = 0) ∧ magOf tb ≤ magOf b := by
  unfold bad at h
  split_ifs at h with h1
  · exact h1

theorem magOf_le {b : Nat} (h : b / 128 % 256 ≤ 146) : magOf b ≤ 255 * 2 ^ 145 := by
  unfold magOf
  have hf : b % 128 < 128 := Nat.mod_lt _ (by norm_num)
  split_ifs with h0
  · have : (1:ℕ) ≤ 2 ^ 145 := Nat.one_le_two_pow
    omega
  · have h2 : 2 ^ (b / 128 % 256 - 1) ≤ 2 ^ 145 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (128 + b % 128) * 2 ^ (b / 128 % 256 - 1) ≤ 255 * 2 ^ 145 := Nat.mul_le_mul (by omega) h2

/-! ### the stored row as bfloat16 numbers, the veto as real numbers -/

/-- entry `c` of the stored row `P` -/
def rowE (P : Nat) (d : Nat) : Fin d → B16 := fun c => BitVec.ofNat 16 (fld P c)

/-- the veto entry encoded in the field `vb` -/
noncomputable def vdec (vb : Nat) : ℝ := if vb / 32768 = 0 then ((vb % 32768 : ℕ) : ℝ) else -((vb % 32768 : ℕ) : ℝ)

/-- the stored veto `Q` as real numbers -/
noncomputable def vecV (Q : Nat) (d : Nat) : Fin d → ℝ := fun c => vdec (fld Q c)

theorem toNat_rowE (P d : Nat) (c : Fin d) : (rowE P d c).toNat = fld P c := by
  unfold rowE
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fld_lt P c; omega)]

theorem mag_rowE (P d : Nat) (c : Fin d) : (rowE P d c).mag = magOf (fld P c) := by
  unfold B16.mag B16.ex B16.fr magOf
  rw [toNat_rowE]
  split_ifs <;> simp_all

theorem neg_rowE (P d : Nat) (c : Fin d) : (rowE P d c).neg = decide (fld P c / 32768 = 1) := by
  unfold B16.neg
  rw [toNat_rowE]
  have := fld_lt P c
  by_cases h : 32768 ≤ fld P c
  · have h1 : fld P c / 32768 = 1 := by omega
    simp [h, h1]
  · have h1 : fld P c / 32768 = 0 := by omega
    simp [h, h1]

/-- one entry: the product with the veto, its size, and the conditions of a good entry -/
theorem entry (P Q d : Nat) (c : Fin d) :
    vecV Q d c * (rowE P d c).val = ((pp (fld P c) (fld Q c) : ℝ) - (pn (fld P c) (fld Q c) : ℝ)) * (2:ℝ) ^ (-133:ℤ) ∧
    |vecV Q d c * (rowE P d c).val| = ((pp (fld P c) (fld Q c) : ℝ) + (pn (fld P c) (fld Q c) : ℝ)) * (2:ℝ) ^ (-133:ℤ) := by
  have hb := fld_lt P c
  have hq := fld_lt Q c
  have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  have hval : (rowE P d c).val = (if fld P c / 32768 = 1 then -(magOf (fld P c) : ℝ) else (magOf (fld P c) : ℝ)) * (2:ℝ) ^ (-133:ℤ) := by
    unfold B16.val B16.ival
    rw [neg_rowE, mag_rowE]
    by_cases h : fld P c / 32768 = 1 <;> simp [h]
  unfold vecV vdec pp pn
  rw [hval]
  set m := (magOf (fld P c) : ℝ) with hm
  set w := ((fld Q c % 32768 : ℕ) : ℝ) with hw
  have hm0 : 0 ≤ m := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hb2 : fld P c / 32768 = 0 ∨ fld P c / 32768 = 1 := by omega
  have hq2 : fld Q c / 32768 = 0 ∨ fld Q c / 32768 = 1 := by omega
  rcases hb2 with hb2 | hb2 <;> rcases hq2 with hq2 | hq2 <;> simp [hb2, hq2, abs_mul, abs_of_nonneg hm0, abs_of_nonneg hw0, abs_of_pos hu] <;> ring

theorem abs_val_rowE (P d : Nat) (c : Fin d) : |(rowE P d c).val| = (magOf (fld P c) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
  have := B16.abs_ival (rowE P d c)
  rw [show |((rowE P d c).ival : ℝ)| = (((rowE P d c).mag : ℤ) : ℝ) by rw [← this]; push_cast; rfl, mag_rowE]
  push_cast; ring

/-! ### the row -/

/-- the row as a sum of parts -/
theorem rowGo_parts (P Q R n : Nat) :
    rowGo n P Q R = (∑ c ∈ Finset.range (256 * n), bad (fld P c) (fld R c)) + 2 ^ 512 * ((∑ c ∈ Finset.range (256 * n), pp (fld P c) (fld Q c)) +
      2 ^ 512 * ((∑ c ∈ Finset.range (256 * n), pn (fld P c) (fld Q c)) +
      2 ^ 512 * (∑ c ∈ Finset.range (256 * n), magOf (fld P c) * magOf (fld P c)))) := by
  rw [rowGo_eq]
  simp only [leaf_split]
  generalize (2:ℕ) ^ 512 = K
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem rowChk_sound {P Q R d Kn Ks enum eden : Nat} (hd : 0 < d) (hd256 : 256 ∣ d) (hd16 : d ≤ 65536) (hen : 0 < enum) (he : 0 < eden)
    (h : rowChk P Q R d Kn Ks enum eden = true) :
    (∀ c, (rowE P d c).fin ∧ ((rowE P d c).val ≠ 0 ∨ rowE P d c = 0#16) ∧ |(rowE P d c).val| ≤ 2 ^ 20 ∧
      |(rowE R d c).val| ≤ |(rowE P d c).val|) ∧
    ∑ c, vecV Q d c * (rowE P d c).val + (∑ c, |vecV Q d c * (rowE P d c).val|) / 100 ≤
      -((Kn:ℝ) / 2 ^ Ks) * rho ((enum:ℝ) / eden) (rowE P d) := by
  have hn : 256 * (d / 256) = d := Nat.mul_div_cancel' hd256
  unfold rowChk verdict at h
  rw [rowGo_parts, hn] at h
  set B := ∑ c ∈ Finset.range d, bad (fld P c) (fld R c) with hB
  set X := ∑ c ∈ Finset.range d, pp (fld P c) (fld Q c) with hX
  set Y := ∑ c ∈ Finset.range d, pn (fld P c) (fld Q c) with hY
  set Z := ∑ c ∈ Finset.range d, magOf (fld P c) * magOf (fld P c) with hZ
  -- the count of bad entries
  have hB1 : B ≤ d := by
    calc B ≤ ∑ _c ∈ Finset.range d, 1 := Finset.sum_le_sum fun c _ => by unfold bad; split_ifs <;> omega
      _ = d := by simp
  have big : 65536 * (32768 * (255 * 2 ^ 145)) < 2 ^ 512 := by
    calc 65536 * (32768 * (255 * 2 ^ 145)) ≤ 2 ^ 16 * (2 ^ 15 * (2 ^ 8 * 2 ^ 145)) :=
          Nat.mul_le_mul (le_of_eq rfl) (Nat.mul_le_mul (le_of_eq rfl) (Nat.mul_le_mul (by norm_num) le_rfl))
      _ = 2 ^ 184 := by rw [← pow_add, ← pow_add, ← pow_add]
      _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hB2 : B < 2 ^ 512 := lt_of_le_of_lt hB1 (lt_of_le_of_lt hd16 (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) big))
  obtain ⟨p1, p2⟩ := parts (X := X) (Y := Y) (Z := Z) hB2
  rw [p1, p2] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨h0, hlt⟩, hle⟩ := h
  -- every entry is good
  have hgood : ∀ c < d, bad (fld P c) (fld R c) = 0 := by
    intro c hc
    have := Finset.sum_eq_zero_iff.mp h0 c (Finset.mem_range.mpr hc)
    exact this
  -- sizes of the parts
  have hppl : ∀ c < d, pp (fld P c) (fld Q c) ≤ 32768 * (255 * 2 ^ 145) := by
    intro c hc
    have h1 := magOf_le (bad_zero (hgood c hc)).1
    unfold pp; split_ifs
    · exact Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by norm_num))) h1
    · exact Nat.zero_le _
  have hpnl : ∀ c < d, pn (fld P c) (fld Q c) ≤ 32768 * (255 * 2 ^ 145) := by
    intro c hc
    have h1 := magOf_le (bad_zero (hgood c hc)).1
    unfold pn; split_ifs
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ (by norm_num))) h1
  have hXl : X < 2 ^ 512 := by
    have : X ≤ d * (32768 * (255 * 2 ^ 145)) := by
      calc X ≤ ∑ _c ∈ Finset.range d, 32768 * (255 * 2 ^ 145) :=
            Finset.sum_le_sum fun c hc => hppl c (Finset.mem_range.mp hc)
        _ = d * (32768 * (255 * 2 ^ 145)) := by simp
    calc X ≤ d * (32768 * (255 * 2 ^ 145)) := this
      _ ≤ 65536 * (32768 * (255 * 2 ^ 145)) := Nat.mul_le_mul_right _ hd16
      _ < 2 ^ 512 := big
  have hYl : Y < 2 ^ 512 := by
    have : Y ≤ d * (32768 * (255 * 2 ^ 145)) := by
      calc Y ≤ ∑ _c ∈ Finset.range d, 32768 * (255 * 2 ^ 145) :=
            Finset.sum_le_sum fun c hc => hpnl c (Finset.mem_range.mp hc)
        _ = d * (32768 * (255 * 2 ^ 145)) := by simp
    calc Y ≤ d * (32768 * (255 * 2 ^ 145)) := this
      _ ≤ 65536 * (32768 * (255 * 2 ^ 145)) := Nat.mul_le_mul_right _ hd16
      _ < 2 ^ 512 := big
  have q1 : (X + 2 ^ 512 * (Y + 2 ^ 512 * Z)) % 2 ^ 512 = X := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hXl]
  have q2 : (B + 2 ^ 512 * (X + 2 ^ 512 * (Y + 2 ^ 512 * Z))) / 2 ^ 1024 % 2 ^ 512 = Y := by
    rw [show (2:ℕ) ^ 1024 = 2 ^ 512 * 2 ^ 512 by rw [← pow_add], ← Nat.div_div_eq_div_mul, p2,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hXl, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hYl]
  have q3 : (B + 2 ^ 512 * (X + 2 ^ 512 * (Y + 2 ^ 512 * Z))) / 2 ^ 1536 = Z := by
    rw [show (2:ℕ) ^ 1536 = 2 ^ 512 * 2 ^ 512 * 2 ^ 512 by rw [← pow_add, ← pow_add], ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, p2,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hXl, zero_add,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hYl, zero_add]
  rw [q1] at hlt hle
  rw [q2] at hlt hle
  rw [q3] at hle
  refine ⟨?_, ?_⟩
  · -- every entry is finite, nonzero and below 2^20
    intro c
    obtain ⟨h1, h2, hthr⟩ := bad_zero (hgood c c.isLt)
    have hm := magOf_le h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (rowE P d c).ex ≠ 255
      unfold B16.ex; rw [toNat_rowE]; omega
    · rcases h2 with h2 | h2
      swap
      · right; unfold rowE; rw [h2]
      left
      intro hz
      have h3 := B16.val_eq_zero.mp hz
      have h4 : (rowE P d c).mag = 0 := by
        have := B16.abs_ival (rowE P d c); rw [h3, abs_zero] at this; exact_mod_cast this.symm
      rw [mag_rowE] at h4
      unfold magOf at h4
      have hf : fld P c % 32768 = fld P c / 128 % 256 * 128 + fld P c % 128 := by omega
      split_ifs at h4 with h5
      · omega
      · have : 0 < 2 ^ (fld P c / 128 % 256 - 1) := by positivity
        have h6 := Nat.mul_eq_zero.mp h4
        omega
    · have h3 : |(rowE P d c).val| = ((rowE P d c).mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
        unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
        have := B16.abs_ival (rowE P d c)
        rw [show |((rowE P d c).ival : ℝ)| = (((rowE P d c).mag : ℤ) : ℝ) by rw [← this]; push_cast; rfl]
        push_cast; ring
      rw [h3, mag_rowE]
      have hm' : (magOf (fld P c) : ℝ) ≤ 255 * 2 ^ 145 := by exact_mod_cast hm
      have e : (2:ℝ) ^ 145 * (2:ℝ) ^ (-133:ℤ) = 2 ^ 12 := by
        rw [show (2:ℝ) ^ 145 = (2:ℝ) ^ (145:ℤ) by norm_cast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      have hu : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
      calc (magOf (fld P c) : ℝ) * (2:ℝ) ^ (-133:ℤ) ≤ 255 * 2 ^ 145 * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right hm' hu.le
        _ = 255 * 2 ^ 12 := by rw [mul_assoc, e]
        _ ≤ 2 ^ 20 := by norm_num
    · rw [abs_val_rowE, abs_val_rowE]
      have : (magOf (fld R c) : ℝ) ≤ (magOf (fld P c) : ℝ) := by exact_mod_cast hthr
      exact mul_le_mul_of_nonneg_right this (by positivity)
  · -- the veto inequality
    have hXr : (X:ℝ) = ∑ c : Fin d, (pp (fld P c) (fld Q c) : ℝ) := by
      rw [hX, Fin.sum_univ_eq_sum_range (fun c => (pp (fld P c) (fld Q c) : ℝ)) d]; push_cast; rfl
    have hYr : (Y:ℝ) = ∑ c : Fin d, (pn (fld P c) (fld Q c) : ℝ) := by
      rw [hY, Fin.sum_univ_eq_sum_range (fun c => (pn (fld P c) (fld Q c) : ℝ)) d]; push_cast; rfl
    have hsum1 : ∑ c, vecV Q d c * (rowE P d c).val = ((X:ℝ) - (Y:ℝ)) * (2:ℝ) ^ (-133:ℤ) := by
      rw [Finset.sum_congr rfl fun c _ => (entry P Q d c).1, ← Finset.sum_mul, Finset.sum_sub_distrib, ← hXr, ← hYr]
    have hsum2 : ∑ c, |vecV Q d c * (rowE P d c).val| = ((X:ℝ) + (Y:ℝ)) * (2:ℝ) ^ (-133:ℤ) := by
      rw [Finset.sum_congr rfl fun c _ => (entry P Q d c).2, ← Finset.sum_mul, Finset.sum_add_distrib, ← hXr, ← hYr]
    have hsq : ∑ c, (rowE P d c).val ^ 2 = (Z:ℝ) * (2:ℝ) ^ (-266:ℤ) := by
      have e1 : ∀ c, (rowE P d c).val ^ 2 = ((magOf (fld P c) * magOf (fld P c) : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
        intro c
        have h1 : (rowE P d c).val ^ 2 = |(rowE P d c).val| ^ 2 := (sq_abs _).symm
        have h2 : |(rowE P d c).val| = ((rowE P d c).mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
          unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
          have := B16.abs_ival (rowE P d c)
          rw [show |((rowE P d c).ival : ℝ)| = (((rowE P d c).mag : ℤ) : ℝ) by rw [← this]; push_cast; rfl]
          push_cast; ring
        rw [h1, h2, mag_rowE]
        have e : (2:ℝ) ^ (-266:ℤ) = (2:ℝ) ^ (-133:ℤ) * (2:ℝ) ^ (-133:ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
        rw [e]; push_cast; ring
      have hZr : (Z:ℝ) = ∑ c : Fin d, ((magOf (fld P c) * magOf (fld P c) : ℕ) : ℝ) := by
        rw [hZ, Fin.sum_univ_eq_sum_range (fun c => ((magOf (fld P c) * magOf (fld P c) : ℕ) : ℝ)) d]; push_cast; rfl
      rw [Finset.sum_congr rfl fun c _ => e1 c, ← Finset.sum_mul, ← hZr]
    -- the integer inequality, read as real numbers
    set u := (2:ℝ) ^ (-133:ℤ) with hu
    have hu0 : 0 < u := by positivity
    have hN : 101 * X < 99 * Y := hlt
    set N : ℕ := 99 * Y - 101 * X with hNdef
    have hNr : (N:ℝ) = 99 * (Y:ℝ) - 101 * (X:ℝ) := by
      rw [hNdef, Nat.cast_sub (by omega)]; push_cast; ring
    have hle' : (10000:ℝ) * Kn * Kn * (Z * eden + enum * d * 2 ^ 266) ≤ d * (N * N) * eden * 4 ^ Ks := by
      have : 10000 * Kn * Kn * (Z * eden + enum * d * 2 ^ 266) ≤ d * (N * N) * eden * 4 ^ Ks := hle
      exact_mod_cast this
    have heps : (0:ℝ) < (enum:ℝ) / eden := by positivity
    have hrho := rho_sq heps (rowE P d)
    rw [Fintype.card_fin, hsq] at hrho
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd
    have he0 : (0:ℝ) < eden := by exact_mod_cast he
    have hρ0 := rho_pos heps (rowE P d)
    set ρ := rho ((enum:ℝ) / eden) (rowE P d) with hρ
    have huu : u * u = (2:ℝ) ^ (-266:ℤ) := by rw [hu, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    have h266 : (2:ℝ) ^ 266 * (2:ℝ) ^ (-266:ℤ) = 1 := by
      rw [show (2:ℝ) ^ 266 = (2:ℝ) ^ (266:ℤ) by norm_cast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    -- (Kn rho)^2 <= (2^Ks u N / 100)^2
    have h4 : (4:ℝ) ^ Ks = (2 ^ Ks) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsqle : ((Kn:ℝ) * ρ) ^ 2 ≤ (2 ^ Ks * u * N / 100) ^ 2 := by
      rw [mul_pow, hrho]
      have key : (Kn:ℝ) ^ 2 * (Z * (2:ℝ) ^ (-266:ℤ) / d + enum / eden) * (10000 * d * eden * (2:ℝ) ^ 266)
          = 10000 * Kn * Kn * (Z * eden + enum * d * 2 ^ 266) := by
        field_simp
      have key2 : (2 ^ Ks * u * N / 100) ^ 2 * (10000 * d * eden * (2:ℝ) ^ 266) = d * (N * N) * eden * 4 ^ Ks := by
        have : (2 ^ Ks * u * N / 100) ^ 2 = (2 ^ Ks) ^ 2 * (u * u) * (N * N) / 10000 := by ring
        rw [this, huu, h4]
        field_simp
      have hpos : (0:ℝ) < 10000 * d * eden * (2:ℝ) ^ 266 := by positivity
      have := hle'
      rw [← key, ← key2] at this
      exact le_of_mul_le_mul_right this hpos
    have hKρ : (Kn:ℝ) / 2 ^ Ks * ρ ≤ u * N / 100 := by
      have hb : 0 ≤ 2 ^ Ks * u * N / 100 := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hu0.le) (Nat.cast_nonneg _)) (by norm_num)
      have h5 := (abs_le_of_sq_le_sq' hsqle hb).2
      have h6 : (0:ℝ) < 2 ^ Ks := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h6]
      linarith
    rw [hsum1, hsum2]
    have : ((X:ℝ) - Y) * u + ((X:ℝ) + Y) * u / 100 = -(u * N / 100) := by rw [hNr]; ring
    rw [this]
    linarith

end Cert
