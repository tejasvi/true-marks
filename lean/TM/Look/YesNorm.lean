/-
TM.Look.YesNorm: the normalised YES or GIVEN row after layer 10 (`YesNorm` of TM.Look.P11Facts).
* The row PYES: its squares add up to NPY 2^-266 (about 0.98577, one kernel check over its 2560 fields); it is 0 at the copy
  columns, at the columns of v40 and at column 17, and 31/512 at column 10.
* After layer 10 the row keeps PYES off the copy columns and has entries of size at most 5/4096 in them, so its squares lie
  between NPY 2^-266 and NPY 2^-266 + 60 (5/4096)^2, and rho^2 lies in [38606, 38611] 10^-8.
* So 5/4096 / rho lies in [0.0621, 0.06213], within half a bf16 step of 127/2048 even after contract v3's tight norm clause
  (`rms_window`): an entry +-5/4096 is normalised to exactly +-127/2048; an entry 0 to exactly 0 (the norm clause and the bf16
  grid); column 10 to a number in [3, 16/5]; without a record every copy (at most 2^-42) to at most 2^-36 in size.
-/
import TM.Look.P11Facts
import TM.Look.QKNorm

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-! ## 1. The row PYES -/

section data

/-- the sum of the squared magnitudes of the fields of PYES, in units of 2^-266 -/
def NPY : ℕ := 116883896818481364180665552446864870182163605413036192726879163275987578014138368

theorem pyes_sq_nat : ∑ c ∈ Finset.range 2560, magOf (fld TM.Parse.PYES c) ^ 2 = NPY := by decide +kernel

/-- **the squares of PYES** -/
theorem pyes_sq : ∑ c : Fin dq, (Cert.rowE TM.Parse.PYES dq c).val ^ 2 = (NPY : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
  have h1 : ∀ c : Fin dq, (Cert.rowE TM.Parse.PYES dq c).val ^ 2 =
      ((magOf (fld TM.Parse.PYES c.val) ^ 2 : ℕ) : ℝ) * (2:ℝ) ^ (-266:ℤ) := by
    intro c
    have e : ((2:ℝ) ^ (-133:ℤ)) ^ 2 = (2:ℝ) ^ (-266:ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [show (Cert.rowE TM.Parse.PYES dq c).val ^ 2 = |(Cert.rowE TM.Parse.PYES dq c).val| ^ 2 from (sq_abs _).symm,
      abs_val_rowE]
    push_cast
    rw [mul_pow, e]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.sum_mul]
  congr 1
  rw [← pyes_sq_nat, Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun c => ((magOf (fld TM.Parse.PYES c) ^ 2 : ℕ) : ℝ)) 2560

set_option exponentiation.threshold 400 in
theorem pyes_sq_bounds : (98577:ℝ) / 100000 ≤ (NPY : ℝ) * (2:ℝ) ^ (-266:ℤ) ∧
    (NPY : ℝ) * (2:ℝ) ^ (-266:ℤ) ≤ 98578 / 100000 := by
  unfold NPY; constructor <;> norm_num

theorem copy_chk2 : Q4.colCopy.length = 60 ∧
    Q4.colCopy.all (fun c => decide (c < 2560) && fld TM.Parse.PYES c == 0) = true := by decide +kernel

theorem zcols_chk : (17 :: Q4.v40Cols).all (fun c => decide (c < 2560) && fld TM.Parse.PYES c == 0 &&
    decide (c ∉ Q4.colCopy)) = true := by decide +kernel

theorem col10_chk : fld TM.Parse.PYES 10 = 15736 ∧ 10 ∉ Q4.colCopy := by decide +kernel

theorem copy_lt_chk : (List.range 60).all (fun i => decide (cCopy i < 2560)) = true := by decide +kernel

theorem copy_lt {i : ℕ} (hi : i < 60) : cCopy i < 2560 := by
  have h := List.all_eq_true.mp copy_lt_chk i (List.mem_range.mpr hi)
  simpa using h

theorem pyes_copy_zero (c : Fin dq) (hc : c.val ∈ Q4.colCopy) : (Cert.rowE TM.Parse.PYES dq c).val = 0 := by
  have h := List.all_eq_true.mp copy_chk2.2 c.val hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  show (bv (fld TM.Parse.PYES c.val)).val = 0
  rw [h.2]; exact val_zero16

theorem card_copy : (Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.colCopy).card ≤ 60 := by
  have h1 : (Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.colCopy).card ≤ Q4.colCopy.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun c : Fin dq => c.val)
    · intro c hc
      have hc' : c.val ∈ Q4.colCopy := by simpa using hc
      simpa using hc'
    · intro a _ b _ h
      exact Fin.ext h
  have h2 : Q4.colCopy.toFinset.card ≤ Q4.colCopy.length := List.toFinset_card_le _
  have h3 := copy_chk2.1
  omega

theorem bv_q : (bv 15742).fin ∧ (bv 15742).val = 127 / 2048 := by
  refine ⟨by decide, ?_⟩
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

theorem bv_mq : (bv 48510).fin ∧ (bv 48510).val = -(127 / 2048) := by
  refine ⟨by decide, ?_⟩
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

theorem bv_c10 : (bv 15736).val = 31 / 512 := by
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

theorem lgap_q : lgap (bv 15742) = 2 ^ 121 := by decide +kernel

theorem lgap_mq : lgap (bv 48510) = 2 ^ 121 := by decide +kernel

theorem gap_q : (lgap (bv 15742) : ℝ) = 2 ^ 121 := by
  rw [lgap_q]; norm_num

theorem gap_mq : (lgap (bv 48510) : ℝ) = 2 ^ 121 := by
  rw [lgap_mq]; norm_num

/-- a bf16 number of size at most 2^-134 is 0 (the grid of bf16 numbers has the step 2^-133) -/
theorem val_zero_of_small (b : B16) (h : |b.val| ≤ (2:ℝ) ^ (-134:ℤ)) : b.val = 0 := by
  rw [B16.val_eq_zero]
  unfold B16.val at h
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))] at h
  have e : (2:ℝ) ^ (-134:ℤ) = 1 / 2 * (2:ℝ) ^ (-133:ℤ) := by norm_num
  rw [e] at h
  have hp : (0:ℝ) < (2:ℝ) ^ (-133:ℤ) := by positivity
  have h2 : |(b.ival : ℝ)| ≤ 1 / 2 := le_of_mul_le_mul_right h hp
  have h5 : |(b.ival : ℝ)| < 1 := by linarith
  rw [abs_lt] at h5
  have h8 : (-1 : ℤ) < b.ival := by exact_mod_cast h5.1
  have h9 : b.ival < 1 := by exact_mod_cast h5.2
  omega

end data

/-! ## 2. The row after layer 10 and its norm -/

section norm

variable {K : Kernel}

/-- the entries of the copy columns after layer 10 are at most 5/4096 in size -/
theorem yes10_small' {rec : Option (Nm × ℕ)} {e r : Fin dq → B16} (h : Yes10 rec e r) (c : Fin dq)
    (hc : c.val ∈ Q4.colCopy) : |(r c).val| ≤ 5 / 4096 := by
  obtain ⟨i, hi, hci⟩ := copy_idx hc
  have ha : at' r (cCopy i) = (r c).val := by rw [hci, at'_fin]
  have hcp := h.copy
  cases rec with
  | some nv =>
    obtain ⟨n, v⟩ := nv
    simp only at hcp
    rw [← ha, hcp i hi]; exact recCopyVal_le n v i
  | none =>
    simp only at hcp
    have := hcp.1 i hi
    rw [ha] at this
    exact this.trans (by norm_num)

/-- **the squares of the row after layer 10**: between those of PYES and those plus 60 (5/4096)^2 -/
theorem yes_sq_bounds {rec : Option (Nm × ℕ)} {r : Fin dq → B16} (hY : Yes10 rec (Cert.rowE TM.Parse.PYES dq) r) :
    (NPY : ℝ) * (2:ℝ) ^ (-266:ℤ) ≤ ∑ c, (r c).val ^ 2 ∧
    ∑ c, (r c).val ^ 2 ≤ (NPY : ℝ) * (2:ℝ) ^ (-266:ℤ) + 60 * (5 / 4096) ^ 2 := by
  rw [← pyes_sq]
  constructor
  · apply Finset.sum_le_sum
    intro c _
    by_cases hc : c.val ∈ Q4.colCopy
    · rw [pyes_copy_zero c hc]
      have := sq_nonneg (r c).val
      simpa using this
    · rw [hY.keep c hc]
  · have hsq : ∀ c, (r c).val ^ 2 ≤ (Cert.rowE TM.Parse.PYES dq c).val ^ 2 +
        (if c.val ∈ Q4.colCopy then (5 / 4096 : ℝ) ^ 2 else 0) := by
      intro c
      by_cases hc : c.val ∈ Q4.colCopy
      · rw [if_pos hc, pyes_copy_zero c hc]
        have := yes10_small' hY c hc
        have h2 : (r c).val ^ 2 ≤ (5 / 4096) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h0 : (0:ℝ) ^ 2 = 0 := by norm_num
        rw [h0, zero_add]; exact h2
      · rw [if_neg hc, hY.keep c hc, add_zero]
    have hcard : ((Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.colCopy).card : ℝ) ≤ 60 := by
      exact_mod_cast card_copy
    calc ∑ c, (r c).val ^ 2 ≤ ∑ c, ((Cert.rowE TM.Parse.PYES dq c).val ^ 2 +
          (if c.val ∈ Q4.colCopy then (5 / 4096 : ℝ) ^ 2 else 0)) := Finset.sum_le_sum fun c _ => hsq c
      _ = ∑ c, (Cert.rowE TM.Parse.PYES dq c).val ^ 2 +
          ((Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.colCopy).card : ℝ) * (5 / 4096) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c, (Cert.rowE TM.Parse.PYES dq c).val ^ 2 + 60 * (5 / 4096) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by norm_num : (0:ℝ) ≤ (5 / 4096) ^ 2))

/-- 5/4096 / rho in [0.0621, 0.06213] for rho^2 in [38606, 38611] 10^-8 -/
theorem qdiv_bounds {ρ : ℝ} (hρ : 0 < ρ) (hL : (38606:ℝ) / 100000000 ≤ ρ ^ 2) (hH : ρ ^ 2 ≤ 38611 / 100000000) :
    (621:ℝ) / 10000 ≤ 5 / 4096 / ρ ∧ 5 / 4096 / ρ ≤ 6213 / 100000 := by
  constructor
  · rw [le_div_iff₀ hρ]
    have h1 : ((621:ℝ) / 10000 * ρ) ^ 2 ≤ (5 / 4096) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ ((621:ℝ) / 10000) ^ 2)
      calc ((621:ℝ) / 10000 * ρ) ^ 2 = ((621:ℝ) / 10000) ^ 2 * ρ ^ 2 := by ring
        _ ≤ ((621:ℝ) / 10000) ^ 2 * (38611 / 100000000) := this
        _ ≤ (5 / 4096) ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h1
  · rw [div_le_iff₀ hρ]
    have h1 : ((5:ℝ) / 4096) ^ 2 ≤ ((6213:ℝ) / 100000 * ρ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ ((6213:ℝ) / 100000) ^ 2)
      calc ((5:ℝ) / 4096) ^ 2 ≤ ((6213:ℝ) / 100000) ^ 2 * (38606 / 100000000) := by norm_num
        _ ≤ ((6213:ℝ) / 100000) ^ 2 * ρ ^ 2 := this
        _ = ((6213:ℝ) / 100000 * ρ) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 h1

/-- 31/512 / rho in [3.05, 3.1] for rho^2 in [38606, 38611] 10^-8 -/
theorem c10_bounds {ρ : ℝ} (hρ : 0 < ρ) (hL : (38606:ℝ) / 100000000 ≤ ρ ^ 2) (hH : ρ ^ 2 ≤ 38611 / 100000000) :
    (305:ℝ) / 100 ≤ 31 / 512 / ρ ∧ 31 / 512 / ρ ≤ 31 / 10 := by
  constructor
  · rw [le_div_iff₀ hρ]
    have h1 : ((305:ℝ) / 100 * ρ) ^ 2 ≤ (31 / 512) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hH (by norm_num : (0:ℝ) ≤ ((305:ℝ) / 100) ^ 2)
      calc ((305:ℝ) / 100 * ρ) ^ 2 = ((305:ℝ) / 100) ^ 2 * ρ ^ 2 := by ring
        _ ≤ ((305:ℝ) / 100) ^ 2 * (38611 / 100000000) := this
        _ ≤ (31 / 512) ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h1
  · rw [div_le_iff₀ hρ]
    have h1 : ((31:ℝ) / 512) ^ 2 ≤ ((31:ℝ) / 10 * ρ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ ((31:ℝ) / 10) ^ 2)
      calc ((31:ℝ) / 512) ^ 2 ≤ ((31:ℝ) / 10) ^ 2 * (38606 / 100000000) := by norm_num
        _ ≤ ((31:ℝ) / 10) ^ 2 * ρ ^ 2 := this
        _ = ((31:ℝ) / 10 * ρ) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).1 h1

/-- an entry 0 is normalised to exactly 0 -/
theorem norm_zero_entry (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (hyf : ∀ c, (y j c).fin)
    (hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (c : Fin dq) (hc : (y j c).val = 0) : (K.norm A11.n1 y j c).val = 0 := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨-, -, h3⟩ := norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d
  rw [hc, zero_div, abs_zero, zero_div, zero_add, sub_zero] at h3
  exact val_zero_of_small _ h3

/-- an entry +5/4096 is normalised to exactly 127/2048 -/
theorem norm_q (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (hyf : ∀ c, (y j c).fin)
    (hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hL : (38606:ℝ) / 100000000 ≤ rho (1 / 1000000) (y j) ^ 2)
    (hH : rho (1 / 1000000) (y j) ^ 2 ≤ 38611 / 100000000) (c : Fin dq) (hc : (y j c).val = 5 / 4096) :
    (K.norm A11.n1 y j c).val = 127 / 2048 := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ := rho_pos heps (y j)
  obtain ⟨hA0, hB0⟩ := qdiv_bounds hρ hL hH
  have hA : (621:ℝ) / 10000 ≤ (y j c).val / rho (1 / 1000000) (y j) := by rw [hc]; exact hA0
  have hB : (y j c).val / rho (1 / 1000000) (y j) ≤ 6213 / 100000 := by rw [hc]; exact hB0
  have hM : |(y j c).val / rho (1 / 1000000) (y j)| ≤ 6213 / 100000 := by
    rw [abs_le]; constructor <;> linarith
  have hwin := window_of_interval (b := bv 15742) hA hB hM (by rw [bv_q.2, gap_q]; norm_num)
    (by rw [bv_q.2, gap_q]; norm_num)
  have hne : (2:ℝ) ^ (-126:ℤ) ≤ |(y j c).val / rho (1 / 1000000) (y j)| := by
    rw [abs_of_pos (by linarith)]
    have : (2:ℝ) ^ (-126:ℤ) ≤ 621 / 10000 := by norm_num
    linarith
  have hrms := rms_window hK y j c sz_d hyf hyb hne bv_q.1 (by decide) hwin
  obtain ⟨-, h2, -⟩ := norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d
  rw [h2, hrms, bv_q.2]

/-- an entry -5/4096 is normalised to exactly -127/2048 -/
theorem norm_mq (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (hyf : ∀ c, (y j c).fin)
    (hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hL : (38606:ℝ) / 100000000 ≤ rho (1 / 1000000) (y j) ^ 2)
    (hH : rho (1 / 1000000) (y j) ^ 2 ≤ 38611 / 100000000) (c : Fin dq) (hc : (y j c).val = -(5 / 4096)) :
    (K.norm A11.n1 y j c).val = -(127 / 2048) := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρ := rho_pos heps (y j)
  obtain ⟨hA, hB⟩ := qdiv_bounds hρ hL hH
  have e : (y j c).val / rho (1 / 1000000) (y j) = -(5 / 4096 / rho (1 / 1000000) (y j)) := by
    rw [hc, neg_div]
  have hA' : -(6213:ℝ) / 100000 ≤ (y j c).val / rho (1 / 1000000) (y j) := by rw [e]; linarith
  have hB' : (y j c).val / rho (1 / 1000000) (y j) ≤ -(621:ℝ) / 10000 := by rw [e]; linarith
  have hM : |(y j c).val / rho (1 / 1000000) (y j)| ≤ 6213 / 100000 := by
    rw [abs_le]; constructor <;> linarith
  have hwin := window_of_interval (b := bv 48510) hA' hB' hM (by rw [bv_mq.2, gap_mq]; norm_num)
    (by rw [bv_mq.2, gap_mq]; norm_num)
  have hne : (2:ℝ) ^ (-126:ℤ) ≤ |(y j c).val / rho (1 / 1000000) (y j)| := by
    rw [abs_of_neg (by linarith)]
    have : (2:ℝ) ^ (-126:ℤ) ≤ 621 / 10000 := by norm_num
    linarith
  have hrms := rms_window hK y j c sz_d hyf hyb hne bv_mq.1 (by decide) hwin
  obtain ⟨-, h2, -⟩ := norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d
  rw [h2, hrms, bv_mq.2]

/-- an entry of size at most 2^-42 is normalised to at most 2^-36 in size -/
theorem norm_tiny (hK : KR3 K) {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (hyf : ∀ c, (y j c).fin)
    (hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hL : (38606:ℝ) / 100000000 ≤ rho (1 / 1000000) (y j) ^ 2)
    (c : Fin dq) (hc : |(y j c).val| ≤ (2:ℝ) ^ (-42:ℤ)) : |(K.norm A11.n1 y j c).val| ≤ (2:ℝ) ^ (-36:ℤ) := by
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  have hρpos := rho_pos heps (y j)
  have hρ52 : 1 / 52 ≤ rho (1 / 1000000) (y j) := by
    have h : ((1:ℝ) / 52) ^ 2 ≤ rho (1 / 1000000) (y j) ^ 2 := le_trans (by norm_num) hL
    exact (pow_le_pow_iff_left₀ (by norm_num) hρpos.le two_ne_zero).1 h
  have hu : |(y j c).val / rho (1 / 1000000) (y j)| ≤ (2:ℝ) ^ (-42:ℤ) * 52 := by
    rw [abs_div, abs_of_pos hρpos, div_le_iff₀ hρpos]
    calc |(y j c).val| ≤ (2:ℝ) ^ (-42:ℤ) := hc
      _ = (2:ℝ) ^ (-42:ℤ) * 52 * (1 / 52) := by ring
      _ ≤ (2:ℝ) ^ (-42:ℤ) * 52 * rho (1 / 1000000) (y j) := mul_le_mul_of_nonneg_left hρ52 (by positivity)
  obtain ⟨-, -, h3⟩ := norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d
  have h4 := abs_sub_abs_le_abs_sub (K.norm A11.n1 y j c).val ((y j c).val / rho (1 / 1000000) (y j))
  have h5 : (2:ℝ) ^ (-42:ℤ) * 52 + (2:ℝ) ^ (-42:ℤ) * 52 / 200 + (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-36:ℤ) := by norm_num
  generalize |(y j c).val / rho (1 / 1000000) (y j)| = U at hu h3 h4
  generalize |(K.norm A11.n1 y j c).val - (y j c).val / rho (1 / 1000000) (y j)| = D at h3 h4
  generalize (2:ℝ) ^ (-42:ℤ) = a at hu h5
  generalize (2:ℝ) ^ (-134:ℤ) = t at h3 h5
  have h7 : U / 200 ≤ a * 52 / 200 := div_le_div_of_nonneg_right hu (by norm_num)
  calc |(K.norm A11.n1 y j c).val| ≤ U + D := sub_le_iff_le_add'.mp h4
    _ ≤ U + (U / 200 + t) := add_le_add le_rfl h3
    _ ≤ a * 52 + (a * 52 / 200 + t) := add_le_add hu (add_le_add h7 le_rfl)
    _ = a * 52 + a * 52 / 200 + t := by ring
    _ ≤ (2:ℝ) ^ (-36:ℤ) := h5

/-- **(b) YesNorm**: the normalised YES or GIVEN row after layer 10 -/
theorem yesNorm : YesNorm := by
  intro K hK T y j rec hY
  have heps : (0:ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨hS1, hS2⟩ := yes_sq_bounds hY
  obtain ⟨hN1, hN2⟩ := pyes_sq_bounds
  have hq : (60:ℝ) * (5 / 4096) ^ 2 ≤ 1 / 10000 := by norm_num
  have hS1' : (98577:ℝ) / 100000 ≤ ∑ c, (y j c).val ^ 2 := le_trans hN1 hS1
  have hS2' : ∑ c, (y j c).val ^ 2 ≤ 98578 / 100000 + 1 / 10000 := by linarith
  have hyf : ∀ c, (y j c).fin := hY.fin
  have hyb1 : ∀ c, |(y j c).val| ≤ 1 := fun c => by
    have h1 : (y j c).val ^ 2 ≤ ∑ c, (y j c).val ^ 2 :=
      Finset.single_le_sum (f := fun c => (y j c).val ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have h2 : (y j c).val ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff_abs_le_one _).mp h2
  have hyb : ∀ c, |(y j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hyb1 c).trans (by norm_num)
  have hcardR : ((Fintype.card (Fin dq) : ℕ) : ℝ) = 2560 := by rw [Fintype.card_fin]; norm_num [dq]
  have hρsq : rho (1 / 1000000) (y j) ^ 2 = (∑ c, (y j c).val ^ 2) / 2560 + 1 / 1000000 := by
    rw [rho_sq heps (y j), hcardR]
  have hL : (38606:ℝ) / 100000000 ≤ rho (1 / 1000000) (y j) ^ 2 := by rw [hρsq]; linarith
  have hH : rho (1 / 1000000) (y j) ^ 2 ≤ 38611 / 100000000 := by rw [hρsq]; linarith
  have hρ := rho_pos heps (y j)
  have hfin : ∀ c, (K.norm A11.n1 y j c).fin := fun c =>
    (norm_one2 hK.toOk2 heps A11.n1 y j c Cert.bv_one hyf hyb sz_d).1
  -- the zero columns: v40 and column 17
  have hz : ∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0 := by
    intro c hc
    apply norm_zero_entry hK y j hyf hyb c
    have hmem : c.val ∈ 17 :: Q4.v40Cols := List.mem_cons.mpr (hc.elim Or.inr Or.inl)
    have h := List.all_eq_true.mp zcols_chk c.val hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [hY.keep c h.2]
    show (bv (fld TM.Parse.PYES c.val)).val = 0
    rw [h.1.2]; exact val_zero16
  -- column 10
  have h10 : 3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5 := by
    have hc10 : (10:ℕ) < dq := by decide
    have e10 : at' (K.norm A11.n1 y j) 10 = (K.norm A11.n1 y j ⟨10, hc10⟩).val := at'_fin _ ⟨10, hc10⟩
    rw [e10]
    have hv : (y j ⟨10, hc10⟩).val = 31 / 512 := by
      rw [hY.keep ⟨10, hc10⟩ col10_chk.2]
      show (bv (fld TM.Parse.PYES 10)).val = 31 / 512
      rw [col10_chk.1]; exact bv_c10
    obtain ⟨hA0, hB0⟩ := c10_bounds hρ hL hH
    have hA : (305:ℝ) / 100 ≤ (y j ⟨10, hc10⟩).val / rho (1 / 1000000) (y j) := by rw [hv]; exact hA0
    have hB : (y j ⟨10, hc10⟩).val / rho (1 / 1000000) (y j) ≤ 31 / 10 := by rw [hv]; exact hB0
    obtain ⟨-, -, h3⟩ := norm_one2 hK.toOk2 heps A11.n1 y j ⟨10, hc10⟩ Cert.bv_one hyf hyb sz_d
    have hpos : 0 ≤ (y j ⟨10, hc10⟩).val / rho (1 / 1000000) (y j) := by linarith
    rw [abs_of_nonneg hpos] at h3
    have hτ : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 1000 := by norm_num
    rw [abs_le] at h3
    constructor <;> linarith [h3.1, h3.2]
  refine ⟨hfin, hz, h10, ?_⟩
  have hxat : ∀ i (hi : i < 60), at' (K.norm A11.n1 y j) (cCopy i) =
      (K.norm A11.n1 y j ⟨cCopy i, copy_lt hi⟩).val := fun i hi => at'_fin _ ⟨cCopy i, copy_lt hi⟩
  have hyat : ∀ i (hi : i < 60), at' (y j) (cCopy i) = (y j ⟨cCopy i, copy_lt hi⟩).val :=
    fun i hi => at'_fin _ ⟨cCopy i, copy_lt hi⟩
  have hcp := hY.copy
  cases rec with
  | none =>
    simp only at hcp ⊢
    intro i hi
    rw [hxat i hi]
    have hv := hcp.1 i hi
    rw [hyat i hi] at hv
    exact norm_tiny hK y j hyf hyb hL _ hv
  | some nv =>
    obtain ⟨n, v⟩ := nv
    simp only at hcp ⊢
    have hat : ∀ i (hi : i < 60), (y j ⟨cCopy i, copy_lt hi⟩).val = recCopyVal n v i := fun i hi => by
      rw [← hyat i hi]; exact hcp i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [hxat 0 (by norm_num)]
      apply norm_q hK y j hyf hyb hL hH
      rw [hat 0 (by norm_num)]
      unfold recCopyVal; rw [if_pos rfl]
    · intro b hb
      rw [hxat (2 + b) (by omega)]
      have hv := hat (2 + b) (by omega)
      have e : recCopyVal n v (2 + b) = if codeBitN n b then 5 / 4096 else -(5 / 4096) := by
        unfold recCopyVal
        rw [if_neg (show ¬(2 + b = 0) by omega), if_neg (show ¬(2 + b = 1) by omega),
          if_pos (show 2 + b < 24 by omega), show 2 + b - 2 = b by omega]
      rw [e] at hv
      split_ifs with hbit
      · rw [if_pos hbit] at hv; exact norm_q hK y j hyf hyb hL hH _ hv
      · rw [if_neg hbit] at hv; exact norm_mq hK y j hyf hyb hL hH _ hv
    · intro i hi
      rw [hxat (24 + i) (by omega)]
      have hv := hat (24 + i) (by omega)
      have e : recCopyVal n v (24 + i) = if bcdN v (i / 4) (i % 4) then 5 / 4096 else 0 := by
        unfold recCopyVal
        rw [if_neg (show ¬(24 + i = 0) by omega), if_neg (show ¬(24 + i = 1) by omega),
          if_neg (show ¬(24 + i < 24) by omega), if_pos (show 24 + i < 60 by omega), show 24 + i - 24 = i by omega]
      rw [e] at hv
      split_ifs with hbit
      · rw [if_pos hbit] at hv; exact norm_q hK y j hyf hyb hL hH _ hv
      · rw [if_neg hbit] at hv; exact norm_zero_entry hK y j hyf hyb _ hv

end norm

end TM.Look.L11
