/-
TM.Parse.Rows1: the value and output rows of layer 1 (TM.Parse.Data.L01), as the joint paper's R1.Rows4B for its read layer.
The bf16 facts (`abs_val_mag` .. `scale_down`) are R1.Rows4B's, copied; the kernel checks are restated for layer 1's rows: every
value row is one-hot with weight 1 at a column 18 .. 2559 whose threshold (tqZ) is at least 2^-29, index below 1024; every output
row has one entry (j, w), j < 4096, w one of 2^-49, 2^-48, 2^-47, with a value row behind it, at a veto-zero column 18 .. 2559.
-/
import TM.Parse.Lay1
import TM.Parse.Rows
import M3.ExactData

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Rows1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 TM.Parse.Lay1 Models.Qwen3_4B

/-! ### bf16 facts -/

/-- the size of a bf16 number from its magnitude -/
theorem abs_val_mag (b : B16) : |b.val| = (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := by
  have h2 : |((b.ival : ℤ) : ℝ)| = ((b.mag : ℕ) : ℝ) := by
    rw [← Int.cast_abs, B16.abs_ival b]; norm_cast
  unfold B16.val
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ)), h2]

/-- every bf16 number is below 2^(ex - 126) in size -/
theorem abs_val_lt_ex (b : B16) : |b.val| < (2:ℝ) ^ ((b.ex : ℤ) - 126) := by
  have hfr : b.fr < 128 := by unfold B16.fr; omega
  have hmN : b.mag < 2 ^ (b.ex + 7) := by
    unfold B16.mag
    by_cases h0 : b.ex = 0
    · rw [if_pos h0, h0]; norm_num; omega
    · rw [if_neg h0]
      have e : b.ex + 7 = 8 + (b.ex - 1) := by omega
      rw [e, pow_add]
      have hp : 0 < 2 ^ (b.ex - 1) := pow_pos (by norm_num) _
      rw [show (2:ℕ) ^ 8 = 256 by norm_num]
      nlinarith
  rw [abs_val_mag]
  have hm : (b.mag : ℝ) < (2:ℝ) ^ (b.ex + 7) := by exact_mod_cast hmN
  calc (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) < (2:ℝ) ^ (b.ex + 7) * (2:ℝ) ^ (-133:ℤ) :=
        mul_lt_mul_of_pos_right hm (by positivity)
    _ = (2:ℝ) ^ ((b.ex : ℤ) - 126) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; push_cast; ring

/-- a normal bf16 number is at least 2^(ex - 127) in size -/
theorem abs_val_ge_ex1 {b : B16} (h : 1 ≤ b.ex) : (2:ℝ) ^ ((b.ex : ℤ) - 127) ≤ |b.val| := by
  have hm : (2:ℝ) ^ (b.ex + 6) ≤ (b.mag : ℝ) := by
    unfold B16.mag
    rw [if_neg (by omega)]
    have e : b.ex + 6 = 7 + (b.ex - 1) := by omega
    rw [e, pow_add]
    push_cast
    have h2 : (0:ℝ) ≤ (2:ℝ) ^ (b.ex - 1) := by positivity
    have h3 : (2:ℝ) ^ 7 ≤ 128 + (b.fr : ℝ) := by
      have h0 : (0:ℝ) ≤ (b.fr : ℝ) := by positivity
      have h7 : (2:ℝ) ^ 7 = 128 := by norm_num
      rw [h7]; linarith
    exact mul_le_mul_of_nonneg_right h3 h2
  rw [abs_val_mag]
  calc (2:ℝ) ^ ((b.ex : ℤ) - 127) = (2:ℝ) ^ (b.ex + 6) * (2:ℝ) ^ (-133:ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; push_cast; ring
    _ ≤ (b.mag : ℝ) * (2:ℝ) ^ (-133:ℤ) := mul_le_mul_of_nonneg_right hm (by positivity)

/-- a bf16 number of size at least 2^e has an exponent field of at least e + 127 -/
theorem ex_ge_of_abs (b : B16) (e : ℤ) (h : (2:ℝ) ^ e ≤ |b.val|) : e + 127 ≤ (b.ex : ℤ) := by
  have h1 := abs_val_lt_ex b
  by_contra hc
  have h4 : (b.ex : ℤ) - 126 ≤ e := by omega
  have h5 : (2:ℝ) ^ ((b.ex : ℤ) - 126) ≤ (2:ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) h4
  linarith

/-- a bf16 number of size at most 2^e (e >= -126) has an exponent field of at most e + 127 -/
theorem ex_le_of_abs (b : B16) (e : ℤ) (he : -126 ≤ e) (h : |b.val| ≤ (2:ℝ) ^ e) : (b.ex : ℤ) ≤ e + 127 := by
  by_cases h0 : b.ex = 0
  · rw [h0]; push_cast; omega
  · have h1 := abs_val_ge_ex1 (b := b) (by omega)
    by_contra hc
    have h4 : e + 1 ≤ (b.ex : ℤ) - 127 := by omega
    have h5 : (2:ℝ) ^ (e + 1) ≤ (2:ℝ) ^ ((b.ex : ℤ) - 127) := zpow_le_zpow_right₀ (by norm_num) h4
    have h6 : (2:ℝ) ^ e < (2:ℝ) ^ (e + 1) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith

/-- the bits of b with k subtracted from the exponent field -/
def scaled (b : B16) (k : ℕ) : B16 := BitVec.ofNat 16 (b.toNat - 128 * k)

/-- **dividing a normal bf16 number by 2^k** (k < ex): subtract k from the exponent field; exact -/
theorem scale_down (b : B16) (k : ℕ) (hk : k + 1 ≤ b.ex) (hb : b.fin) :
    (scaled b k).fin ∧ (scaled b k).ex = b.ex - k ∧ (scaled b k).val = (2:ℝ) ^ (-(k:ℤ)) * b.val := by
  have hlt : b.toNat < 65536 := by have h := b.isLt; norm_num at h; exact h
  have hex : b.ex = b.toNat / 128 % 256 := rfl
  have hfr : b.fr = b.toNat % 128 := rfl
  have hge : 128 * k ≤ b.toNat := by omega
  have htn : (scaled b k).toNat = b.toNat - 128 * k := by
    unfold scaled; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  set b' : B16 := scaled b k with hb'
  have hex' : b'.ex = b.ex - k := by
    show b'.toNat / 128 % 256 = b.ex - k
    rw [htn, hex]; omega
  have hfr' : b'.fr = b.fr := by
    show b'.toNat % 128 = b.fr
    rw [htn, hfr]; omega
  have hneg' : b'.neg = b.neg := by
    unfold B16.neg; rw [htn]
    by_cases h : 32768 ≤ b.toNat
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have hfin' : b'.fin := by
    unfold B16.fin at hb ⊢; rw [hex']
    have : b.ex < 256 := by rw [hex]; omega
    omega
  have hmag : (b.mag : ℝ) = (b'.mag : ℝ) * (2:ℝ) ^ k := by
    unfold B16.mag
    rw [if_neg (show ¬ b.ex = 0 by omega), if_neg (show ¬ b'.ex = 0 by rw [hex']; omega), hfr', hex']
    have e : b.ex - 1 = (b.ex - k - 1) + k := by omega
    rw [e, pow_add]; push_cast; ring
  refine ⟨hfin', hex', ?_⟩
  have hival : ((b.ival : ℤ) : ℝ) = ((b'.ival : ℤ) : ℝ) * (2:ℝ) ^ k := by
    unfold B16.ival; rw [hneg']
    split_ifs
    · push_cast; rw [hmag]; ring
    · push_cast; rw [hmag]
  have e : (2:ℝ) ^ (-(k:ℤ)) * (2:ℝ) ^ k = 1 := by
    rw [zpow_neg, zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  unfold B16.val
  rw [hival]
  calc ((b'.ival : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ)
      = (2:ℝ) ^ (-(k:ℤ)) * (2:ℝ) ^ k * (((b'.ival : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ)) := by rw [e, one_mul]
    _ = (2:ℝ) ^ (-(k:ℤ)) * (((b'.ival : ℤ) : ℝ) * (2:ℝ) ^ k * (2:ℝ) ^ (-133:ℤ)) := by ring

/-! ### the value and output rows of layer 1 -/

/-- the value rows: one-hot with weight 1, index below 1024, at a column 18 .. 2559 whose threshold is at least 2^-29 -/
theorem chk_vrows : Data.L01.B.v.all (fun r => r.vexp.isNone && decide (r.i < 1024) &&
    r.rest == [((r.rest.headD (0, 0)).1, 16256)] && decide (18 ≤ (r.rest.headD (0, 0)).1) &&
    decide ((r.rest.headD (0, 0)).1 < 2560) && decide (98 ≤ fld TM.Parse.tqZ (r.rest.headD (0, 0)).1 / 128 % 256)) = true := by
  decide +kernel

/-- the output rows: one entry (j, w), j a dimension of a head, w one of 2^-49 .. 2^-47, at a column 18 .. 2559 -/
theorem chk_orows : Data.L01.B.o.all (fun r => r.vexp.isNone && decide (18 ≤ r.i) && decide (r.i < 2560) &&
    r.rest == [r.rest.headD (0, 0)] && decide ((r.rest.headD (0, 0)).1 < 4096) &&
    ((r.rest.headD (0, 0)).2 == 9984 || (r.rest.headD (0, 0)).2 == 10112 || (r.rest.headD (0, 0)).2 == 10240)) = true := by
  decide +kernel

/-- every output entry j = h * 128 + f has the value row (h / 4) * 128 + f -/
theorem chk_ov : Data.L01.B.o.all (fun r => (Data.L01.B.v.find? (fun r' => r'.i ==
    (r.rest.headD (0, 0)).1 / 128 / 4 * 128 + (r.rest.headD (0, 0)).1 % 128)).isSome) = true := by
  decide +kernel

/-- the output columns are veto-zero -/
theorem chk_oveto : Data.L01.B.o.all (fun r => fld vq r.i % 32768 == 0) = true := by
  decide +kernel

end TM.Parse.Rows1
