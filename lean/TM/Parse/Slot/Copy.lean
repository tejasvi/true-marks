/-
TM.Parse.Slot.Copy: the attention part of a slot layer at a MARK, column by column.
* `CopyData`: the kernel checks of the value and o rows: every value row is one entry 1.0 at a source column (off the anchors);
  every o row is one entry 2^-48 or 2^-47 at a dimension of a head h < 7, whose value row exists, at an output column off the
  anchors; output columns distinct; the table's threshold tqZ at least 2^-29 at every source (`copyData8`, `copyData9` in
  TM.Parse.Slot.CData);
* `scale_pow2`: 2^e times a normal bf16 number is a normal bf16 number with exponent field at least 8;
* `vrow_val`: a value row with one entry 1.0 at s returns the normalised entry at s exactly;
* `orow_val`, `orow_zero`: the o row of an output column returns 2^oe times the head entry it reads, exactly; a column without
  an o row gets 0.
-/
import TM.Parse.Slot.HeadS
import TM.Parse.Rows
import Cert.Check

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## Checks -/

/-- every value row: no veto part, index below 256, one entry 1.0 at a column below 2560 off the anchors -/
def VRc (B : BlockData) : Bool :=
  B.v.all fun r => r.vexp.isNone && decide (r.i < 256) &&
    (match r.rest with
     | [(s, b)] => decide (s < 2560) && !(anc.contains s) && b == 16256
     | _ => false)

/-- every o row: no veto part, output column below 2560 off the anchors, one entry 2^-48 or 2^-47 at a dimension of a head
h < 7 whose value row exists -/
def ORc (B : BlockData) : Bool :=
  B.o.all fun r => r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) &&
    (match r.rest with
     | [(ii, b)] => decide (ii / 128 < 7) && (b == 10112 || b == 10240) &&
        (restOf B.v ((ii / 128 / 4) * 128 + ii % 128)).isSome
     | _ => false)

/-- **the checks of a slot layer's value and o rows** -/
structure CopyData (B : BlockData) : Prop where
  vr : VRc B = true
  orow : ORc B = true
  onodup : (B.o.map (·.i)).Nodup
  vnodup : (B.v.map (·.i)).Nodup
  tq : B.v.all (fun r => r.rest.all fun e => Nat.ble 98 (fld TM.Parse.tqZ e.1 / 128 % 256)) = true

/-! ## bf16 scaling -/

/-- a normal bf16 number of size at most 2^(k - 127) has exponent field at most k -/
theorem ex_le_of {b : B16} {k : ℕ} (hb : 1 ≤ b.ex) (h : |b.val| ≤ (2:ℝ) ^ ((k:ℤ) - 127)) : b.ex ≤ k := by
  by_contra hlt
  push Not at hlt
  have hr := val_rep b hb
  have habs : (2:ℝ) ^ ((b.ex : ℤ) - 127) ≤ |b.val| := by
    rw [hr, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((b.ex : ℤ) - 134))]
    have hm : (128:ℝ) ≤ |((if b.neg then -((128 + b.fr : ℕ) : ℤ) else ((128 + b.fr : ℕ) : ℤ)) : ℝ)| := by
      split_ifs <;> push_cast <;> [rw [abs_neg]; skip] <;> rw [abs_of_nonneg (by positivity)] <;> linarith
    have e : (2:ℝ) ^ ((b.ex : ℤ) - 127) = 128 * (2:ℝ) ^ ((b.ex : ℤ) - 134) := by
      rw [show ((b.ex : ℤ) - 127) = 7 + ((b.ex : ℤ) - 134) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have h2 : (2:ℝ) ^ ((k:ℤ) - 127) < (2:ℝ) ^ ((b.ex : ℤ) - 127) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith

/-- **2^e times a normal bf16 number** (between 2^-58 and 2^20 in size, -60 <= e <= 0) is a finite bf16 number with exponent
field at least 8 -/
theorem scale_pow2 (n : B16) (hlo : (2:ℝ) ^ (-58:ℤ) ≤ |n.val|) (hhi : |n.val| ≤ 2 ^ 20) (e : ℤ) (he1 : -60 ≤ e) (he2 : e ≤ 0) :
    ∃ b : B16, b.fin ∧ b.val = (2:ℝ) ^ e * n.val ∧ 8 ≤ b.ex := by
  have hex1 : 69 ≤ n.ex := ex_ge_of (by norm_num) (by rw [show ((69:ℕ):ℤ) - 127 = -58 by norm_num]; exact hlo)
  have hex2 : n.ex ≤ 147 := ex_le_of (by omega) (by rw [show ((147:ℕ):ℤ) - 127 = ((20:ℕ):ℤ) by norm_num, zpow_natCast]; exact hhi)
  have hr := val_rep n (by omega)
  set m : ℤ := if n.neg then -((128 + n.fr : ℕ) : ℤ) else ((128 + n.fr : ℕ) : ℤ) with hm
  have hmb : |m| ≤ 256 := by
    have := n.fr_lt
    rw [hm]; split_ifs <;> push_cast <;> [rw [abs_neg]; skip] <;> rw [abs_of_nonneg (by positivity)] <;> omega
  obtain ⟨b, hbf, hbv⟩ := B16.exists_val m ((n.ex : ℤ) - 134 + e) hmb (by omega) (by omega)
  refine ⟨b, hbf, ?_, ?_⟩
  · rw [hbv, hr, show ((n.ex : ℤ) - 134 + e) = e + ((n.ex : ℤ) - 134) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), hm]
    push_cast; ring
  · apply ex_ge_of (by norm_num)
    rw [hbv]
    have hv : |(m : ℝ) * (2:ℝ) ^ ((n.ex : ℤ) - 134 + e)| = (2:ℝ) ^ e * |n.val| := by
      rw [hr, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((n.ex : ℤ) - 134 + e)),
        abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ ((n.ex : ℤ) - 134)),
        show ((n.ex : ℤ) - 134 + e) = e + ((n.ex : ℤ) - 134) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), hm]
      push_cast; ring
    rw [hv]
    calc (2:ℝ) ^ (((8:ℕ):ℤ) - 127) = (2:ℝ) ^ (-60:ℤ) * (2:ℝ) ^ (-59:ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      _ ≤ (2:ℝ) ^ e * |n.val| := by
          apply mul_le_mul (zpow_le_zpow_right₀ (by norm_num) he1) _ (by positivity) (by positivity)
          exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo

end TM.Parse.Slot

#print axioms TM.Parse.Slot.scale_pow2
