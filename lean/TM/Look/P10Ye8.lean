/-
TM.Look.P10Ye8: the pieces of `Yes10` that do not depend on the regime: the index of a copy column, the source columns by
index, the record bits of a line (`lbit`), the rounding of a copy plus +-5/4096, and the residual's bits outside the copy
columns.
-/
import TM.Look.P10Ye7

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

/-- the index of a copy column (0 if none) -/
def cidx (c : ℕ) : ℕ := ((List.range 60).find? (fun k => Q4.colCopy.getD k 0 == c)).getD 0

/-- the source columns by index, and the index of every copy column -/
theorem chk_idx : (List.range 60).all (fun k => cidx (Q4.colCopy.getD k 0) == k &&
    srcL.getD k 0 == (if k = 0 then 17 else if k = 1 then Q4.colDF else if k < 24 then Q4.colDB.getD (k - 2) 0
      else Q4.colDV.getD (k - 24) 0)) = true ∧ Q4.colCopy.getD 0 0 = 154 ∧ Q4.colCopy.getD 1 0 = 161 := by decide +kernel

theorem cidx_of (k : ℕ) (hk : k < 60) : cidx (Q4.colCopy.getD k 0) = k := by
  have := all_range chk_idx.1 k hk
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem srcL_of (k : ℕ) (hk : k < 60) : srcL.getD k 0 = (if k = 0 then 17 else if k = 1 then Q4.colDF else
    if k < 24 then Q4.colDB.getD (k - 2) 0 else Q4.colDV.getD (k - 24) 0) := by
  have := all_range chk_idx.1 k hk
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- the record bit of the line L in copy column k (k >= 1): DF, a name bit, a value bit -/
def lbit (L : Line Nm) (k : ℕ) : Bool :=
  if k = 1 then (lineDefines L).isSome else if k < 24 then (match lineDefines L with
    | some (n, _) => codeBitN n (k - 2)
    | none => false) else (match lineDefines L with
    | some (_, v) => bcdN v ((k - 24) / 4) ((k - 24) % 4)
    | none => false)

/-- the MARK row after the parse holds the record bits in the source columns -/
theorem payload_bits {L : Line Nm} {r : Fin dq → B16} (hr : ParseRow (some L) r) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 60)
    (s : Fin dq) (hs : s.val = srcL.getD k 0) : (r s).val = pv (lbit L k) := by
  obtain ⟨hdf, hdb, hdv⟩ := hr.payload
  rw [← at'_eq r s, hs, srcL_of k hk]
  unfold lbit
  by_cases h1 : k = 1
  · subst h1; simp only [if_neg (by norm_num : (1:ℕ) ≠ 0), if_pos rfl]; exact hdf
  · rw [if_neg (by omega), if_neg h1, if_neg h1]
    by_cases h24 : k < 24
    · rw [if_pos h24, if_pos h24]
      have := hdb ⟨k - 2, by omega⟩
      unfold cDB at this
      simp only at this
      rw [this]
      rcases lineDefines L with _ | ⟨n, v⟩ <;> rfl
    · rw [if_neg h24, if_neg h24]
      have := hdv ⟨(k - 24) / 4, by omega⟩ ⟨(k - 24) % 4, by omega⟩
      unfold cDV at this
      simp only at this
      rw [show 4 * ((k - 24) / 4) + (k - 24) % 4 = k - 24 by omega] at this
      rw [this]
      rcases lineDefines L with _ | ⟨n, v⟩ <;> rfl

/-- a copy plus +-5/4096 rounds to +-5/4096 -/
theorem round_5 {a s : ℝ} {r : B16} (h : IsRound (a + s) r) (ha : |a| ≤ (2:ℝ) ^ (-43:ℤ))
    (hs : s = 5 / 4096 ∨ s = -(5 / 4096)) : r.val = s := by
  rcases hs with hs | hs
  · have hb : (bv 15008).fin ∧ 2 ≤ (bv 15008).ex ∧ lgap (bv 15008) = 2 ^ 116 := ⟨by decide, by decide, by decide⟩
    have hv : (bv 15008).val = 5 / 4096 := by rw [val_iv, show iv 15008 = 5 * 2 ^ 121 by decide]; norm_num [zpow_neg]
    rw [hs, ← hv]
    apply round_known hb.1 hb.2.1 h
    rw [hv, hb.2.2, hs, add_sub_cancel_right]
    have : (2:ℝ) ^ (-43:ℤ) * 2 < ((2 ^ 116 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
    linarith
  · have hb : (bv 47776).fin ∧ 2 ≤ (bv 47776).ex ∧ lgap (bv 47776) = 2 ^ 116 := ⟨by decide, by decide, by decide⟩
    have hv : (bv 47776).val = -(5 / 4096) := by rw [val_iv, show iv 47776 = -(5 * 2 ^ 121) by decide]; norm_num [zpow_neg]
    rw [hs, ← hv]
    apply round_known hb.1 hb.2.1 h
    rw [hv, hb.2.2, hs, add_sub_cancel_right]
    have : (2:ℝ) ^ (-43:ℤ) * 2 < ((2 ^ 116 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) := by norm_num [zpow_neg]
    linarith

/-- the residual keeps an entry that is nonzero or +0 when 0 is added, bit for bit -/
theorem keep_bits {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hK : K.Ok2 eps m0 Tmax Ws Ns)
    {I : Type} (x y : I → B16) (i : I) (hx : (x i).fin) (hy : (y i).fin) (hy0 : (y i).val = 0)
    (hx0 : (x i).val ≠ 0 ∨ x i = 0#16) (hsmall : |(x i).val| ≤ 2 ^ 20) : K.add x y i = x i := by
  rcases hx0 with hne | hpz
  · have h := hK.add_ok x y i hx hy (by rw [hy0, add_zero]; exact hsmall.trans (by norm_num))
    have hv := h.exact hx (by rw [hy0, add_zero])
    exact B16.val_inj hv (by rw [hv]; exact hne)
  · rw [hK.add_pz x y i hpz hy hy0, hpz]

end TM.Look.P10A
