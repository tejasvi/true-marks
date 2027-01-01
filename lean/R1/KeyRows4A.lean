/-
R1.KeyRows4A: the design-(A) key rows of a block in paper 1's block format (Cert.BlockRows): every row is
2^-4 times the veto (vexp -4) with the one listed entry (1, 48896) = -1/2 at the veto-zero anchor column 1.  Then every entry is
2^-4 v_c + [c = 1] (-1/2), the same in every row (`key_rows4`; paper 1's M6att.Gen.key_rows has no listed entry).
-/
import M6att.Gen

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

theorem iv_mhalf : iv 48896 = -(2 ^ 132) := by decide

theorem bv_mhalf : (bv 48896).fin ∧ (bv 48896).val = -(1 / 2) := by
  refine ⟨by decide, ?_⟩
  rw [val_iv, iv_mhalf]
  norm_num [zpow_neg]

/-- the entry of a design-(A) key row -/
theorem key_entry4 {rows : List RowSpec} {vq : Nat}
    (hrow : rows.all (fun r => r.vexp == some (-4) && r.rest == [(1, 48896)]) = true) {n : ℕ}
    (hidx : (List.range n).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true) (i : ℕ) (hi : i < n) (c : ℕ) :
    bentry rows vq i c = (if fld vq c % 32768 = 0 then bv (if c = 1 then 48896 else 0) else bv (encode (vInt vq c) (-4))) := by
  have hs := all_range hidx i hi
  cases hf : rows.find? (fun r => r.i == i) with
  | none => rw [hf] at hs; exact absurd hs (by decide)
  | some r =>
    have hmem : r ∈ rows := List.mem_of_find?_eq_some hf
    have hr := List.all_eq_true.mp hrow r hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨hv, hre⟩ := hr
    have hra : restAt [(1, 48896)] c = if c = 1 then 48896 else 0 := by
      by_cases h : c = 1
      · subst h; rfl
      · rw [if_neg h]; simp only [restAt]; rw [if_neg (fun e => h e.symm)]
    unfold bentry entryBits
    rw [hf]
    simp only [hv, hre]
    rw [hra]
    split_ifs <;> rfl

/-- **the design-(A) key rows**: every entry is 2^-4 v_c + [c = 1] (-1/2), the same in every listed row -/
theorem key_rows4 {rows : List RowSpec} {vq : Nat}
    (hrow : rows.all (fun r => r.vexp == some (-4) && r.rest == [(1, 48896)]) = true) {n : ℕ}
    (hidx : (List.range n).all (fun i => (rows.find? (fun r => r.i == i)).isSome) = true)
    (henc : (List.range 2560).all (fun c => encOk (vInt vq c) (-4)) = true) (hv1 : fld vq 1 % 32768 = 0)
    (i : ℕ) (hi : i < n) (h0 : 0 < n) (c : Fin 2560) :
    bentry rows vq i c = bentry rows vq 0 c ∧ (bentry rows vq i c).fin ∧
      (bentry rows vq i c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 2560 c + (if c.val = 1 then -(1 / 2) else 0) := by
  refine ⟨by rw [key_entry4 hrow hidx i hi, key_entry4 hrow hidx 0 h0], ?_⟩
  rw [key_entry4 hrow hidx i hi]
  by_cases h0' : fld vq c.val % 32768 = 0
  · rw [if_pos h0']
    have hvi : vInt vq c.val = 0 := by unfold vInt; rw [h0']; simp
    have hvv : vecV vq 2560 c = 0 := by unfold vecV; rw [vdec_eq_vInt, hvi]; simp
    rw [hvv, mul_zero, zero_add]
    by_cases hc : c.val = 1
    · rw [if_pos hc, if_pos hc]; exact bv_mhalf
    · rw [if_neg hc, if_neg hc, bv_zero]; exact ⟨by decide, NetSem2.val_zero16⟩
  · rw [if_neg h0']
    have hc : c.val ≠ 1 := fun h => h0' (by rw [h]; exact hv1)
    rw [if_neg hc, add_zero]
    have he := all_range henc c.val c.isLt
    obtain ⟨hfin, hval⟩ := encode_val (vInt vq c.val) (-4) he
    rw [encB_eq_bv] at hfin hval
    refine ⟨hfin, ?_⟩
    rw [hval]
    unfold vecV; rw [vdec_eq_vInt]; ring

end R1
