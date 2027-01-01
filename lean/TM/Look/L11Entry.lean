/-
TM.Look.L11Entry: the entries of layer 11's query, key and value matrices from the kernel checks of TM.Look.L11Rows, and the
exact matrix product with a single nonzero weight.
-/
import TM.Look.P11Mech

set_option maxRecDepth 100000

open scoped BigOperators
open NetSem NetSem2 B16

namespace TM.Look.L11

open Cert TM.Parse

/-- in sorted rows whose indices are a given list, the row found for an index of the list has that index -/
theorem find_of_idx {l : List RowSpec} (hs : sortedI l = true) {r : ℕ} (h : r ∈ l.map (·.i)) :
    ∃ x ∈ l, x.i = r ∧ l.find? (fun y => y.i == r) = some x := by
  obtain ⟨x, hx, hxi⟩ := List.mem_map.mp h
  exact ⟨x, hx, hxi, by rw [← hxi]; exact find_self hs x hx⟩

theorem find_none_of_idx {l : List RowSpec} {r : ℕ} (h : r ∉ l.map (·.i)) : l.find? (fun y => y.i == r) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [beq_iff_eq]
  intro he
  exact h (List.mem_map.mpr ⟨x, hx, he⟩)

/-- **the query rows**: entry (r, c) is the designed row's -/
theorem q_entry (r c : ℕ) : entryBits B.q TM.Look.vq40 r c = restAt (qSpec r) c := by
  unfold entryBits
  by_cases hq : (qSpec r).isEmpty = true
  · have hnil : qSpec r = [] := List.isEmpty_iff.mp hq
    have hnot : r ∉ B.q.map (·.i) := by
      rw [q_idx]; simp [hq]
    rw [find_none_of_idx hnot, hnil]; rfl
  · by_cases hr : r < 4096
    · have hin : r ∈ B.q.map (·.i) := by
        rw [q_idx]; simp [hq, hr]
      obtain ⟨x, hx, hxi, hf⟩ := find_of_idx q_sorted hin
      rw [hf]
      have h := List.all_eq_true.mp q_rows x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hv, hrest⟩, -⟩ := h
      simp only [hv, hrest, hxi]
    · have hnot : r ∉ B.q.map (·.i) := by
        rw [q_idx]; simp [hr]
      rw [find_none_of_idx hnot]
      have : qSpec r = [] := by unfold qSpec; rw [if_neg (by omega)]
      rw [this]; rfl

/-- **the value rows**: entry (r, c) is the designed row's -/
theorem v_entry (r c : ℕ) : entryBits B.v TM.Look.vq40 r c = restAt (vSpec r) c := by
  unfold entryBits
  by_cases hq : (vSpec r).isEmpty = true
  · have hnil : vSpec r = [] := List.isEmpty_iff.mp hq
    have hnot : r ∉ B.v.map (·.i) := by
      rw [v_idx]; simp [hq]
    rw [find_none_of_idx hnot, hnil]; rfl
  · by_cases hr : r < 4096
    · have hin : r ∈ B.v.map (·.i) := by
        rw [v_idx]; simp [hq, hr]
      obtain ⟨x, hx, hxi, hf⟩ := find_of_idx v_sorted hin
      rw [hf]
      have h := List.all_eq_true.mp v_rows x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hv, hrest⟩, -⟩ := h
      simp only [hv, hrest, hxi]
    · have hnot : r ∉ B.v.map (·.i) := by
        rw [v_idx]; simp [hr]
      rw [find_none_of_idx hnot]
      have : vSpec r = [] := by
        unfold vSpec; rw [if_neg (by omega)]
      rw [this]; rfl

/-- **the key rows**: every row r < 512 carries the veto part 2^6 v40 and the designed rest -/
theorem k_entry (r c : ℕ) (hr : r < 512) : entryBits B.k TM.Look.vq40 r c =
    if fld TM.Look.vq40 c % 32768 = 0 then restAt (kSpec r) c else encode (vInt TM.Look.vq40 c) 6 := by
  unfold entryBits
  have hin : r ∈ B.k.map (·.i) := by rw [k_idx]; exact List.mem_range.mpr hr
  obtain ⟨x, hx, hxi, hf⟩ := find_of_idx k_sorted hin
  rw [hf]
  have h := List.all_eq_true.mp k_rows x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hrest⟩ := h
  simp only [hv, hrest, hxi]

/-- a single designed entry as a function of the column -/
theorem restAt_single (c0 b c : ℕ) : bv (restAt [(c0, b)] c) = if c0 = c then bv b else 0#16 := by
  show bv (if c0 = c then b else 0) = _
  split_ifs <;> rfl

theorem restAt_nil (c : ℕ) : bv (restAt [] c) = 0#16 := rfl

/-! ## The matrix product with one nonzero weight -/

variable {K : Kernel}

/-- **one nonzero weight**: if row i of w has the single nonzero entry wb at column c0, and the product wb x_c0 is z 2^e with
|z| <= 256, the kernel's product is exactly z 2^e -/
theorem lin_single (hK : KR3 K) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hsh : Sh2 (shapes Vq dq Hq Gq mq Fq) ι κ) (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι) (c0 : κ)
    {wb : B16} (hw : ∀ c, w i c = if c = c0 then wb else 0#16) (hwb : wb.fin) (hx : ∀ c, (x p c).fin) (z e : ℤ)
    (hz : |z| ≤ 256) (he : -126 ≤ e) (he2 : e ≤ 90) (hprod : wb.val * (x p c0).val = z * (2:ℝ) ^ e)
    (hnrm : wb.val * (x p c0).val = 0 ∨ (Nrm wb ∧ Nrm (x p c0))) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = z * (2:ℝ) ^ e := by
  have hwf : ∀ c, (w i c).fin := fun c => by rw [hw c]; split_ifs; exact hwb; decide
  have hp : ∀ c, (w i c).val * (x p c).val = if c = c0 then z * (2:ℝ) ^ e else 0 := fun c => by
    rw [hw c]; split_ifs with h
    · rw [h, hprod]
    · rw [val_zero16, zero_mul]
  have hsum : ∑ c, (w i c).val * (x p c).val = z * (2:ℝ) ^ e := by
    rw [Finset.sum_congr rfl fun c _ => hp c, Finset.sum_ite_eq' Finset.univ c0, if_pos (Finset.mem_univ _)]
  have hsabs : ∑ c, |(w i c).val * (x p c).val| = |(z : ℝ)| * (2:ℝ) ^ e := by
    rw [Finset.sum_congr rfl fun c _ => by rw [hp c, apply_ite (fun t => |t|), abs_zero],
      Finset.sum_ite_eq' Finset.univ c0, if_pos (Finset.mem_univ _), abs_mul,
      abs_of_pos (show (0:ℝ) < (2:ℝ) ^ e by positivity)]
  have hz' : |(z : ℝ)| ≤ (2:ℝ) ^ (24:ℤ) := by
    have h1 : ((|z| : ℤ) : ℝ) ≤ 256 := by exact_mod_cast hz
    rw [Int.cast_abs] at h1
    exact h1.trans (by norm_num)
  have hr := hK.lin_exact24 w x p i hsh hwf hx e he
    (fun c => by
      rw [hw c]; split_ifs with h
      · subst h; exact hnrm
      · left; rw [val_zero16, zero_mul])
    (fun c => by
      rw [hp c]; split_ifs
      · exact ⟨z, rfl⟩
      · exact ⟨0, by simp⟩)
    (by rw [hsabs]; exact mul_le_mul_of_nonneg_right hz' (by positivity))
    (by
      rw [hsabs]
      calc |(z : ℝ)| * (2:ℝ) ^ e ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ (90:ℤ) :=
            mul_le_mul hz' (zpow_le_zpow_right₀ (by norm_num) he2) (by positivity) (by positivity)
        _ ≤ (2:ℝ) ^ (120:ℤ) := by rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [hsum] at hr
  exact ⟨hr.fin, hr.of_int z e hz (by omega) (by omega) rfl⟩

end TM.Look.L11
