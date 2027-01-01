/-
TM.Parse.Sem.Mal: the codes of a line the interface does not hold (lemma P, part P5).  For every window the model's row after
layer 9 has interface codes 0 or 1, no found flag, no digit bit of a slot with a name, the HASNAME flag of every slot with a name,
slot codes that are empty or a name's signed code word, and payload codes 0 or 2^-6 (`malOK_of`); its WF clause comes from
the soundness of the parse (TM.Parse.Sem.Sound).
-/
import TM.Parse.Sem.EncO

namespace TM.Parse.Sem

open Finset TM TM.System1 TM.Parse

variable {w : ℕ → Sym}

/-! ## The names that layers 8 and 9 read -/

theorem nameOf_some_pos {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 13) {n : Nm} (h : nameOfM w s = some n) :
    ∃ p ∈ Icc 1 31, dist6P w s p ∧ w p = .sn n := by
  have hs0 : s ≠ 0 := by omega
  have hf : flagM w s = 1 := by
    by_contra hne
    unfold nameOfM at h
    rw [if_neg hne] at h
    exact absurd h (by simp)
  have hu := hf
  rw [flagM_pos w s hs1 (by omega)] at hu
  obtain ⟨p, hp, hd⟩ := bI_eq_one.1 hu
  unfold nameOfM at h
  rw [if_pos hf, selM_pos w hs1 hs hp hd] at h
  refine ⟨p, hp, hd, ?_⟩
  cases hw : w p <;> rw [hw] at h <;> simp_all

theorem nameOf_some_zero {n : Nm} (h : nameOfM w 0 = some n) : ∃ k ∈ Icc 1 31, isStart w k ∧ w k = .pn n := by
  have hf : flagM w 0 = 1 := by
    by_contra hne
    unfold nameOfM at h
    rw [if_neg hne] at h
    exact absurd h (by simp)
  have hu := hf
  rw [flagM_zero] at hu
  obtain ⟨k, hk, hst⟩ := bI_eq_one.1 hu
  unfold nameOfM at h
  rw [if_pos hf, selM_zero w hk hst] at h
  refine ⟨k, hk, hst, ?_⟩
  cases hw : w k <;> rw [hw] at h <;> simp_all

theorem bI_01 (P : Prop) [Decidable P] : bI P = 0 ∨ bI P = 1 := by unfold bI; split_ifs <;> simp

theorem nameM_01 (s : ℕ) : nameM w s = 0 ∨ nameM w s = 1 := bI_01 _

theorem nameM_ne {s : ℕ} (h : nameM w s ≠ 0) : ∃ n, nameOfM w s = some n := by
  unfold nameM at h
  cases hn : nameOfM w s with
  | none => rw [hn] at h; simp [bI] at h
  | some n => exact ⟨n, rfl⟩

theorem formVal_01 (i : ℕ) (hi : i < 9) : formVal w i = 0 ∨ formVal w i = 1 := by
  interval_cases i
  · exact (formVal_eq w .given) ▸ bI_01 _
  · exact (formVal_eq w .product) ▸ bI_01 _
  · exact (formVal_eq w .exact) ▸ bI_01 _
  · exact (formVal_eq w .quot) ▸ bI_01 _
  · exact (formVal_eq w .rem) ▸ bI_01 _
  · exact (formVal_eq w .sum) ▸ bI_01 _
  · exact (formVal_eq w .lt) ▸ bI_01 _
  · exact (formVal_eq w .gt) ▸ bI_01 _
  · exact (formVal_eq w .eq) ▸ bI_01 _

theorem mem_getD {l : List ℕ} {c : ℕ} (h : c ∈ l) : ∃ i < l.length, l.getD i 0 = c := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]⟩

theorem len_form : Q4.colForm.length = 9 := rfl
theorem len_name : Q4.colName.length = 14 := rfl
theorem len_number : Q4.colNumber.length = 14 := rfl
theorem len_found : Q4.colFound.length = 14 := rfl
theorem len_minus : Q4.colMinus.length = 14 := rfl
theorem len_bit : Q4.colBit.length = 14 := rfl
theorem len_bit_s : ∀ s < 14, (Q4.colBit.getD s []).length = 36 := by decide
theorem len_v1 : Q4.colV1.length = 36 := rfl
theorem len_v2 : Q4.colV2.length = 36 := rfl
theorem len_db : Q4.colDB.length = 22 := rfl
theorem len_dv : Q4.colDV.length = 36 := rfl

/-- every interface code after layer 9 is 0 or 1 -/
theorem bits01 (c : ℕ) (hc : c ∈ ifaceCols) : Mrow w 9 c = 0 ∨ Mrow w 9 c = 1 := by
  unfold ifaceCols at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · subst h; rw [show Q4.colWF = cWF from rfl, mrow9_wf, ws_eq]; exact bI_01 _
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_form] at hi
    rw [mrow_some w (role9_form ⟨i, hi⟩)]
    exact formVal_01 i hi
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_name] at hi
    rw [mrow_some w (role9_name ⟨i, hi⟩)]
    exact nameM_01 i
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_number] at hi
    by_cases h0 : i = 0
    · subst h0; rw [mrow_none w role9_number0]; simp
    · rw [mrow_some w (role9_number ⟨i, hi⟩ (by simp; omega))]
      simp only [roleVal]
      rw [numberF_eq w i (by omega) (by omega)]
      exact bI_01 _
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_found] at hi
    rw [mrow_none w (role9_found ⟨i, hi⟩)]
    simp
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    simp only [List.length_drop, len_minus] at hi
    have e : (Q4.colMinus.drop 2).getD i 0 = Q4.colMinus.getD (i + 2) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
    rw [e, mrow_some w (role9_minus ⟨i + 2, by omega⟩ (by simp))]
    simp only [roleVal]
    rw [minusS_eq w (i + 2) (by omega) (by omega)]
    exact bI_01 _
  · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 h
    obtain ⟨s, hs, hsl⟩ := List.mem_iff_getElem.1 hl
    rw [len_bit] at hs
    have hl' : l = Q4.colBit.getD s [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_bit]; exact hs)]
      exact hsl.symm
    subst hl'
    obtain ⟨i, hi, rfl⟩ := mem_getD hcl
    rw [len_bit_s s hs] at hi
    by_cases h0 : s = 0
    · subst h0; rw [mrow_none w (role9_bit0 ⟨i, hi⟩)]; simp
    · rw [mrow_some w (role9_bit ⟨s, hs⟩ (by simp; omega) ⟨i, hi⟩)]
      simp only [roleVal]
      rw [valF_eq w s _ _ (by omega) (by omega)]
      exact bI_01 _
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_v1] at hi
    rw [mrow_some w (role9_v1 ⟨i, hi⟩)]
    simp only [roleVal, show ¬ (9 ≤ 3) by norm_num, if_false]
    rw [v1L4_eq]
    exact bI_01 _
  · obtain ⟨i, hi, rfl⟩ := mem_getD h
    rw [len_v2] at hi
    rw [mrow_some w (role9_v2 ⟨i, hi⟩)]
    simp only [roleVal, show ¬ (9 ≤ 5) by norm_num, if_false]
    rw [v2L6_eq]
    exact bI_01 _

theorem scM_01 (s b : ℕ) : scM w s b = -1 ∨ scM w s b = 0 ∨ scM w s b = 1 := by
  unfold scM
  cases nameOfM w s with
  | none => simp
  | some n =>
    dsimp only
    split_ifs <;> simp

theorem dbM_01 (b : ℕ) : dbM w b = 0 ∨ dbM w b = 1 := by
  unfold dbM
  have h1 := scM_01 (w := w) 0 b
  rw [df_eq]
  have h2 := bI_01 (dfP w)
  have h3 : scM w 0 b + bI (dfP w) ≤ 2 := by omega
  rw [andOut_bI h3]
  exact bI_01 _

/-- **the codes of a line the interface does not hold**, given the WF clause -/
theorem malOK_of
    (hwf : Mrow w 9 cWF = 0 ∨ Mrow w 9 (cName 0) = 0 ∨
      ∃ s : Fin 14, 1 ≤ s.val ∧ Mrow w 9 (cHas s) ≠ 0 ∧ Mrow w 9 (cName s) = 0) :
    MalOK (Mrow w 9) := by
  refine ⟨bits01, fun s hs => ?_, fun s => mrow9_found w s, fun s j k hn => ?_, fun s hs hn => ?_, hwf, fun s => ?_, ?_⟩
  · rw [mrow9_has w s hs, hasF_eq w s.val hs (by omega)]; exact bI_01 _
  · rw [mrow9_bit]
    split_ifs with h0
    · rfl
    · rw [mrow9_name] at hn
      obtain ⟨n, hn'⟩ := nameM_ne hn
      obtain ⟨p, hp, hd, hw⟩ := nameOf_some_pos (by omega) (by omega) hn'
      rw [valF_eq w s.val j.val k.val (by omega) (by omega), bI_neg]
      rintro ⟨e, he, _, hd', hdg, _⟩
      have := dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 hp).1 hd' hd
      subst this
      have := hdg e (mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [hw] at this; simp [Sym.isDig] at this
  · rw [mrow9_name] at hn
    obtain ⟨n, hn'⟩ := nameM_ne hn
    obtain ⟨p, hp, hd, hw⟩ := nameOf_some_pos hs (by omega) hn'
    rw [mrow9_has w s hs, hasF_eq w s.val hs (by omega), bI_pos ⟨p, hp, hd, by rw [hw]; rfl⟩]
    simp
  · rw [mrow9_name]
    cases hn : nameOfM w s.val with
    | none =>
      left
      refine ⟨by simp [nameM, hn, bI], fun b => ?_⟩
      rw [mrow9_code]; simp [scM, hn]
    | some n =>
      right
      refine ⟨by simp [nameM, hn, bI], n, fun b => ?_⟩
      rw [mrow9_code]; simp [scM, hn, codeBitN, codeBit]
  · intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with (h | h) | h
    · subst h
      rw [show Q4.colDF = cDF from rfl, mrow9_df, df_eq]
      rcases bI_01 (dfP w) with h0 | h1
      · left; rw [h0]; rfl
      · right; rw [h1]; rfl
    · obtain ⟨i, hi, rfl⟩ := mem_getD h
      rw [len_db] at hi
      rw [mrow_some w (role9_db ⟨i, hi⟩)]
      simp only [roleVal]
      rcases dbM_01 (w := w) i with h0 | h1
      · left; rw [h0]; rfl
      · right; rw [h1]; rfl
    · obtain ⟨i, hi, rfl⟩ := mem_getD h
      rw [len_dv] at hi
      rw [mrow_some w (role9_dv ⟨i, hi⟩)]
      simp only [roleVal]
      rw [dvL4_eq]
      rcases bI_01 (v1L3P w (i / 4) (i % 4) ∧ dfP w) with h0 | h1
      · left; rw [h0]; rfl
      · right; rw [h1]; rfl

end TM.Parse.Sem
