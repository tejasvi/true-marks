/-
TM.Parse.Sem.Enc1: from what the window shows to the codes of the line (lemma P, part P5).  `Sem w L` collects, in the terms of
the layer predicates, what a window that shows the held line L gives: the form, the line start with the plain name, each
operand slot's place and symbol, the minus flags, V1, V2, DF and DV.  `rowOK_of_sem`: then the model's row after layer 9 holds
the codes of L (`RowOK L (Mrow w 9)`).
-/
import TM.Parse.Sem.Enc0

namespace TM.Parse.Sem

open Finset TM TM.System1 TM.Parse

variable (w : ℕ → Sym)

/-! ## The forms -/

/-- the predicate of a form -/
def formOf : Form → Prop
  | .given => formNEx w 1
  | .product => fProductP w
  | .exact => fExactP w
  | .quot => fQuotP w
  | .rem => fRemP w
  | .sum => fSumP w
  | .lt => fLtP w
  | .gt => fGtP w
  | .eq => form3P w 1

instance (f : Form) : Decidable (formOf w f) := by cases f <;> unfold formOf <;> infer_instance

theorem formVal_eq (f : Form) : formVal w f.idx = bI (formOf w f) := by
  cases f
  · exact (fGiven_eq w).trans (bI_congr Iff.rfl)
  · exact (fProduct_eq w).trans (bI_congr Iff.rfl)
  · exact (fExact_eq w).trans (bI_congr Iff.rfl)
  · exact (fQuot_eq w).trans (bI_congr Iff.rfl)
  · exact (fRem_eq w).trans (bI_congr Iff.rfl)
  · exact (fSum_eq w).trans (bI_congr Iff.rfl)
  · exact (fLt_eq w).trans (bI_congr Iff.rfl)
  · exact (fGt_eq w).trans (bI_congr Iff.rfl)
  · exact (fEq_eq w).trans (bI_congr Iff.rfl)

theorem formVal_nonneg (f : Form) : 0 ≤ formVal w f.idx := by rw [formVal_eq]; exact bI_nonneg _

theorem formVal_sum : formVal w Form.given.idx + formVal w Form.product.idx + formVal w Form.exact.idx +
    formVal w Form.quot.idx + formVal w Form.rem.idx + formVal w Form.sum.idx + formVal w Form.lt.idx +
    formVal w Form.gt.idx + formVal w Form.eq.idx ≤ 1 := by
  have h := forms_eq w
  unfold forms at h
  have h1 := bI_le_one (formsP w)
  show fGiven w + fProduct w + fExact w + fQuot w + fRem w + fSum w + fLt w + fGt w + fEq w ≤ 1
  omega

theorem formVal_excl (f0 f : Form) (hne : f0 ≠ f) : formVal w f0.idx + formVal w f.idx ≤ 1 := by
  have hs := formVal_sum w
  have n0 := formVal_nonneg w .given
  have n1 := formVal_nonneg w .product
  have n2 := formVal_nonneg w .exact
  have n3 := formVal_nonneg w .quot
  have n4 := formVal_nonneg w .rem
  have n5 := formVal_nonneg w .sum
  have n6 := formVal_nonneg w .lt
  have n7 := formVal_nonneg w .gt
  have n8 := formVal_nonneg w .eq
  cases f0 <;> cases f <;> first | exact absurd rfl hne | omega

theorem formVal_of {f0 : Form} (h : formOf w f0) (f : Form) : formVal w f.idx = b2i (decide (f0 = f)) := by
  by_cases hf : f0 = f
  · subst hf
    rw [formVal_eq, bI_pos h]
    simp [b2i]
  · have h1 : formVal w f0.idx = 1 := by rw [formVal_eq]; exact bI_pos h
    have h2 := formVal_excl w f0 f hf
    have h3 := formVal_nonneg w f
    rw [show b2i (decide (f0 = f)) = 0 by simp [b2i, hf]]
    omega

/-! ## The selected places -/

theorem selM_of (s p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ 32) (h1 : selVal w s p = 1)
    (h0 : ∀ q, 1 ≤ q → q < p → selVal w s q ≠ 1) : selM w s = p := by
  unfold selM selVals
  have e : ((List.range 32).map fun i => selVal w s (i + 1)).findIdx? (fun v => v == 1) = some (p - 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp; omega, ?_, ?_⟩
    · simp only [List.getElem_map, List.getElem_range, show p - 1 + 1 = p by omega, h1, beq_self_eq_true]
    · intro j hj
      simp only [List.getElem_map, List.getElem_range, beq_iff_eq]
      exact h0 (j + 1) (by omega) (by omega)
  rw [e]
  simp only [Option.map_some, Option.getD_some]
  omega

theorem selM_zero {k : ℕ} (hk : k ∈ Icc 1 31) (hs : isStart w k) : selM w 0 = k := by
  have hk' := mem_Icc.1 hk
  apply selM_of w 0 k hk'.1 (by omega)
  · simp only [selVal, if_true, if_pos hk'.2]
    rw [bk_eq, bI_pos hs]
  · intro q hq1 hq2
    simp only [selVal, if_true, if_pos (show q ≤ 31 by omega)]
    rw [bk_eq, bI_neg (fun h => by have := isStart_unique w h hs; omega)]
    simp

theorem selM_pos {s p : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 13) (hp : p ∈ Icc 1 31) (hd : dist6P w s p) : selM w s = p := by
  have hp' := mem_Icc.1 hp
  apply selM_of w s p hp'.1 (by omega)
  · simp only [selVal, if_neg (show s ≠ 0 by omega), if_pos hp'.2]
    rw [dist6_eq w s p hs1 hs hp'.1 hp'.2, bI_pos hd]
  · intro q hq1 hq2
    simp only [selVal, if_neg (show s ≠ 0 by omega), if_pos (show q ≤ 31 by omega)]
    rw [dist6_eq w s q hs1 hs hq1 (by omega), bI_neg (fun h => by have := dist6P_unique w hq1 hp'.1 h hd; omega)]
    simp

/-! ## What a window that shows a held line gives -/

/-- what slot s (s >= 1) of L looks like in the window -/
def SlotOK (L : Line Nm) (s : Fin 14) : Prop :=
  match lineSlot L s with
  | none => ¬ usedP w s.val
  | some (.name y) => ∃ p ∈ Icc 1 31, dist6P w s.val p ∧ w p = .sn y
  | some (.num v) => ∃ p ∈ Icc 1 31, dist6P w s.val p ∧ (w p).isDig = true ∧
      ∀ j b, valP w s.val j b ↔ (v / 10 ^ j % 10).testBit b = true

/-- **what a window that shows the held line L gives** -/
structure Sem (L : Line Nm) : Prop where
  ws : formsP w ∧ noBP w
  form : formOf w (lineForm L)
  start : ∃ k ∈ Icc 1 31, isStart w k ∧ w k = .pn (lineX L)
  slot : ∀ s : Fin 14, 1 ≤ s.val → SlotOK w L s
  minus : ∀ s : Fin 14, 2 ≤ s.val → (minusP w s.val ↔ lineMinus L s = true)
  v1 : ∀ j b, (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) ↔ (lineV1 L / 10 ^ j % 10).testBit b = true
  v2 : ∀ j b, ((digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) ∧ (fQuotP w ∨ fRemP w)) ↔
    (lineV2 L / 10 ^ j % 10).testBit b = true
  df : dfP w ↔ (lineDefines L).isSome = true
  dv : ∀ j b, (v1L3P w j b ∧ dfP w) ↔ ((lineDefines L).isSome = true ∧ (lineV1 L / 10 ^ j % 10).testBit b = true)

/-- the name in slot s of L -/
def slotNm (L : Line Nm) (s : Fin 14) : Option Nm := match lineSlot L s with | some (.name n) => some n | _ => none

theorem lineSlot_zero (L : Line Nm) : lineSlot L 0 = some (.name (lineX L)) := by simp [lineSlot]

theorem lineDefines_some {L : Line Nm} {nv : Nm × ℕ} (h : lineDefines L = some nv) : nv = (lineX L, lineV1 L) := by
  cases L <;> simp only [lineDefines, Option.some.injEq, reduceCtorEq] at h <;> exact h.symm

variable {w}

theorem nameOf_eq {L : Line Nm} (h : Sem w L) (s : Fin 14) : nameOfM w s.val = slotNm L s := by
  by_cases h0 : s.val = 0
  · have hs0 : s = 0 := Fin.ext h0
    subst hs0
    obtain ⟨k, hk, hst, hx⟩ := h.start
    have hf : flagM w 0 = 1 := by rw [flagM_zero, bI_pos ⟨k, hk, hst⟩]
    simp only [nameOfM, hf, if_true, selM_zero w hk hst, hx, Fin.val_zero]
    simp [slotNm, lineSlot_zero]
  · have hs1 : 1 ≤ s.val := by omega
    have hsl := h.slot s hs1
    unfold SlotOK at hsl
    unfold slotNm
    cases hls : lineSlot L s with
    | none =>
      rw [hls] at hsl
      have hf : flagM w s.val = 0 := by rw [flagM_pos w s.val hs1 s.isLt, bI_neg hsl]
      simp [nameOfM, hf]
    | some o =>
      rw [hls] at hsl
      cases o with
      | name y =>
        obtain ⟨p, hp, hd, hw⟩ := hsl
        have hf : flagM w s.val = 1 := by rw [flagM_pos w s.val hs1 s.isLt, bI_pos ⟨p, hp, hd⟩]
        simp [nameOfM, hf, selM_pos w hs1 (by omega) hp hd, hw, h0]
      | num v =>
        obtain ⟨p, hp, hd, hw, _⟩ := hsl
        have hf : flagM w s.val = 1 := by rw [flagM_pos w s.val hs1 s.isLt, bI_pos ⟨p, hp, hd⟩]
        simp only [nameOfM, hf, if_true, selM_pos w hs1 (by omega) hp hd]
        cases hwp : w p <;> simp_all [Sym.isDig]

theorem numP_of {L : Line Nm} (h : Sem w L) (s : Fin 14) (hs1 : 1 ≤ s.val) :
    numP w s.val ↔ slotIsNum L s = true := by
  have hsl := h.slot s hs1
  unfold SlotOK at hsl
  unfold slotIsNum numP
  cases hls : lineSlot L s with
  | none =>
    rw [hls] at hsl
    simp only [reduceCtorEq, iff_false]
    rintro ⟨e, he, hd, _⟩
    exact hsl ⟨e, he, hd⟩
  | some o =>
    rw [hls] at hsl
    cases o with
    | name y =>
      obtain ⟨p, hp, hd, hw⟩ := hsl
      simp only [reduceCtorEq, iff_false]
      rintro ⟨e, he, hd', hdig⟩
      have := dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 hp).1 hd' hd
      subst this
      rw [hw] at hdig; simp [Sym.isDig] at hdig
    | num v =>
      obtain ⟨p, hp, hd, hw, _⟩ := hsl
      simp only [iff_true]
      exact ⟨p, hp, hd, hw⟩

theorem hasP_of {L : Line Nm} (h : Sem w L) (s : Fin 14) (hs1 : 1 ≤ s.val) :
    hasP w s.val ↔ slotIsName L s = true := by
  have hsl := h.slot s hs1
  unfold SlotOK at hsl
  unfold slotIsName hasP
  cases hls : lineSlot L s with
  | none =>
    rw [hls] at hsl
    simp only [reduceCtorEq, iff_false]
    rintro ⟨e, he, hd, _⟩
    exact hsl ⟨e, he, hd⟩
  | some o =>
    rw [hls] at hsl
    cases o with
    | name y =>
      obtain ⟨p, hp, hd, hw⟩ := hsl
      simp only [iff_true]
      exact ⟨p, hp, hd, by rw [hw]; rfl⟩
    | num v =>
      obtain ⟨p, hp, hd, hw, _⟩ := hsl
      simp only [reduceCtorEq, iff_false]
      rintro ⟨e, he, hd', hsk⟩
      have := dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 hp).1 hd' hd
      subst this
      have : (w e).isSk = true := (Sym.isSk_iff _).2 (Or.inl hw)
      rw [hsk] at this; exact absurd this (by simp)

theorem valP_of {L : Line Nm} (h : Sem w L) (s : Fin 14) (hs1 : 1 ≤ s.val) (j : Fin 9) (k : Fin 4) :
    valP w s.val j.val k.val ↔ slotBit L s j k = true := by
  have hsl := h.slot s hs1
  unfold SlotOK at hsl
  unfold slotBit
  cases hls : lineSlot L s with
  | none =>
    rw [hls] at hsl
    simp only [reduceCtorEq, iff_false, Bool.false_eq_true]
    rintro ⟨e, he, _, hd, _⟩
    exact hsl ⟨e, he, hd⟩
  | some o =>
    rw [hls] at hsl
    cases o with
    | name y =>
      obtain ⟨p, hp, hd, hw⟩ := hsl
      have hb : bcd 0 j k = false := by simp [bcd]
      rw [hb]
      simp only [iff_false, Bool.false_eq_true]
      rintro ⟨e, he, _, hd', hdg, _⟩
      have := dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 hp).1 hd' hd
      subst this
      have := hdg e (mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [hw] at this; simp [Sym.isDig] at this
    | num v =>
      obtain ⟨p, hp, hd, hw, hv⟩ := hsl
      rw [hv]
      rfl

/-- **a window whose layer predicates are those of the held line L: the model's row after layer 9 holds its codes** -/
theorem rowOK_of_sem {L : Line Nm} (h : Sem w L) : RowOK L (Mrow w 9) := by
  refine ⟨?_, fun f => ?_, fun s => ?_, fun s => ?_, fun s => mrow9_found w s, fun s hs => ?_, fun s j k => ?_,
    fun j k => ?_, fun j k => ?_, fun s hs => ?_, fun s b => ?_, ?_, fun b => ?_, fun j k => ?_⟩
  · rw [mrow9_wf, ws_eq, bI_pos h.ws]
  · rw [mrow9_form, formVal_of w h.form f]
  · rw [mrow9_name]
    unfold nameM
    rw [nameOf_eq h s]
    unfold slotNm slotIsName
    cases lineSlot L s with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [mrow9_number]
    split_ifs with h0
    · have hs0 : s = 0 := Fin.ext h0
      subst hs0
      simp [slotIsNum, lineSlot_zero, b2i]
    · rw [numberF_eq w s.val (by omega) (by omega), b2i_eq_bI]
      exact bI_congr (numP_of h s (by omega))
  · rw [mrow9_minus w s hs, minusS_eq w s.val hs (by omega), b2i_eq_bI]
    exact bI_congr (h.minus s hs)
  · rw [mrow9_bit]
    split_ifs with h0
    · have hs0 : s = 0 := Fin.ext h0
      subst hs0
      simp [slotBit, lineSlot_zero, b2i, bcd]
    · rw [valF_eq w s.val j.val k.val (by omega) (by omega), b2i_eq_bI]
      exact bI_congr (valP_of h s (by omega) j k)
  · rw [mrow9_v1, v1L4_eq, b2i_eq_bI]
    exact bI_congr (h.v1 j.val k.val)
  · rw [mrow9_v2, v2L6_eq, b2i_eq_bI]
    exact bI_congr (h.v2 j.val k.val)
  · rw [mrow9_has w s hs, hasF_eq w s.val hs (by omega), b2i_eq_bI]
    exact bI_congr (hasP_of h s hs)
  · rw [mrow9_code]
    unfold scM
    rw [nameOf_eq h s]
    unfold slotNm slotCodeZ
    cases lineSlot L s with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [mrow9_df, df_eq, b2i_eq_bI]
    congr 1
    exact bI_congr h.df
  · rw [mrow9_db]
    congr 1
    unfold dbM
    have hsc : scM w 0 b.val = if codeBit (lineX L) b then 1 else -1 := by
      unfold scM
      rw [show (0 : ℕ) = (0 : Fin 14).val from rfl, nameOf_eq h 0]
      simp [slotNm, lineSlot_zero, codeBitN, codeBit]
    rw [hsc, df_eq]
    unfold defBit
    have hd := h.df
    cases hdef : lineDefines L with
    | none =>
      rw [hdef] at hd
      rw [bI_neg (fun h' => by have := hd.1 h'; simp at this)]
      split_ifs <;> simp [andOut, b2i]
    | some nv =>
      rw [hdef] at hd
      rw [bI_pos (hd.2 rfl)]
      obtain rfl := lineDefines_some hdef
      by_cases hc : codeBit (lineX L) b = true
      · simp [andOut, b2i, hc]
      · simp [andOut, b2i, hc]
  · rw [mrow9_dv, dvL4_eq, b2i_eq_bI]
    congr 1
    apply bI_congr
    rw [h.dv j.val k.val]
    unfold defVal
    cases hdef : lineDefines L with
    | none => simp
    | some nv =>
      obtain rfl := lineDefines_some hdef
      simp [bcd]

end TM.Parse.Sem
