/-
TM.Parse.Sem.MH8: the model of the slot layers 8 and 9 as token forms (lemma P, part P5 (b)).  The name units of slot s fire
when the slot's flag is 1 and the token at its selected place is their token (`F`, TM.Parse.IntModel.firedS); over the 474
tokens t of the slot's kind (plain for slot 0, spaced otherwise) the sum of [F s t] is name.s (`tf_name`) and the sum of
the signed code bits [F s t] is the slot code (`tf_sc`).  `mrole8_eval`, `mrole9_eval`: every role after layer 8 (9) is its
expression over the roles after layer 7 (8) plus its token form, in the form of TM.Parse.Sem.DM3.dataStepH_of_tries.
-/
import TM.Parse.Sem.DM3
import TM.Parse.Sem.SelMatch
import TM.Parse.Sem.LineAt

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse TM.Parse.Sem

theorem sum_ind_nodup' (f : ℕ → ℚ) (x : ℕ) : ∀ S : List ℕ, S.Nodup →
    (S.map fun t => f t * (if x = t then 1 else 0)).sum = if x ∈ S then f x else 0
  | [], _ => by simp
  | a :: S, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.sum_cons, sum_ind_nodup' f x S hn.2]
    by_cases hx : x = a
    · subst hx
      simp [hn.1]
    · simp [hx]

/-! ### The tokens of the slots -/

/-- the tokens of the names of slot s: the plain forms for slot 0, the spaced forms otherwise -/
def idsOf (s : ℕ) : List ℕ := if s = 0 then Q4.nameIds.map Prod.fst else Q4.nameIds.map Prod.snd

/-- bit b of the code words of the 474 names -/
def scBits (b : ℕ) : List Bool := Q4.nameCode.map fun cw => cw.getD b false

/-- the token form of name.s -/
def mtokN (s : ℕ) : TF := (idsOf s).map fun t => ((1 : ℚ), s, t)

/-- the token form of the slot code bit b of slot s -/
def mtokC (s b : ℕ) : TF := (List.zip (idsOf s) (scBits b)).map fun x => ((if x.2 then 1 else -1 : ℚ), s, x.1)

theorem plain_nodup : (Q4.nameIds.map Prod.fst).Nodup := by decide +kernel
theorem spaced_nodup : (Q4.nameIds.map Prod.snd).Nodup := by decide +kernel
theorem nameCode_length : Q4.nameCode.length = 474 := by decide +kernel

theorem idsOf_nodup (s : ℕ) : (idsOf s).Nodup := by
  unfold idsOf; split_ifs
  · exact plain_nodup
  · exact spaced_nodup

theorem idsOf_length (s : ℕ) : (idsOf s).length = 474 := by
  unfold idsOf; split_ifs <;> simp [nameIds_length]

theorem scBits_length (b : ℕ) : (scBits b).length = 474 := by
  unfold scBits
  rw [List.length_map, nameCode_length]

theorem scBits_get (b i : ℕ) (hi : i < 474) :
    (scBits b)[i]'(by rw [scBits_length]; exact hi) = codeBitN ⟨i, hi⟩ b := by
  have hl2 : i < Q4.nameCode.length := by rw [nameCode_length]; exact hi
  have e : Q4.nameCode.getD i [] = Q4.nameCode[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl2, Option.getD_some]
  simp only [scBits, codeBitN, List.getElem_map, e]

/-- the name that the units of slot s read in the token x -/
def tokName (s x : ℕ) : Option (Fin 474) :=
  match tokSym x with
  | .pn n => if s = 0 then some n else none
  | .sn n => if s = 0 then none else some n
  | _ => none

theorem idsOf_get (s n : ℕ) (hn : n < 474) :
    (idsOf s)[n]'(by rw [idsOf_length]; exact hn) = if s = 0 then plainId n else spacedId n := by
  have hl : n < Q4.nameIds.length := by rw [nameIds_length]; exact hn
  unfold idsOf plainId spacedId
  split_ifs <;> simp [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem tokSym_idsOf (s n : ℕ) (hn : n < 474) :
    tokSym ((idsOf s)[n]'(by rw [idsOf_length]; exact hn)) = if s = 0 then .pn ⟨n, hn⟩ else .sn ⟨n, hn⟩ := by
  rw [idsOf_get s n hn]
  split_ifs
  · exact tokSym_plain ⟨n, hn⟩
  · exact tokSym_spaced ⟨n, hn⟩

/-- the name read in the token x is name n exactly when x is the token of name n of the slot's kind -/
theorem tokName_some (s x : ℕ) (n : Fin 474) :
    tokName s x = some n ↔ x = (idsOf s)[n.val]'(by rw [idsOf_length]; exact n.isLt) := by
  constructor
  · intro h
    unfold tokName at h
    rcases tokSym_cases x with hb | ho | hx
    · rw [hb] at h; simp at h
    · rw [ho] at h; simp at h
    · rw [idsOf_get s n.val n.isLt]
      cases ht : tokSym x with
      | pn m =>
        rw [ht] at h hx
        by_cases h0 : s = 0
        · simp only [h0, if_true, Option.some.injEq] at h
          subst h
          rw [if_pos h0, hx]
          rfl
        · simp [h0] at h
      | sn m =>
        rw [ht] at h hx
        by_cases h0 : s = 0
        · simp [h0] at h
        · simp only [h0, if_false, Option.some.injEq] at h
          subst h
          rw [if_neg h0, hx]
          rfl
      | _ => rw [ht] at h; simp at h
  · intro h
    subst h
    unfold tokName
    rw [tokSym_idsOf s n.val n.isLt]
    by_cases h0 : s = 0 <;> simp [h0]

theorem tokName_none (s x : ℕ) : tokName s x = none ↔ x ∉ idsOf s := by
  constructor
  · intro h hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hx
    rw [idsOf_length] at hi
    have := (tokName_some s x ⟨i, hi⟩).2 he.symm
    rw [h] at this
    simp at this
  · intro h
    cases ht : tokName s x with
    | none => rfl
    | some n =>
      exfalso
      apply h
      rw [(tokName_some s x n).1 ht]
      exact List.getElem_mem _

/-! ### Sums over the tokens -/

theorem sum_zip_at : ∀ (ids : List ℕ) (vs : List ℚ), ids.Nodup → ∀ n (hn : n < ids.length) (hv : n < vs.length),
    ((List.zip ids vs).map fun e => e.2 * (if ids[n] = e.1 then 1 else 0)).sum = vs[n]
  | [], _, _, n, hn, _ => by simp at hn
  | _ :: _, [], _, n, _, hv => by simp at hv
  | a :: ids, v :: vs, hnd, n, hn, hv => by
    rw [List.nodup_cons] at hnd
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons]
    cases n with
    | zero =>
      simp only [List.getElem_cons_zero, if_true, mul_one]
      have h0 : ((List.zip ids vs).map fun e => e.2 * (if a = e.1 then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨e, he, rfl⟩ := hy
        have hmem := (List.of_mem_zip he).1
        have : a ≠ e.1 := fun h => hnd.1 (h ▸ hmem)
        simp [this]
      rw [h0, add_zero]
    | succ k =>
      simp only [List.getElem_cons_succ]
      have hne : ids[k]'(by simp at hn; omega) ≠ a := fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp only [hne, if_false, mul_zero, zero_add]
      exact sum_zip_at ids vs hnd.2 k (by simp at hn; omega) (by simp at hv; omega)

theorem sum_zip_not (ids : List ℕ) (vs : List ℚ) (x : ℕ) (hx : x ∉ ids) :
    ((List.zip ids vs).map fun e => e.2 * (if x = e.1 then 1 else 0)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨e, he, rfl⟩ := hy
  have hmem := (List.of_mem_zip he).1
  have : x ≠ e.1 := fun h => hx (h ▸ hmem)
  simp [this]

/-! ### The name units fire as the model reads the names -/

variable (win : ℕ → ℕ)

/-- the firing of the name units of layer l + 1 on the model's row after layer l -/
def Fsl (l : ℕ) (s t : ℕ) : Bool :=
  flag (Mrow (symWin win) l) s == 1 && win (selPlace (Mrow (symWin win) l) s) == t

theorem Fsl_eq (l s t : ℕ) (hs : s < 14) (hl : l = 7 ∨ (l = 8 ∧ 7 ≤ s)) :
    Fsl win l s t = (decide (flagM (symWin win) s = 1) && win (selM (symWin win) s) == t) := by
  obtain ⟨h1, h2⟩ := flag_selPlace_eq (symWin win) (Mrow (symWin win) l) l s hs hl (fun c _ => rfl)
  unfold Fsl
  rw [h1, h2]
  rfl

theorem nameOf_tok (s : ℕ) :
    nameOfM (symWin win) s = if flagM (symWin win) s = 1 then tokName s (win (selM (symWin win) s)) else none := rfl

/-- **name.s is the sum of the firing of its name units** -/
theorem tf_name (l s : ℕ) (hs : s < 14) (hl : l = 7 ∨ (l = 8 ∧ 7 ≤ s)) :
    TF.eval (Fsl win l) (mtokN s) = (nameM (symWin win) s : ℚ) := by
  unfold TF.eval mtokN
  rw [List.map_map]
  have hF : ∀ t, Fsl win l s t = (decide (flagM (symWin win) s = 1) && win (selM (symWin win) s) == t) :=
    fun t => Fsl_eq win l s t hs hl
  unfold nameM
  rw [nameOf_tok]
  by_cases hf : flagM (symWin win) s = 1
  · simp only [Function.comp_def, hF, hf, decide_true, Bool.true_and, beq_iff_eq, if_true]
    have h := sum_ind_nodup' (fun _ => (1 : ℚ)) (win (selM (symWin win) s)) (idsOf s) (idsOf_nodup s)
    simp only [one_mul] at h ⊢
    rw [h]
    by_cases hm : win (selM (symWin win) s) ∈ idsOf s
    · rw [if_pos hm]
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
      rw [idsOf_length] at hi
      rw [(tokName_some s _ ⟨i, hi⟩).2 he.symm]
      simp [bI]
    · rw [if_neg hm, (tokName_none s _).2 hm]
      simp [bI]
  · simp only [Function.comp_def, hF, hf, decide_false, Bool.false_and, if_false]
    simp [bI]

/-- **the slot code bit b of slot s is the sum of the signed code bits of the firing name units** -/
theorem tf_sc (l s b : ℕ) (hs : s < 14) (hl : l = 7 ∨ (l = 8 ∧ 7 ≤ s)) :
    TF.eval (Fsl win l) (mtokC s b) = (scM (symWin win) s b : ℚ) := by
  unfold TF.eval mtokC
  rw [List.map_map]
  have hF : ∀ t, Fsl win l s t = (decide (flagM (symWin win) s = 1) && win (selM (symWin win) s) == t) :=
    fun t => Fsl_eq win l s t hs hl
  unfold scM
  rw [nameOf_tok]
  by_cases hf : flagM (symWin win) s = 1
  · simp only [Function.comp_def, hF, hf, decide_true, Bool.true_and, beq_iff_eq, if_true]
    have e1 : ((List.zip (idsOf s) (scBits b)).map fun x =>
        (if x.2 = true then (1 : ℚ) else -1) * (if win (selM (symWin win) s) = x.1 then 1 else 0)) =
        ((List.zip (idsOf s) ((scBits b).map fun bit => if bit = true then (1 : ℚ) else -1)).map fun e =>
          e.2 * (if win (selM (symWin win) s) = e.1 then 1 else 0)) := by
      rw [List.zip_map_right, List.map_map]
      rfl
    rw [e1]
    by_cases hm : win (selM (symWin win) s) ∈ idsOf s
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
      have hi' : i < 474 := by rw [idsOf_length] at hi; exact hi
      rw [(tokName_some s _ ⟨i, hi'⟩).2 he.symm, ← he]
      have hiv : i < ((scBits b).map fun bit => if bit = true then (1 : ℚ) else -1).length := by
        rw [List.length_map, scBits_length]; exact hi'
      rw [sum_zip_at (idsOf s) _ (idsOf_nodup s) i hi hiv, List.getElem_map, scBits_get b i hi']
      dsimp only
      split_ifs <;> simp
    · rw [sum_zip_not _ _ _ hm, (tokName_none s _).2 hm]
      simp
  · simp only [Function.comp_def, hF, hf, decide_false, Bool.false_and, if_false]
    simp

end TM.Parse.Sem.MM
