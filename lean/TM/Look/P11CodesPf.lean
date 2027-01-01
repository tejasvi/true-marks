/-
TM.Look.P11CodesPf: the proofs of `CodeWeight` and `CodeDist` (TM.Look.P11Codes). The kernel checks three facts of the list of
code words: there are 474 words; every word has length 22 and weight 11; any two words at different places differ in at least
8 places, counted on the two lists side by side. Two counting lemmas carry these counts to the statements' counts over Fin 22.
-/
import TM.Look.P11Codes

set_option maxRecDepth 100000

namespace TM.Look

namespace Codes

/-- the places among the first k+1 that meet p: the first place, then the others -/
theorem card_filter_succ {k : ℕ} (p : Fin (k + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (if p 0 then 1 else 0) + (Finset.univ.filter fun i : Fin k => p i.succ).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

/-- the places where a list of k booleans holds true -/
theorem card_true : ∀ (k : ℕ) (c : List Bool), c.length = k →
    (Finset.univ.filter fun b : Fin k => c.getD b.val false = true).card = c.count true
  | 0, c, h => by
    rw [List.eq_nil_of_length_eq_zero h]
    simp
  | k + 1, [], h => by simp at h
  | k + 1, x :: xs, h => by
    have h' : xs.length = k := by simpa using h
    rw [card_filter_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [card_true k xs h', List.count_cons]
    cases x <;> simp <;> omega

/-- the places where two lists of k booleans differ -/
theorem card_ne : ∀ (k : ℕ) (c c' : List Bool), c.length = k → c'.length = k →
    (Finset.univ.filter fun b : Fin k => c.getD b.val false ≠ c'.getD b.val false).card =
      (List.zipWith (· != ·) c c').count true
  | 0, c, c', h, h' => by
    rw [List.eq_nil_of_length_eq_zero h, List.eq_nil_of_length_eq_zero h']
    simp
  | k + 1, [], _, h, _ => by simp at h
  | k + 1, _ :: _, [], _, h' => by simp at h'
  | k + 1, x :: xs, y :: ys, h, h' => by
    have h1 : xs.length = k := by simpa using h
    have h2 : ys.length = k := by simpa using h'
    rw [card_filter_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [card_ne k xs ys h1 h2, List.zipWith_cons_cons, List.count_cons]
    cases x <;> cases y <;> simp <;> omega

/-- the words after a word differ from it in at least 8 places -/
def tailOK (c : List Bool) (cs : List (List Bool)) : Bool :=
  cs.all (fun c' => decide (8 ≤ (List.zipWith (· != ·) c c').count true))

/-- block k of the pairwise check: the words 10 k .. 10 k + 9 against every later word -/
def blockOK (k : ℕ) : Bool :=
  (List.range' (10 * k) 10).all (fun i => tailOK (Q4.nameCode.getD i []) (Q4.nameCode.drop (i + 1)))

theorem len_chk : Q4.nameCode.length = 474 := by decide +kernel

theorem words_chk : Q4.nameCode.all (fun c => c.length == 22 && c.count true == 11) = true := by decide +kernel

theorem blk_0 : blockOK 0 = true := by decide +kernel
theorem blk_1 : blockOK 1 = true := by decide +kernel
theorem blk_2 : blockOK 2 = true := by decide +kernel
theorem blk_3 : blockOK 3 = true := by decide +kernel
theorem blk_4 : blockOK 4 = true := by decide +kernel
theorem blk_5 : blockOK 5 = true := by decide +kernel
theorem blk_6 : blockOK 6 = true := by decide +kernel
theorem blk_7 : blockOK 7 = true := by decide +kernel
theorem blk_8 : blockOK 8 = true := by decide +kernel
theorem blk_9 : blockOK 9 = true := by decide +kernel
theorem blk_10 : blockOK 10 = true := by decide +kernel
theorem blk_11 : blockOK 11 = true := by decide +kernel
theorem blk_12 : blockOK 12 = true := by decide +kernel
theorem blk_13 : blockOK 13 = true := by decide +kernel
theorem blk_14 : blockOK 14 = true := by decide +kernel
theorem blk_15 : blockOK 15 = true := by decide +kernel
theorem blk_16 : blockOK 16 = true := by decide +kernel
theorem blk_17 : blockOK 17 = true := by decide +kernel
theorem blk_18 : blockOK 18 = true := by decide +kernel
theorem blk_19 : blockOK 19 = true := by decide +kernel
theorem blk_20 : blockOK 20 = true := by decide +kernel
theorem blk_21 : blockOK 21 = true := by decide +kernel
theorem blk_22 : blockOK 22 = true := by decide +kernel
theorem blk_23 : blockOK 23 = true := by decide +kernel
theorem blk_24 : blockOK 24 = true := by decide +kernel
theorem blk_25 : blockOK 25 = true := by decide +kernel
theorem blk_26 : blockOK 26 = true := by decide +kernel
theorem blk_27 : blockOK 27 = true := by decide +kernel
theorem blk_28 : blockOK 28 = true := by decide +kernel
theorem blk_29 : blockOK 29 = true := by decide +kernel
theorem blk_30 : blockOK 30 = true := by decide +kernel
theorem blk_31 : blockOK 31 = true := by decide +kernel
theorem blk_32 : blockOK 32 = true := by decide +kernel
theorem blk_33 : blockOK 33 = true := by decide +kernel
theorem blk_34 : blockOK 34 = true := by decide +kernel
theorem blk_35 : blockOK 35 = true := by decide +kernel
theorem blk_36 : blockOK 36 = true := by decide +kernel
theorem blk_37 : blockOK 37 = true := by decide +kernel
theorem blk_38 : blockOK 38 = true := by decide +kernel
theorem blk_39 : blockOK 39 = true := by decide +kernel
theorem blk_40 : blockOK 40 = true := by decide +kernel
theorem blk_41 : blockOK 41 = true := by decide +kernel
theorem blk_42 : blockOK 42 = true := by decide +kernel
theorem blk_43 : blockOK 43 = true := by decide +kernel
theorem blk_44 : blockOK 44 = true := by decide +kernel
theorem blk_45 : blockOK 45 = true := by decide +kernel
theorem blk_46 : blockOK 46 = true := by decide +kernel
theorem blk_47 : blockOK 47 = true := by decide +kernel

theorem blocks (k : ℕ) (hk : k < 48) : blockOK k = true := by
  interval_cases k
  · exact blk_0
  · exact blk_1
  · exact blk_2
  · exact blk_3
  · exact blk_4
  · exact blk_5
  · exact blk_6
  · exact blk_7
  · exact blk_8
  · exact blk_9
  · exact blk_10
  · exact blk_11
  · exact blk_12
  · exact blk_13
  · exact blk_14
  · exact blk_15
  · exact blk_16
  · exact blk_17
  · exact blk_18
  · exact blk_19
  · exact blk_20
  · exact blk_21
  · exact blk_22
  · exact blk_23
  · exact blk_24
  · exact blk_25
  · exact blk_26
  · exact blk_27
  · exact blk_28
  · exact blk_29
  · exact blk_30
  · exact blk_31
  · exact blk_32
  · exact blk_33
  · exact blk_34
  · exact blk_35
  · exact blk_36
  · exact blk_37
  · exact blk_38
  · exact blk_39
  · exact blk_40
  · exact blk_41
  · exact blk_42
  · exact blk_43
  · exact blk_44
  · exact blk_45
  · exact blk_46
  · exact blk_47

theorem getD_eq (i : ℕ) (hi : i < Q4.nameCode.length) : Q4.nameCode.getD i [] = Q4.nameCode[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- any two words at different places differ in at least 8 places -/
theorem pairs_all : Q4.nameCode.Pairwise (fun c c' => 8 ≤ (List.zipWith (· != ·) c c').count true) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hl : Q4.nameCode.length = 474 := len_chk
  have hb := blocks (i / 10) (by omega)
  unfold blockOK at hb
  rw [List.all_eq_true] at hb
  have ht := hb i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  unfold tailOK at ht
  rw [List.all_eq_true] at ht
  have h1 : (Q4.nameCode.drop (i + 1))[j - (i + 1)]? = some Q4.nameCode[j] := by
    rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, List.getElem?_eq_getElem hj]
  have h2 := ht _ (List.mem_of_getElem? h1)
  rw [decide_eq_true_eq, getD_eq i hi] at h2
  exact h2

theorem getD_word (n : Nm) : Q4.nameCode.getD n.val [] = Q4.nameCode[n.val]'(by rw [len_chk]; exact n.isLt) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_chk]; exact n.isLt)]
  rfl

theorem word_mem (n : Nm) : Q4.nameCode.getD n.val [] ∈ Q4.nameCode := by
  rw [getD_word n]
  exact List.getElem_mem _

theorem word_facts {c : List Bool} (hc : c ∈ Q4.nameCode) : c.length = 22 ∧ c.count true = 11 := by
  have h := List.all_eq_true.mp words_chk c hc
  simpa using h

end Codes

open Codes in
/-- **every code word has weight 11** -/
theorem codeWeight : CodeWeight := by
  intro n
  have hw := word_facts (word_mem n)
  have h := card_true 22 (Q4.nameCode.getD n.val []) hw.1
  rw [hw.2] at h
  exact h

open Codes in
/-- **two different names are at code distance at least 8** -/
theorem codeDist : CodeDist := by
  have key : ∀ i j : Nm, i.val < j.val →
      8 ≤ (Finset.univ.filter fun b : Fin 22 => codeBitN i b.val ≠ codeBitN j b.val).card := by
    intro i j hij
    have hi : i.val < Q4.nameCode.length := by rw [len_chk]; exact i.isLt
    have hj : j.val < Q4.nameCode.length := by rw [len_chk]; exact j.isLt
    have hp := List.pairwise_iff_getElem.mp pairs_all i.val j.val hi hj hij
    have h := card_ne 22 (Q4.nameCode.getD i.val []) (Q4.nameCode.getD j.val [])
      (word_facts (word_mem i)).1 (word_facts (word_mem j)).1
    rw [getD_word i, getD_word j] at h
    show 8 ≤ (Finset.univ.filter fun b : Fin 22 =>
      (Q4.nameCode.getD i.val []).getD b.val false ≠ (Q4.nameCode.getD j.val []).getD b.val false).card
    rw [getD_word i, getD_word j, h]
    exact hp
  intro n n' hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact key n n' h
  · have hk := key n' n h
    have he : (Finset.univ.filter fun b : Fin 22 => codeBitN n' b.val ≠ codeBitN n b.val) =
        (Finset.univ.filter fun b : Fin 22 => codeBitN n b.val ≠ codeBitN n' b.val) := by
      apply Finset.filter_congr
      intro b _
      exact ne_comm
    rw [he] at hk
    exact hk

end TM.Look
