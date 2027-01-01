/-
TM.Parse.Sem.OpForm9: a window that shows a valid operation line: the form flag of its kind, and the bits of V1 and V2
(lemma P, part P5).
-/
import TM.Parse.Sem.OpForm8

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

theorem later_two (h : parts.length = 2) : (parts.drop 1).map Prod.fst = [(parts[1]'(by omega)).1] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  simp

/-- the count of class i among one sign -/
theorem count_one (s : Sym) (i : ℕ) : [s].countP (fun x => decide (x.ndId = some i)) = if s.ndId = some i then 1 else 0 := by
  simp [List.countP_cons]

/-! ## The five kinds -/

theorem op_product (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (hp : parts.length = 2)
    (hsg : (parts[1]'(by omega)).1 = .ti) (v : ℕ) (hv : v < 10 ^ 9) (ht : tl = .eq :: valS v) : fProductP w := by
  have c : ∀ i, 1 ≤ i → cntN w i = (if i = 4 then 1 else 0) + (if i = 1 then 1 else 0) := by
    intro i hi
    rw [cntN_op ho hs i hi, later_two hp, count_one, hsg, ht, tail_id_one v i hi]
    by_cases h4 : i = 4
    · subst h4; simp [Sym.ndId, Sym.code]
    · simp [Sym.ndId, Sym.code, h4]; omega
  have hm := opmN_op ho hs
  rw [hp] at hm
  subst ht
  refine ⟨op_s0eq ho hs, ?_, ?_, op_e1 hs hv, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c 1 le_rfl, c 4 (by norm_num), c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num), hm] <;> decide

theorem op_exact (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (hp : parts.length = 2)
    (hsg : (parts[1]'(by omega)).1 = .dv) (v : ℕ) (hv : v < 10 ^ 9) (ht : tl = .eq :: valS v) : fExactP w := by
  have c : ∀ i, 1 ≤ i → cntN w i = (if i = 5 then 1 else 0) + (if i = 1 then 1 else 0) := by
    intro i hi
    rw [cntN_op ho hs i hi, later_two hp, count_one, hsg, ht, tail_id_one v i hi]
    by_cases h5 : i = 5
    · subst h5; simp [Sym.ndId, Sym.code]
    · simp [Sym.ndId, Sym.code, h5]; omega
  have hm := opmN_op ho hs
  rw [hp] at hm
  subst ht
  refine ⟨op_s0eq ho hs, ?_, ?_, op_e1 hs hv, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c 1 le_rfl, c 5 (by norm_num), c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num), hm] <;> decide

theorem op_quot (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (hp : parts.length = 2)
    (hsg : (parts[1]'(by omega)).1 = .fd) (q r : ℕ) (hq : q < 10 ^ 9) (hr : r < 10 ^ 9)
    (ht : tl = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r) : fQuotP w := by
  have c : ∀ i, 1 ≤ i → cntN w i = (if i = 6 then 1 else 0) + ((if i = 1 then 1 else 0) + (if i = 10 then 1 else 0)) := by
    intro i hi
    rw [cntN_op ho hs i hi, later_two hp, count_one, hsg, ht, tail_id_two q r i hi]
    by_cases h6 : i = 6
    · subst h6; simp [Sym.ndId, Sym.code]
    · simp [Sym.ndId, Sym.code, h6]; omega
  have hm := opmN_op ho hs
  rw [hp] at hm
  have hlen := ho.len
  subst ht
  refine ⟨op_s0eq ho hs, ?_, ?_, (op_e2 hs hq hr hlen).1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c 1 le_rfl, c 6 (by norm_num), c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num), hm] <;> decide

theorem op_rem (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (hp : parts.length = 2)
    (hsg : (parts[1]'(by omega)).1 = .mo) (q r : ℕ) (hq : q < 10 ^ 9) (hr : r < 10 ^ 9)
    (ht : tl = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r) : fRemP w := by
  have c : ∀ i, 1 ≤ i → cntN w i = (if i = 7 then 1 else 0) + ((if i = 1 then 1 else 0) + (if i = 10 then 1 else 0)) := by
    intro i hi
    rw [cntN_op ho hs i hi, later_two hp, count_one, hsg, ht, tail_id_two q r i hi]
    by_cases h7 : i = 7
    · subst h7; simp [Sym.ndId, Sym.code]
    · simp [Sym.ndId, Sym.code, h7]; omega
  have hm := opmN_op ho hs
  rw [hp] at hm
  have hlen := ho.len
  subst ht
  refine ⟨op_s0eq ho hs, ?_, ?_, (op_e2 hs hq hr hlen).1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [c 1 le_rfl, c 7 (by norm_num), c 8 (by norm_num), c 9 (by norm_num), c 10 (by norm_num), hm] <;> decide

theorem op_sum (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl))
    (hpm : ∀ i (h : i < parts.length), 1 ≤ i → parts[i].1 = .pl ∨ parts[i].1 = .mi) (v : ℕ) (hv : v < 10 ^ 9)
    (ht : tl = .eq :: valS v) : fSumP w := by
  have hz : ∀ i, 1 ≤ i → i ≠ 2 → i ≠ 3 →
      ((parts.drop 1).map Prod.fst).countP (fun s => decide (s.ndId = some i)) = 0 := by
    intro i hi h2 h3
    rw [List.countP_eq_zero]
    intro s hs'
    rw [List.mem_map] at hs'
    obtain ⟨pa, hpa, rfl⟩ := hs'
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hpa
    simp only [List.getElem_drop, List.length_drop] at he hj
    rw [← he]
    rcases hpm (1 + j) (by omega) (by omega) with h | h <;> rw [h] <;> simp [Sym.ndId, Sym.code] <;> omega
  have c : ∀ i, 1 ≤ i → i ≠ 2 → i ≠ 3 → cntN w i = if i = 1 then 1 else 0 := by
    intro i hi h2 h3
    rw [cntN_op ho hs i hi, hz i hi h2 h3, ht, tail_id_one v i hi]
    simp
  have hm := opmN_op ho hs
  have h2 := ho.two
  subst ht
  refine ⟨op_s0eq ho hs, ?_, ?_, op_e1 hs hv, ?_, ?_, ?_, ?_⟩
  · rw [c 1 le_rfl (by norm_num) (by norm_num)]; decide
  · omega
  · rw [c 1 le_rfl (by norm_num) (by norm_num)]; decide
  · rw [c 8 (by norm_num) (by norm_num) (by norm_num), c 9 (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [c 4 (by norm_num) (by norm_num) (by norm_num), c 5 (by norm_num) (by norm_num) (by norm_num),
      c 6 (by norm_num) (by norm_num) (by norm_num), c 7 (by norm_num) (by norm_num) (by norm_num)]; decide
  · rw [c 10 (by norm_num) (by norm_num) (by norm_num)]; decide

/-! ## V1 and V2 -/

theorem digs_tail1 (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) (j : ℕ) :
    digs w 1 (j + 1) ↔ j < (decS v).length := by
  obtain ⟨hd, hsp, _⟩ := tail1_facts hs
  constructor
  · intro h
    by_contra hc
    have := h ((decS v).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hsp] at this; simp [Sym.isDig] at this
  · intro h q hq
    exact hd q (mem_Icc.1 hq).1 (by have := (mem_Icc.1 hq).2; omega)

theorem bit_tail1 (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) (j b : ℕ) (hj : j < (decS v).length) :
    (w (j + 1)).bitOf b = (v / 10 ^ j % 10).testBit b := by
  rw [tail1_digit hs j hj]
  simp only [Sym.bitOf, Sym.code]
  rw [decimal_get v j (by rw [decS_length] at hj; exact hj)]

theorem op_v1_one (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (v : ℕ) (ht : tl = .eq :: valS v)
    (j b : ℕ) : (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) ↔ (v / 10 ^ j % 10).testBit b = true := by
  have hnl := op_not_lt ho hs
  have hng := op_not_gt ho hs
  subst ht
  have hnd := op_no_divr hs
  unfold v1L3P v1bEx
  constructor
  · rintro ⟨h | ⟨c, _, _, hdv, _⟩, _⟩
    · obtain ⟨hdg, hbit, _⟩ := h
      have hj := (digs_tail1 hs j).1 hdg
      rw [bit_tail1 hs j b hj] at hbit
      exact hbit
    · exact absurd ⟨c, by assumption, hdv⟩ hnd
  · intro h
    have hj : j < (decS v).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small v j (by omega)] at h
      simp at h
    refine ⟨Or.inl ⟨(digs_tail1 hs j).2 hj, by rw [bit_tail1 hs j b hj]; exact h, hnd⟩, ?_⟩
    rintro (h | h)
    · exact hnl h
    · exact hng h

theorem op_v1_two (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (q r : ℕ) (hq : q < 10 ^ 9) (hr : r < 10 ^ 9)
    (ht : tl = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r) (j b : ℕ) :
    (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) ↔ (q / 10 ^ j % 10).testBit b = true := by
  have hnl := op_not_lt ho hs
  have hng := op_not_gt ho hs
  have hlen := ho.len
  subst ht
  obtain ⟨_, hdv⟩ := op_e2 hs hq hr hlen
  obtain ⟨hd1, hsp1, hcm, hd2, hsp2, heq⟩ := tail2_facts hs
  have hT : (decS r).length + (decS q).length + 4 ≤ 30 := by
    have : (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r)).length =
        1 + (parts.flatMap partS).length + ((decS r).length + (decS q).length + 4) := by
      simp [opLine, valS]; omega
    omega
  have hr9 : (decS r).length ≤ 9 := by rw [decS_length]; exact decimal_length_le r hr
  have hr1 : 1 ≤ (decS r).length := by rw [decS_length]; exact decimal_length_pos r
  have hdigs : digs w ((decS r).length + 2 + 1) ((decS r).length + 2 + 1 + j) ↔ j < (decS q).length := by
    constructor
    · intro h
      by_contra hc
      have := h ((decS r).length + (decS q).length + 3) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp2] at this; simp [Sym.isDig] at this
    · intro h p hp
      exact hd2 p (by have := (mem_Icc.1 hp).1; omega) (by have := (mem_Icc.1 hp).2; omega)
  unfold v1L3P v1bEx
  constructor
  · rintro ⟨h | ⟨c, hc, _, hdc, hbit, hdg⟩, _⟩
    · exact absurd ⟨(decS r).length + 2, mem_Icc.2 ⟨by omega, by omega⟩, hdv⟩ h.2.2
    · have hcc := divrP_unique w (mem_Icc.1 hc).1 (by omega) hdc hdv
      subst hcc
      have hj := hdigs.1 hdg
      rw [show (decS r).length + 2 + 1 + j = (decS r).length + 3 + j by omega, tail2_digit_q hs j hj] at hbit
      simp only [Sym.bitOf, Sym.code] at hbit
      rw [decimal_get q j (by rw [decS_length] at hj; exact hj)] at hbit
      exact hbit
  · intro h
    have hj : j < (decS q).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small q j (by omega)] at h
      simp at h
    refine ⟨Or.inr ⟨(decS r).length + 2, mem_Icc.2 ⟨by omega, by omega⟩, by omega, hdv, ?_, hdigs.2 hj⟩, ?_⟩
    · rw [show (decS r).length + 2 + 1 + j = (decS r).length + 3 + j by omega, tail2_digit_q hs j hj]
      simp only [Sym.bitOf, Sym.code]
      rw [decimal_get q j (by rw [decS_length] at hj; exact hj)]
      exact h
    · rintro (h | h)
      · exact hnl h
      · exact hng h

theorem op_v2_one (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) (j b : ℕ) :
    ¬ ((digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) ∧ (fQuotP w ∨ fRemP w)) :=
  fun h => op_no_divr hs h.1.2.2

theorem op_v2_two (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (q r : ℕ) (hq : q < 10 ^ 9) (hr : r < 10 ^ 9)
    (ht : tl = [Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r) (hqr : fQuotP w ∨ fRemP w) (j b : ℕ) :
    ((digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) ∧ (fQuotP w ∨ fRemP w)) ↔
      (r / 10 ^ j % 10).testBit b = true := by
  have hlen := ho.len
  subst ht
  obtain ⟨_, hdv⟩ := op_e2 hs hq hr hlen
  obtain ⟨hd1, hsp1, _, _, _, _⟩ := tail2_facts hs
  have hr9 : (decS r).length ≤ 9 := by rw [decS_length]; exact decimal_length_le r hr
  have hr1 : 1 ≤ (decS r).length := by rw [decS_length]; exact decimal_length_pos r
  have hdigs : digs w 1 (j + 1) ↔ j < (decS r).length := by
    constructor
    · intro h
      by_contra hc
      have := h ((decS r).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp1] at this; simp [Sym.isDig] at this
    · intro h p hp
      exact hd1 p (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega)
  constructor
  · rintro ⟨⟨hdg, hbit, _⟩, _⟩
    have hj := hdigs.1 hdg
    rw [tail2_digit_r hs j hj] at hbit
    simp only [Sym.bitOf, Sym.code] at hbit
    rw [decimal_get r j (by rw [decS_length] at hj; exact hj)] at hbit
    exact hbit
  · intro h
    have hj : j < (decS r).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small r j (by omega)] at h
      simp at h
    refine ⟨⟨hdigs.2 hj, ?_, ⟨(decS r).length + 2, mem_Icc.2 ⟨by omega, by omega⟩, hdv⟩⟩, hqr⟩
    rw [tail2_digit_r hs j hj]
    simp only [Sym.bitOf, Sym.code]
    rw [decimal_get r j (by rw [decS_length] at hj; exact hj)]
    exact h

end TM.Parse.Sem
