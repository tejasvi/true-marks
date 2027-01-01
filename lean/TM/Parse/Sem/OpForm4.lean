/-
TM.Parse.Sem.OpForm4: on a window that shows a valid operation line: the BCD bits of the number slots are the decimal digits of
the operands, the minus flags are the signs of a sum's parts, and the counts of the body's signs are those of the line
(lemma P, part P5).
-/
import TM.Parse.Sem.OpForm3

namespace TM.Parse.Sem

open Finset TM.System1

/-! ## Decimal digits -/

theorem digits_get (v j : ℕ) (hj : j < (Nat.digits 10 v).length) : (Nat.digits 10 v)[j] = v / 10 ^ j % 10 := by
  induction j generalizing v with
  | zero =>
    have hv : v ≠ 0 := by intro h; subst h; simp at hj
    have e := Nat.digits_def' (b := 10) (by norm_num) (Nat.pos_of_ne_zero hv)
    simp only [e, List.getElem_cons_zero, pow_zero, Nat.div_one]
  | succ j ih =>
    have hv : v ≠ 0 := by intro h; subst h; simp at hj
    have e := Nat.digits_def' (b := 10) (by norm_num) (Nat.pos_of_ne_zero hv)
    have hj' : j < (Nat.digits 10 (v / 10)).length := by
      have := hj; simp only [e, List.length_cons] at this; omega
    simp only [e, List.getElem_cons_succ]
    rw [ih (v / 10) hj', Nat.div_div_eq_div_mul, pow_succ, mul_comm (10 ^ j) 10]

theorem decimal_get (v j : ℕ) (hj : j < (Alphabet.decimal v).length) :
    ((Alphabet.decimal v)[(Alphabet.decimal v).length - 1 - j]'(by omega)).val = v / 10 ^ j % 10 := by
  by_cases h0 : v = 0
  · subst h0
    have : (Alphabet.decimal 0) = [0] := by simp [Alphabet.decimal]
    simp only [this, List.length_singleton] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  · have hd : Alphabet.decimal v = (Nat.digits 10 v).reverse.map (fun d => ⟨d % 10, Nat.mod_lt d (by norm_num)⟩) := by
      simp [Alphabet.decimal, h0]
    have hl : (Alphabet.decimal v).length = (Nat.digits 10 v).length := by rw [hd]; simp
    have hj' : j < (Nat.digits 10 v).length := by omega
    simp only [hd, List.getElem_map, List.getElem_reverse]
    have e : (Nat.digits 10 v).length - 1 - ((List.map (fun d => (⟨d % 10, Nat.mod_lt d (by norm_num)⟩ : Fin 10))
        (Nat.digits 10 v).reverse).length - 1 - j) = j := by simp; omega
    simp only [e]
    rw [digits_get v j hj']
    simp

theorem decimal_small (v j : ℕ) (hj : (Alphabet.decimal v).length ≤ j) : v / 10 ^ j = 0 := by
  by_cases h0 : v = 0
  · subst h0; simp
  · have hd : (Alphabet.decimal v).length = (Nat.digits 10 v).length := by simp [Alphabet.decimal, h0]
    have := Nat.lt_base_pow_length_digits (b := 10) (m := v) (by norm_num)
    apply Nat.div_eq_of_lt
    calc v < 10 ^ (Nat.digits 10 v).length := this
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

/-! ## The BCD bits of the slots -/

theorem valP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (f j b : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    valP w f j b ↔ ∃ hi : f - 1 < parts.length, ∃ v, parts[f - 1].2 = .num v ∧ (v / 10 ^ j % 10).testBit b = true := by
  unfold valP
  constructor
  · rintro ⟨e, he, _, hd, hdg, hbit⟩
    obtain ⟨hi, rfl⟩ := (dist6P_iff ho hs f e hf1 hf2 (mem_Icc.1 he).1).1 hd
    refine ⟨hi, ?_⟩
    cases ha : parts[f - 1].2 with
    | nm t =>
      have := hdg (Pp parts tl (f - 1)) (mem_Icc.2 ⟨le_rfl, by omega⟩)
      have hat := atom_at hs (f - 1) hi 0 (by rw [ha]; simp [GAtom.syms])
      rw [show Qp parts tl (f - 1) - 1 - 0 = Pp parts tl (f - 1) by rw [atom_len_nm (tl := tl) _ hi t ha]; omega] at hat
      rw [hat] at this
      simp only [ha, GAtom.syms, List.getElem_cons_zero] at this
      have hok := ho.atoms (f - 1) hi
      rw [ha] at hok
      have : t.isSk = true := (Sym.isSk_iff _).2 (Or.inl this)
      unfold GAtom.ok at hok
      rw [hok] at this; simp at this
    | num v =>
      refine ⟨v, rfl, ?_⟩
      by_cases hj : j < (decS v).length
      · rw [atom_dig hs (f - 1) hi v ha j hj] at hbit
        simp only [Sym.bitOf, Sym.code] at hbit
        rw [decimal_get v j (by rw [decS_length] at hj; exact hj)] at hbit
        exact hbit
      · -- the place P + d is the space: not a digit
        have hl := atom_len_num (tl := tl) (f - 1) hi v ha
        have := hdg (Pp parts tl (f - 1) + (decS v).length) (mem_Icc.2 ⟨by omega, by omega⟩)
        rw [show Pp parts tl (f - 1) + (decS v).length = Qp parts tl (f - 1) - 1 by omega,
          atom_sp hs (f - 1) hi v ha] at this
        simp [Sym.isDig] at this
  · rintro ⟨hi, v, hv, hbit⟩
    have hok := ho.atoms (f - 1) hi
    rw [hv] at hok
    have hj : j < (decS v).length := by
      by_contra hj
      rw [decS_length] at hj
      rw [decimal_small v j (by omega)] at hbit
      simp at hbit
    have hP := Pp_le ho (f - 1) hi
    have hl := atom_len_num (tl := tl) (f - 1) hi v hv
    have hq := Qp_ge ho (f - 1) hi
    have hlen := ho.len
    rw [ho.k_eq] at hlen
    have hT := tail_lt_Pp (parts := parts) (tl := tl) (f - 1) hi
    have h3 := tail_length ho
    have hd9 := decimal_length_le v hok
    rw [← decS_length] at hd9
    refine ⟨Pp parts tl (f - 1), mem_Icc.2 hP, ⟨Or.inr ⟨by omega, by omega⟩, by omega, by omega⟩,
      (dist6P_iff ho hs f _ hf1 hf2 hP.1).2 ⟨hi, rfl⟩, fun q hq => ?_, ?_⟩
    · have hq' := mem_Icc.1 hq
      have := atom_dig' hs (f - 1) hi v hv (q - Pp parts tl (f - 1)) (by omega)
      rwa [show Pp parts tl (f - 1) + (q - Pp parts tl (f - 1)) = q by omega] at this
    · rw [atom_dig hs (f - 1) hi v hv j hj]
      simp only [Sym.bitOf, Sym.code]
      rw [decimal_get v j (by rw [decS_length] at hj; exact hj)]
      exact hbit

/-! ## The operators of the body and the minus flags -/

theorem tail_not_op (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) (h1 : 1 ≤ p)
    (h2 : p ≤ tl.length) : (w p).isOp = false := by
  rcases ho.tail with ⟨v, _, rfl⟩ | ⟨q, r, _, _, rfl⟩
  · obtain ⟨hd, hsp, heq⟩ := tail1_facts hs
    have hl : (Sym.eq :: valS v).length = (decS v).length + 2 := by simp [valS]
    rw [hl] at h2
    by_cases hp : p ≤ (decS v).length
    · have := hd p h1 hp; cases hh : w p <;> simp_all [Sym.isDig, Sym.isOp]
    · by_cases hp' : p = (decS v).length + 1
      · rw [hp', hsp]; rfl
      · rw [show p = (decS v).length + 2 by omega, heq]; rfl
  · obtain ⟨hd1, hsp1, hcm, hd2, hsp2, heq⟩ := tail2_facts hs
    have hl : ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r).length = (decS r).length + (decS q).length + 4 := by
      simp [valS]; omega
    rw [hl] at h2
    by_cases hp : p ≤ (decS r).length
    · have := hd1 p h1 hp; cases hh : w p <;> simp_all [Sym.isDig, Sym.isOp]
    · by_cases hpa : p = (decS r).length + 1
      · rw [hpa, hsp1]; rfl
      · by_cases hpb : p = (decS r).length + 2
        · rw [hpb, hcm]; rfl
        · by_cases hpc : p ≤ (decS r).length + 2 + (decS q).length
          · have := hd2 p (by omega) hpc; cases hh : w p <;> simp_all [Sym.isDig, Sym.isOp]
          · by_cases hpd : p = (decS r).length + (decS q).length + 3
            · rw [hpd, hsp2]; rfl
            · rw [show p = (decS r).length + (decS q).length + 4 by omega, heq]; rfl

/-- the operators of the body stand exactly at the signs of the later parts -/
theorem opmP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (q : ℕ) (hq : 1 ≤ q) :
    opmP w q ↔ ∃ i, ∃ hi : i < parts.length, 1 ≤ i ∧ q = Qp parts tl i := by
  constructor
  · rintro ⟨hop, hb⟩
    rw [ho.inBody_iff hs] at hb
    rcases cover (parts := parts) (tl := tl) (by have := ho.two; omega) q hq (by omega) with ht | ⟨i, hi, h1, h2, h0⟩
    · rw [tail_not_op ho hs q hq ht] at hop; simp at hop
    · by_cases hqq : q = Qp parts tl i
      · refine ⟨i, hi, ?_, hqq⟩
        by_contra hi0
        have : i = 0 := by omega
        subst this
        have := h0 rfl
        omega
      · have hm := atom_mem hs i hi q h1 (by omega)
        rw [parts[i].2.no_op (ho.atoms i hi) _ hm] at hop
        simp at hop
  · rintro ⟨i, hi, hi1, rfl⟩
    refine ⟨?_, (ho.inBody_iff hs _).2 ?_⟩
    · rw [sign_at hs i hi]; exact ho.ops i hi hi1
    · have := Qp_lt_Pp (parts := parts) (tl := tl) (i := 0) (j := i) (by omega) hi
      have := Pp_lt_Qp (parts := parts) (tl := tl) 0 (by omega)
      omega

theorem opsL_Qp (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length)
    (hi1 : 1 ≤ i) : opsL w (Qp parts tl i) = i - 1 := by
  have h1 := opsL_eq_cnt ho hs (Qp parts tl i)
  have h2 := opsL_eq_cnt ho hs (Pp parts tl (i - 1))
  have hq : Qp parts tl i + 1 = Pp parts tl (i - 1) := by
    have := Qp_succ (parts := parts) (tl := tl) (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hsplit := cntW_split (w := w) (fun s => s.isOp = true) (Pp parts tl (i - 1)) (Pp parts tl (i - 1))
    (Qp parts tl 0 - 1) (by omega)
    (by have := Pp_lt_Qp (parts := parts) (tl := tl) (i - 1) (by omega)
        have := Qp_ge ho (i - 1) (by omega); omega)
  rw [h1, hq, hsplit, ← h2, opsL_Pp ho hs (i - 1) (by omega), cntW_single]
  have hm := atom_mem hs (i - 1) (by omega) (Pp parts tl (i - 1)) le_rfl (Pp_lt_Qp (i - 1) (by omega))
  rw [if_neg (by rw [parts[i - 1].2.no_op (ho.atoms (i - 1) (by omega)) _ hm]; simp)]
  omega

theorem minusP_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (s : ℕ) (hs1 : 2 ≤ s) (hs2 : s ≤ 13) :
    minusP w s ↔ fSumP w ∧ ∃ hi : s - 1 < parts.length, parts[s - 1].1 = .mi := by
  unfold minusP
  constructor
  · rintro ⟨q, hq, hsum, hop, hmi, hused, hL⟩
    obtain ⟨i, hi, hi1, rfl⟩ := (opmP_iff ho hs q (mem_Icc.1 hq).1).1 hop
    rw [opsL_Qp ho hs i hi hi1] at hL
    have : i = s - 1 := by omega
    subst this
    exact ⟨hsum, hi, by rw [← sign_at hs (s - 1) hi]; exact hmi⟩
  · rintro ⟨hsum, hi, hmi⟩
    have hq1 : 1 ≤ Qp parts tl (s - 1) := by have := Pp_lt_Qp (parts := parts) (tl := tl) (s - 1) hi; omega
    refine ⟨Qp parts tl (s - 1), mem_Icc.2 ⟨hq1, ?_⟩, hsum, (opmP_iff ho hs _ hq1).2 ⟨s - 1, hi, by omega, rfl⟩,
      by rw [sign_at hs (s - 1) hi]; exact hmi, (usedP_iff ho hs s (by omega) hs2).2 hi, ?_⟩
    · have := Qp_ge ho (s - 1) hi
      have := ho.len
      rw [ho.k_eq] at this
      omega
    · rw [opsL_Qp ho hs (s - 1) hi (by omega)]; omega

/-! ## The counts of the body's signs -/

/-- the body of the line: operand 0, the later parts, the tail -/
def bodyL (parts : List Part) (tl : List Sym) : List Sym := (parts.getD 0 (.eq, .num 0)).2.syms ++ (parts.drop 1).flatMap partS ++ tl

theorem line_body (ho : OpOK t0 parts tl) : opLine t0 parts tl = [t0, (parts[0]'(by have := ho.two; omega)).1] ++
    bodyL parts tl ++ [] := by
  have h0 : 0 < parts.length := by have := ho.two; omega
  unfold opLine bodyL
  rw [flatMap_split parts 0 h0, getD_eq 0 h0]
  simp [partS]

theorem bodyL_length (ho : OpOK t0 parts tl) : (bodyL parts tl).length = Qp parts tl 0 - 1 := by
  have := congrArg List.length (line_body (t0 := t0) ho)
  rw [ho.k_eq] at this
  simp at this
  omega

/-- a count over the places of the body is the count over the body -/
theorem cnt_body (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (P : Sym → Prop) [DecidablePred P] :
    cntW (w := w) P 1 (Qp parts tl 0 - 1) = (bodyL parts tl).countP (fun s => decide (P s)) := by
  have := hs.cnt P (bodyL parts tl) [t0, (parts[0]'(by have := ho.two; omega)).1] [] (line_body ho)
  simp only [List.length_nil, zero_add] at this
  rw [bodyL_length ho] at this
  exact this

theorem cntN_eq (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) :
    cntN w i = (bodyL parts tl).countP (fun s => decide (s.ndId = some i)) := by
  rw [← cnt_body ho hs]
  unfold cntN cntW
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_Icc, cntP]
  rw [ho.inBody_iff hs]
  have := ho.len
  rw [ho.k_eq] at this
  constructor
  · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨⟨a, by omega⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, by omega, c⟩

theorem opmN_eq (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) :
    opmN w = (bodyL parts tl).countP (fun s => decide (s.isOp = true)) := by
  rw [← cnt_body ho hs]
  unfold opmN cntW
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_Icc, opmP]
  rw [ho.inBody_iff hs]
  have := ho.len
  rw [ho.k_eq] at this
  constructor
  · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨⟨a, by omega⟩, b⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c, by omega⟩

end TM.Parse.Sem
