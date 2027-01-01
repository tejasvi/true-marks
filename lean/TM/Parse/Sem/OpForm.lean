/-
TM.Parse.Sem.OpForm: the parse layers on a window that shows an operation line (product, exact division, //, %, sum) with
generalized operands (lemma P, part P5).  Places: part i (0-based) has its operand's last token (a name, or a number's units
digit) at P i = post_i + 1 and its sign at Q i = post_i + |operand| + 1; the line starts at k = Q 0 + 1.
This file: the line start, the places of the parts, and the operators left of every operand (operand i has i of them).
-/
import TM.Parse.Sem.GLine

namespace TM.Parse.Sem

open Finset TM.System1

/-- an operand the parse can hold: a token without a skeleton class, or a number below 10^9 -/
def GAtom.ok : GAtom → Prop
  | .nm t => t.isSk = false
  | .num v => v < 10 ^ 9

/-- a valid operation line: its first token no break, the first part's sign ␣=, at least two parts, the later signs
operators, the operands valid, the tail ␣= VALUE or ␣= VALUE , VALUE, at most 31 tokens -/
structure OpOK (t0 : Sym) (parts : List Part) (tl : List Sym) : Prop where
  t0br : t0 ≠ .br
  two : 2 ≤ parts.length
  first : (parts[0]'(by omega)).1 = .eq
  ops : ∀ i (h : i < parts.length), 1 ≤ i → parts[i].1.isOp = true
  atoms : ∀ i (h : i < parts.length), parts[i].2.ok
  tail : (∃ v, v < 10 ^ 9 ∧ tl = .eq :: valS v) ∨
    (∃ q r, q < 10 ^ 9 ∧ r < 10 ^ 9 ∧ tl = [.eq] ++ valS q ++ [.cm] ++ valS r)
  len : (opLine t0 parts tl).length ≤ 31

/-! ## Operands -/

theorem GAtom.syms_length_pos (a : GAtom) : 1 ≤ a.syms.length := by
  cases a <;> simp [GAtom.syms, valS]

theorem GAtom.no_op (a : GAtom) (ha : a.ok) : ∀ s ∈ a.syms, s.isOp = false := by
  intro s hs
  cases a with
  | nm t =>
    simp [GAtom.syms] at hs
    subst hs
    unfold GAtom.ok at ha
    cases h : s <;> simp_all [Sym.isOp, Sym.isSk, Sym.code]
  | num v =>
    simp only [GAtom.syms, valS, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · have := mem_decS hs
      cases h : s <;> simp_all [Sym.isOp, Sym.isDig]

theorem GAtom.no_sign (a : GAtom) (ha : a.ok) : ∀ s ∈ a.syms, s.isSg = false := by
  intro s hs
  cases a with
  | nm t =>
    simp [GAtom.syms] at hs
    subst hs
    unfold GAtom.ok at ha
    cases h : s <;> simp_all [Sym.isSg, Sym.isSk, Sym.code]
  | num v =>
    simp only [GAtom.syms, valS, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · have := mem_decS hs
      cases h : s <;> simp_all [Sym.isSg, Sym.isDig]

theorem GAtom.no_br (a : GAtom) (ha : a.ok) : Sym.br ∉ a.syms := by
  intro hs
  cases a with
  | nm t =>
    simp [GAtom.syms] at hs
    subst hs
    simp [GAtom.ok, Sym.isSk, Sym.code] at ha
  | num v =>
    simp only [GAtom.syms, valS, List.mem_cons] at hs
    rcases hs with h | hs
    · cases h
    · have := mem_decS hs
      simp [Sym.isDig] at this

theorem countP_op_atom (a : GAtom) (ha : a.ok) : a.syms.countP (fun s => decide (s.isOp = true)) = 0 := by
  rw [List.countP_eq_zero]
  intro s hs
  simp [a.no_op ha s hs]

/-! ## The places of an operation line -/

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

/-- the place of the last token of operand i -/
def Pp (parts : List Part) (tl : List Sym) (i : ℕ) : ℕ := postP parts tl i + 1
/-- the place of the sign of part i -/
def Qp (parts : List Part) (tl : List Sym) (i : ℕ) : ℕ := postP parts tl i + (parts.getD i (.eq, .num 0)).2.syms.length + 1

theorem getD_eq (i : ℕ) (hi : i < parts.length) : parts.getD i (.eq, .num 0) = parts[i] := by
  simp [List.getElem?_eq_getElem hi]

theorem Qp_eq (i : ℕ) (hi : i < parts.length) : Qp parts tl i = postP parts tl i + parts[i].2.syms.length + 1 := by
  unfold Qp; rw [getD_eq i hi]

theorem Pp_lt_Qp (i : ℕ) (hi : i < parts.length) : Pp parts tl i < Qp parts tl i := by
  rw [Qp_eq i hi]; unfold Pp; have := parts[i].2.syms_length_pos; omega

/-- the place below part i + 1's sign is part i's operand... : Q (i+1) + 1 = P i -/
theorem Qp_succ (i : ℕ) (hi : i + 1 < parts.length) : Qp parts tl (i + 1) + 1 = Pp parts tl i := by
  rw [Qp_eq (i + 1) hi]
  unfold Pp
  rw [postP_succ parts tl i hi]
  simp [partS]
  omega

theorem Pp_last (i : ℕ) (hi : i + 1 = parts.length) : Pp parts tl i = tl.length + 1 := by
  unfold Pp; rw [postP_last parts tl i hi]

theorem opLine_len (h : 0 < parts.length) : (opLine t0 parts tl).length = Qp parts tl 0 + 1 := by
  rw [opLine_length t0 parts tl h, Qp_eq 0 h]
  simp [partS]
  omega

/-- later parts stand lower -/
theorem Qp_lt_Pp {i j : ℕ} (hij : i < j) (hj : j < parts.length) : Qp parts tl j < Pp parts tl i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := Qp_succ (tl := tl) j hj
    by_cases hij' : i = j
    · subst hij'; omega
    · have := ih (by omega) (by omega)
      have := Pp_lt_Qp (parts := parts) (tl := tl) j (by omega)
      omega

theorem tail_lt_Pp (i : ℕ) (hi : i < parts.length) : tl.length < Pp parts tl i := by
  unfold Pp postP
  simp

/-- the sign of part i -/
theorem sign_at (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) :
    w (Qp parts tl i) = parts[i].1 := by
  rw [Qp_eq i hi]; exact part_sign hs i hi

/-- token j of operand i (from the left) -/
theorem atom_at (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (j : ℕ)
    (hj : j < parts[i].2.syms.length) : w (Qp parts tl i - 1 - j) = parts[i].2.syms[j] := by
  rw [Qp_eq i hi, show postP parts tl i + parts[i].2.syms.length + 1 - 1 - j =
    postP parts tl i + parts[i].2.syms.length - j by omega]
  exact part_atom hs i hi j hj

/-- the symbol at a place of operand i is one of its tokens -/
theorem atom_mem (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) (p : ℕ)
    (h1 : Pp parts tl i ≤ p) (h2 : p < Qp parts tl i) : w p ∈ parts[i].2.syms := by
  rw [Qp_eq i hi] at h2
  unfold Pp at h1
  have := atom_at hs i hi (Qp parts tl i - 1 - p) (by rw [Qp_eq i hi]; omega)
  rw [show Qp parts tl i - 1 - (Qp parts tl i - 1 - p) = p by rw [Qp_eq i hi]; omega] at this
  rw [this]
  exact List.getElem_mem _

/-- every place 1..k-2 lies in the tail or at a part other than the first part's sign -/
theorem cover (hp : 0 < parts.length) (p : ℕ) (h1 : 1 ≤ p) (h2 : p < Qp parts tl 0) :
    p ≤ tl.length ∨ ∃ i, ∃ hi : i < parts.length, Pp parts tl i ≤ p ∧ p ≤ Qp parts tl i ∧ (i = 0 → p < Qp parts tl 0) := by
  by_cases ht : p ≤ tl.length
  · exact Or.inl ht
  · right
    -- the largest part index i with Pp i ≤ p
    have key : ∀ n, n < parts.length → Pp parts tl n ≤ p →
        ∃ i, ∃ hi : i < parts.length, Pp parts tl i ≤ p ∧ p ≤ Qp parts tl i ∧ (i = 0 → p < Qp parts tl 0) := by
      intro n
      induction n with
      | zero =>
        intro h0 hP
        exact ⟨0, h0, hP, by omega, fun _ => h2⟩
      | succ n ih =>
        intro hn hP
        by_cases hq : p ≤ Qp parts tl (n + 1)
        · exact ⟨n + 1, hn, hP, hq, fun h => by omega⟩
        · have := Qp_succ (parts := parts) (tl := tl) n hn
          exact ih (by omega) (by omega)
    have hlast : Pp parts tl (parts.length - 1) ≤ p := by
      rw [Pp_last (parts.length - 1) (by omega)]; omega
    exact key (parts.length - 1) (by omega) hlast

/-! ## The line start and the body -/

theorem OpOK.k_eq (ho : OpOK t0 parts tl) : (opLine t0 parts tl).length = Qp parts tl 0 + 1 :=
  opLine_len (by have := ho.two; omega)

theorem OpOK.inBody_iff (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) :
    inBody w p ↔ p + 1 ≤ Qp parts tl 0 := by
  rw [hs.inBody_iff, ho.k_eq]; omega

/-! ## The operators left of every operand -/

theorem opsL_eq_cnt (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (p : ℕ) :
    opsL w p = cntW (w := w) (fun s => s.isOp = true) (p + 1) (Qp parts tl 0 - 1) := by
  unfold opsL cntW
  congr 1
  ext q
  simp only [Finset.mem_filter, mem_Icc, opmP]
  rw [ho.inBody_iff hs]
  have := ho.len
  rw [ho.k_eq] at this
  constructor
  · rintro ⟨⟨a, _⟩, b, c⟩; exact ⟨⟨a, by omega⟩, b⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, by omega⟩, c, by omega⟩

/-- the part of the line from operand 0 to the sign of part i: no operator in operand 0, one in every later part -/
theorem countP_prefix (ho : OpOK t0 parts tl) (i : ℕ) (hi : i < parts.length) (h1 : 1 ≤ i) :
    (parts[0].2.syms ++ ((parts.take i).drop 1).flatMap partS ++ [parts[i].1]).countP (fun s => decide (s.isOp = true)) =
      i := by
  have h0 : parts[0].2.syms.countP (fun s => decide (s.isOp = true)) = 0 := countP_op_atom _ (ho.atoms 0 (by omega))
  have hmid : ∀ n, 1 ≤ n → n ≤ i →
      (((parts.take n).drop 1).flatMap partS).countP (fun s => decide (s.isOp = true)) = n - 1 := by
    intro n hn1 hn2
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · have ih' := ih (by omega) (by omega)
        have hlen : n < parts.length := by omega
        rw [List.take_succ, List.getElem?_eq_getElem hlen, Option.toList_some, List.drop_append_of_le_length
          (by simp; omega), List.flatMap_append, List.countP_append, ih']
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, partS, List.countP_cons]
        rw [countP_op_atom _ (ho.atoms n hlen), ho.ops n hlen (by omega)]
        simp
        omega
  rw [List.countP_append, List.countP_append, h0, hmid i h1 (le_refl _)]
  simp [ho.ops i hi h1]
  omega

theorem take_cons_eq {α : Type} (l : List α) (i : ℕ) (hi : 0 < l.length) (h1 : 1 ≤ i) :
    l.take i = l[0] :: (l.take i).drop 1 := by
  cases l with
  | nil => simp at hi
  | cons a t =>
    cases i with
    | zero => omega
    | succ i => simp

theorem line_split_prefix (i : ℕ) (hi : i < parts.length) (h1 : 1 ≤ i) :
    opLine t0 parts tl = [t0, parts[0].1] ++ (parts[0].2.syms ++ ((parts.take i).drop 1).flatMap partS ++ [parts[i].1]) ++
      (parts[i].2.syms ++ ((parts.drop (i + 1)).flatMap partS ++ tl)) := by
  rw [opLine_split t0 parts tl i hi]
  have h0 : 0 < parts.length := by omega
  have ht : parts.take i = parts[0] :: (parts.take i).drop 1 := take_cons_eq parts i h0 h1
  rw [ht]
  simp [partS]

theorem opsL_Pp (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) (i : ℕ) (hi : i < parts.length) :
    opsL w (Pp parts tl i) = i := by
  rw [opsL_eq_cnt ho hs]
  -- the rest of operand i holds no operator
  have hat : cntW (w := w) (fun s => s.isOp = true) (Pp parts tl i + 1) (Qp parts tl i - 1) = 0 := by
    unfold cntW
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro q hq
    simp only [Finset.mem_filter, mem_Icc] at hq
    have hm := atom_mem hs i hi q (by omega) (by omega)
    have := parts[i].2.no_op (ho.atoms i hi) _ hm
    rw [this] at hq
    simp at hq
  by_cases h0 : i = 0
  · subst h0
    have := cntW_split (w := w) (fun s => s.isOp = true) (Pp parts tl 0 + 1) (Qp parts tl 0 - 1) (Qp parts tl 0 - 1)
      (by have := Pp_lt_Qp (parts := parts) (tl := tl) 0 hi; omega) le_rfl
    rw [cntW_empty _ (Qp parts tl 0 - 1 + 1) (Qp parts tl 0 - 1) (by omega)] at this
    omega
  · have hsplit := cntW_split (w := w) (fun s => s.isOp = true) (Pp parts tl i + 1) (Qp parts tl i - 1)
      (Qp parts tl 0 - 1) (by have := Pp_lt_Qp (parts := parts) (tl := tl) i hi; omega)
      (by have := Qp_lt_Pp (parts := parts) (tl := tl) (i := 0) (j := i) (by omega) hi;
          have := Pp_lt_Qp (parts := parts) (tl := tl) 0 (by omega); omega)
    rw [hsplit, hat, zero_add]
    have hc := hs.cnt (fun s => s.isOp = true) _ [t0, parts[0].1] (parts[i].2.syms ++ ((parts.drop (i + 1)).flatMap partS ++ tl))
      (line_split_prefix i hi (by omega))
    have hl : (parts[i].2.syms ++ ((parts.drop (i + 1)).flatMap partS ++ tl)).length = Qp parts tl i - 1 := by
      rw [Qp_eq i hi]; unfold postP; simp; omega
    have hk : (opLine t0 parts tl).length = 2 + (parts[0].2.syms ++ ((parts.take i).drop 1).flatMap partS ++
        [parts[i].1]).length + (parts[i].2.syms ++ ((parts.drop (i + 1)).flatMap partS ++ tl)).length := by
      rw [line_split_prefix (t0 := t0) (tl := tl) i hi (by omega)]; simp; omega
    rw [hl] at hc
    rw [ho.k_eq] at hk
    rw [show Qp parts tl 0 - 1 = Qp parts tl i - 1 + (parts[0].2.syms ++ ((parts.take i).drop 1).flatMap partS ++
      [parts[i].1]).length by omega, hc]
    exact countP_prefix ho i hi (by omega)

end TM.Parse.Sem
