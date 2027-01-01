/-
TM.Parse.Sem.OpForm8: a window that shows a valid operation line: S0EQ, DF, E1 or E2, the form flag of its kind (product,
exact division, //, %, sum), and the bits of V1 and V2 (lemma P, part P5).
-/
import TM.Parse.Sem.OpForm7

namespace TM.Parse.Sem

open Finset TM.System1

variable {w : ℕ → Sym} {t0 : Sym} {parts : List Part} {tl : List Sym}

theorem op_k4 (ho : OpOK t0 parts tl) : 4 ≤ (opLine t0 parts tl).length := by
  rw [ho.k_eq]
  have := Qp_ge ho 1 (by have := ho.two; omega)
  have := Pp_lt_Qp (parts := parts) (tl := tl) 1 (by have := ho.two; omega)
  omega

theorem op_first (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) :
    w ((opLine t0 parts tl).length - 1) = .eq := by
  rw [ho.k_eq, show Qp parts tl 0 + 1 - 1 = Qp parts tl 0 by omega, sign_at hs 0 (by have := ho.two; omega), ho.first]

theorem op_s0eq (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : s0eqP w :=
  ⟨_, mem_Icc.2 ⟨by have := op_k4 ho; omega, ho.len⟩, hs.start, op_first ho hs⟩

theorem op_df (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : dfP w :=
  ⟨_, mem_Icc.2 ⟨op_k4 ho, ho.len⟩, hs.start, op_first ho hs⟩

theorem op_firstSign (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : firstSign w .eq :=
  ⟨_, mem_Icc.2 ⟨by have := op_k4 ho; omega, ho.len⟩, hs.start, op_first ho hs⟩

theorem op_not_lt (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : ¬ fLtP w := fun h => by
  have := firstSign_unique w (lt_first w h) (op_firstSign ho hs); simp at this

theorem op_not_gt (ho : OpOK t0 parts tl) (hs : Shows w (opLine t0 parts tl)) : ¬ fGtP w := fun h => by
  have := firstSign_unique w (gt_first w h) (op_firstSign ho hs); simp at this

/-! ## The digits of the tail's values -/

theorem tail1_digit (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) (j : ℕ) (hj : j < (decS v).length) :
    w (j + 1) = Sym.dig ((Alphabet.decimal v)[(Alphabet.decimal v).length - 1 - j]'(by rw [decS_length] at hj; omega)) := by
  have := hs.chunk (t0 :: (parts.flatMap partS ++ [Sym.eq, Sym.sp])) (decS v) [] (by simp [opLine, valS])
    ((decS v).length - 1 - j) (by omega)
  simp only [List.length_nil, zero_add] at this
  rw [show (decS v).length - ((decS v).length - 1 - j) = j + 1 by omega, decS_get] at this
  rw [this]
  congr 2
  rw [decS_length]

theorem tail2_digit_r (hs : Shows w (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r))) (j : ℕ)
    (hj : j < (decS r).length) :
    w (j + 1) = Sym.dig ((Alphabet.decimal r)[(Alphabet.decimal r).length - 1 - j]'(by rw [decS_length] at hj; omega)) := by
  have := hs.chunk (t0 :: (parts.flatMap partS ++ (Sym.eq :: Sym.sp :: decS q ++ [Sym.cm, Sym.sp]))) (decS r) []
    (by simp [opLine, valS]) ((decS r).length - 1 - j) (by omega)
  simp only [List.length_nil, zero_add] at this
  rw [show (decS r).length - ((decS r).length - 1 - j) = j + 1 by omega, decS_get] at this
  rw [this]
  congr 2
  rw [decS_length]

theorem tail2_digit_q (hs : Shows w (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r))) (j : ℕ)
    (hj : j < (decS q).length) :
    w ((decS r).length + 3 + j) =
      Sym.dig ((Alphabet.decimal q)[(Alphabet.decimal q).length - 1 - j]'(by rw [decS_length] at hj; omega)) := by
  have := hs.chunk (t0 :: (parts.flatMap partS ++ [Sym.eq, Sym.sp])) (decS q) (Sym.cm :: Sym.sp :: decS r)
    (by simp [opLine, valS]) ((decS q).length - 1 - j) (by omega)
  simp only [List.length_cons] at this
  rw [show (decS r).length + 1 + 1 + (decS q).length - ((decS q).length - 1 - j) = (decS r).length + 3 + j by omega,
    decS_get] at this
  rw [this]
  congr 2
  rw [decS_length]

/-! ## E1, E2 and DIVR -/

theorem op_e1 (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) (hv : v < 10 ^ 9) : e1Ex w := by
  obtain ⟨hd, hsp, heq⟩ := tail1_facts hs
  have h1 : 1 ≤ (decS v).length := by rw [decS_length]; exact decimal_length_pos v
  have h9 : (decS v).length ≤ 9 := by rw [decS_length]; exact decimal_length_le v hv
  exact ⟨(decS v).length, mem_Icc.2 ⟨h1, h9⟩, fun q hq => hd q (mem_Icc.1 hq).1 (mem_Icc.1 hq).2, hsp, heq⟩

theorem op_e2 (hs : Shows w (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r))) (hq : q < 10 ^ 9)
    (hr : r < 10 ^ 9) (hlen : (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r)).length ≤ 31) :
    e2Ex w ∧ divrP w ((decS r).length + 2) := by
  obtain ⟨hd1, hsp1, hcm, hd2, hsp2, heq⟩ := tail2_facts hs
  have hq1 : 1 ≤ (decS q).length := by rw [decS_length]; exact decimal_length_pos q
  have hq9 : (decS q).length ≤ 9 := by rw [decS_length]; exact decimal_length_le q hq
  have hr1 : 1 ≤ (decS r).length := by rw [decS_length]; exact decimal_length_pos r
  have hr9 : (decS r).length ≤ 9 := by rw [decS_length]; exact decimal_length_le r hr
  have hT : (decS r).length + (decS q).length + 4 ≤ 30 := by
    have : (opLine t0 parts ([Sym.eq] ++ valS q ++ [Sym.cm] ++ valS r)).length =
        1 + (parts.flatMap partS).length + ((decS r).length + (decS q).length + 4) := by
      simp [opLine, valS]; omega
    omega
  have hdv : divrP w ((decS r).length + 2) :=
    ⟨fun p hp => hd1 p (mem_Icc.1 hp).1 (by have := (mem_Icc.1 hp).2; omega),
      by rw [show (decS r).length + 2 - 1 = (decS r).length + 1 by omega]; exact hsp1, hcm⟩
  refine ⟨⟨(decS r).length + 2, mem_Icc.2 ⟨by omega, by omega⟩, (decS q).length, mem_Icc.2 ⟨hq1, hq9⟩, by omega,
    hdv, fun p hp => hd2 p (by have := (mem_Icc.1 hp).1; omega) (by have := (mem_Icc.1 hp).2; omega), ?_, ?_⟩, hdv⟩
  · rw [show (decS r).length + 2 + (decS q).length + 1 = (decS r).length + (decS q).length + 3 by omega]; exact hsp2
  · rw [show (decS r).length + 2 + (decS q).length + 2 = (decS r).length + (decS q).length + 4 by omega]; exact heq

/-- no DIVR when the line ends with ␣= VALUE -/
theorem op_no_divr (hs : Shows w (opLine t0 parts (Sym.eq :: valS v))) : ¬ divrEx w := by
  rintro ⟨c, hc, hdig, hsp, hcm⟩
  obtain ⟨hd, hsp', heq⟩ := tail1_facts hs
  have hc3 := (mem_Icc.1 hc).1
  -- the space at c - 1 is the value's space at d + 1
  have h1 : c - 1 = (decS v).length + 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hd (c - 1) (by omega) (by omega)
      rw [hsp] at this; simp [Sym.isDig] at this
    · have := hdig ((decS v).length + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      rw [hsp'] at this; simp [Sym.isDig] at this
  rw [show c = (decS v).length + 2 by omega, heq] at hcm
  simp at hcm

end TM.Parse.Sem
