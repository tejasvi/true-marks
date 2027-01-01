/-
TM.Parse.Sem.GLine: generalized lines (lemma P, part P5).  A generalized line is written like a line of FORMAT.md section 4,
except that its first token is any token but a break and its name operands are any tokens without a skeleton class (a held line
has the plain name and spaced names there).  The parse layers' units depend only on the classes, so their values on a window
that shows a generalized line are computed here once; the name units of layers 8 and 9 then tell the names.

An operation line (product, exact division, //, %, sum) is t0 followed by its parts (sign, operand), the first part's sign ␣=,
and its tail (␣= VALUE, or ␣= VALUE , VALUE).  Part i (0-based) stands at the places post_i + 1 .. post_i + |part_i|, where
post_i is the length of everything after it.
-/
import TM.Parse.Sem.Win
import TM.System1.Defs

namespace TM.Parse.Sem

open Finset TM.System1

/-- the digits of a whole number as written (FORMAT.md: no leading zero), as symbols -/
def decS (v : ℕ) : List Sym := (Alphabet.decimal v).map Sym.dig
/-- a VALUE as written: the lone space and the digits -/
def valS (v : ℕ) : List Sym := .sp :: decS v

/-- an operand of a generalized line: a token without a skeleton class, or a number -/
inductive GAtom
  | nm (t : Sym)
  | num (v : ℕ)

/-- an operand as written -/
def GAtom.syms : GAtom → List Sym
  | .nm t => [t]
  | .num v => valS v

/-- a part of an operation line: its sign and its operand -/
abbrev Part := Sym × GAtom

/-- a part as written -/
def partS (pa : Part) : List Sym := pa.1 :: pa.2.syms

/-- the line t0 parts tail -/
def opLine (t0 : Sym) (parts : List Part) (tl : List Sym) : List Sym := t0 :: (parts.flatMap partS ++ tl)

/-- the length of everything after part i -/
def postP (parts : List Part) (tl : List Sym) (i : ℕ) : ℕ := ((parts.drop (i + 1)).flatMap partS ++ tl).length

/-! ## Decimal digits -/

theorem decimal_ne_nil (v : ℕ) : Alphabet.decimal v ≠ [] := by
  unfold Alphabet.decimal
  split_ifs with h
  · simp
  · simp only [ne_eq, List.map_eq_nil_iff, List.reverse_eq_nil_iff]
    exact Nat.digits_ne_nil_iff_ne_zero.2 h

theorem decimal_length_le (v : ℕ) (hv : v < 10 ^ 9) : (Alphabet.decimal v).length ≤ 9 := by
  unfold Alphabet.decimal
  split_ifs with h
  · simp
  · simp only [List.length_map, List.length_reverse]
    rw [Nat.digits_len 10 v (by norm_num) h]
    have h1 : Nat.log 10 v < 9 := Nat.log_lt_of_lt_pow (by omega) (by simpa using hv)
    omega

theorem decimal_length_pos (v : ℕ) : 1 ≤ (Alphabet.decimal v).length := by
  have := decimal_ne_nil v
  cases h : Alphabet.decimal v with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem decS_length (v : ℕ) : (decS v).length = (Alphabet.decimal v).length := by simp [decS]

theorem valS_length (v : ℕ) : (valS v).length = (Alphabet.decimal v).length + 1 := by simp [valS, decS_length]

theorem mem_decS {v : ℕ} {s : Sym} (h : s ∈ decS v) : s.isDig = true := by
  unfold decS at h
  rw [List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  rfl

/-! ## Places of the parts -/

theorem flatMap_split (parts : List Part) (i : ℕ) (hi : i < parts.length) :
    parts.flatMap partS = (parts.take i).flatMap partS ++ partS parts[i] ++ (parts.drop (i + 1)).flatMap partS := by
  conv_lhs => rw [← List.take_append_drop i parts]
  rw [List.flatMap_append, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]

theorem opLine_split (t0 : Sym) (parts : List Part) (tl : List Sym) (i : ℕ) (hi : i < parts.length) :
    opLine t0 parts tl = (t0 :: (parts.take i).flatMap partS) ++ partS parts[i] ++
      ((parts.drop (i + 1)).flatMap partS ++ tl) := by
  unfold opLine
  rw [flatMap_split parts i hi]
  simp

variable {w : ℕ → Sym}

/-- the sign of part i at its place -/
theorem part_sign {t0 : Sym} {parts : List Part} {tl : List Sym} (hs : Shows w (opLine t0 parts tl)) (i : ℕ)
    (hi : i < parts.length) : w (postP parts tl i + parts[i].2.syms.length + 1) = parts[i].1 := by
  have := hs.chunk _ _ _ (opLine_split t0 parts tl i hi) 0 (by simp [partS])
  unfold postP
  simp only [partS, List.length_cons] at this
  rw [show ((parts.drop (i + 1)).flatMap partS ++ tl).length + (parts[i].2.syms.length + 1) - 0 =
    ((parts.drop (i + 1)).flatMap partS ++ tl).length + parts[i].2.syms.length + 1 by omega] at this
  rw [this]
  rfl

/-- token j of the operand of part i at its place -/
theorem part_atom {t0 : Sym} {parts : List Part} {tl : List Sym} (hs : Shows w (opLine t0 parts tl)) (i : ℕ)
    (hi : i < parts.length) (j : ℕ) (hj : j < parts[i].2.syms.length) :
    w (postP parts tl i + parts[i].2.syms.length - j) = parts[i].2.syms[j] := by
  have := hs.chunk _ _ _ (opLine_split t0 parts tl i hi) (j + 1) (by simp [partS]; omega)
  unfold postP
  simp only [partS, List.length_cons] at this
  rw [show ((parts.drop (i + 1)).flatMap partS ++ tl).length + (parts[i].2.syms.length + 1) - (j + 1) =
    ((parts.drop (i + 1)).flatMap partS ++ tl).length + parts[i].2.syms.length - j by omega] at this
  rw [this]
  simp

/-- the places of the tail -/
theorem tail_at {t0 : Sym} {parts : List Part} {tl : List Sym} (hs : Shows w (opLine t0 parts tl)) (j : ℕ)
    (hj : j < tl.length) : w (tl.length - j) = tl[j] := by
  have := hs.chunk (t0 :: parts.flatMap partS) tl [] (by simp [opLine]) j hj
  simpa using this

theorem postP_succ (parts : List Part) (tl : List Sym) (i : ℕ) (hi : i + 1 < parts.length) :
    postP parts tl i = postP parts tl (i + 1) + (partS parts[i + 1]).length := by
  unfold postP
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]
  simp only [List.length_append]
  omega

theorem postP_last (parts : List Part) (tl : List Sym) (i : ℕ) (hi : i + 1 = parts.length) :
    postP parts tl i = tl.length := by
  unfold postP
  rw [List.drop_eq_nil_of_le (by omega)]
  simp

theorem opLine_length (t0 : Sym) (parts : List Part) (tl : List Sym) (h : 0 < parts.length) :
    (opLine t0 parts tl).length = postP parts tl 0 + (partS parts[0]).length + 1 := by
  rw [opLine_split t0 parts tl 0 h]
  simp [postP]
  omega

end TM.Parse.Sem
