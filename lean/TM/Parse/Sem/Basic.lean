/-
TM.Parse.Sem.Basic: the symbols of a window and the whole-number functions of the parse layers' units (lemma P, part P5).

The window of a MARK is the list of the 32 tokens in front of it; place p is the token at distance p (place 1 stands directly
in front of the MARK).  The parse layers tell the tokens apart only as far as `Sym` does: a digit, the lone space, each of the
nine signs, the comma, a break, a name in its plain or its spaced form, or any other token.

Units in integer form (a/lookup/build_layers.py; a code is z 2^-14 at the MARK, z a whole number):
* an AND unit has the gate 256 (S - N) + 128 for a whole number S (the sum of its terms and its constant) and its threshold N;
  its hidden value is the gate over 128 when the gate is at least 128, else 0: `andOut S N` = 2 (S - N) + 1 or 0;
* a clipped pair writes 1 exactly when S >= c (`thr`);
* the pair of layer 6 that keeps the place nearest the MARK writes -1 exactly when its gate is at least 384 (`keepOut`).
-/
import Mathlib

namespace TM.Parse.Sem

/-- the symbol at a place: a digit, the lone space, the signs ␣= ␣+ ␣- ␣* ␣/ ␣// ␣% ␣< ␣>, the comma, a break, a name in its plain
form, a name in its spaced form, any other token -/
inductive Sym
  | dig (d : Fin 10)
  | sp
  | eq
  | pl
  | mi
  | ti
  | dv
  | fd
  | mo
  | lt
  | gt
  | cm
  | br
  | pn (n : Fin 474)
  | sn (n : Fin 474)
  | oth
  deriving DecidableEq, Repr

namespace Sym

/-- the class a symbol has for the class units of layer 1: a digit d as (true, d), a non-digit skeleton symbol as (false, id)
with the ids space 0, ␣= 1, ␣+ 2, ␣- 3, ␣* 4, ␣/ 5, ␣// 6, ␣% 7, ␣< 8, ␣> 9, comma 10, break 11; a name or any other token has none -/
def code : Sym → Option (Bool × ℕ)
  | .dig d => some (true, d.val)
  | .sp => some (false, 0)
  | .eq => some (false, 1)
  | .pl => some (false, 2)
  | .mi => some (false, 3)
  | .ti => some (false, 4)
  | .dv => some (false, 5)
  | .fd => some (false, 6)
  | .mo => some (false, 7)
  | .lt => some (false, 8)
  | .gt => some (false, 9)
  | .cm => some (false, 10)
  | .br => some (false, 11)
  | _ => none

/-- a digit -/
def isDig : Sym → Bool
  | .dig _ => true
  | _ => false

/-- a non-digit skeleton symbol (the space, a sign, the comma, a break) -/
def isN (s : Sym) : Bool := match s.code with
  | some (false, _) => true
  | _ => false

/-- a skeleton symbol (a digit or a non-digit skeleton symbol) -/
def isSk (s : Sym) : Bool := s.code.isSome

/-- an operator: ␣+ ␣- ␣* ␣/ ␣// ␣% -/
def isOp : Sym → Bool
  | .pl | .mi | .ti | .dv | .fd | .mo => true
  | _ => false

/-- a sign of the sign flag: ␣= ␣+ ␣- ␣* ␣/ ␣// ␣% ␣< ␣> (not the comma) -/
def isSg : Sym → Bool
  | .eq | .pl | .mi | .ti | .dv | .fd | .mo | .lt | .gt => true
  | _ => false

/-- bit b of the class value (the digit, or the id), for a skeleton symbol -/
def bitOf (s : Sym) (b : ℕ) : Bool := match s.code with
  | some (_, v) => v.testBit b
  | none => false

/-- the complement column of bit b, for a skeleton symbol (0 for a symbol without a class) -/
def nbitOf (s : Sym) (b : ℕ) : Bool := match s.code with
  | some (_, v) => !v.testBit b
  | none => false

/-- the non-digit class id of a symbol (none for a digit or a symbol without a class) -/
def ndId (s : Sym) : Option ℕ := match s.code with
  | some (false, v) => some v
  | _ => none

theorem isSk_iff (s : Sym) : s.isSk = true ↔ s.isDig = true ∨ s.isN = true := by
  cases s <;> simp [isSk, isDig, isN, code]

theorem not_isSk (s : Sym) : s.isSk = false ↔ (∃ n, s = .pn n) ∨ (∃ n, s = .sn n) ∨ s = .oth := by
  cases s <;> simp [isSk, code]

theorem isDig_isN (s : Sym) : ¬ (s.isDig = true ∧ s.isN = true) := by
  cases s <;> simp [isDig, isN, code]

theorem isOp_isSg {s : Sym} (h : s.isOp = true) : s.isSg = true := by
  cases s <;> simp_all [isOp, isSg]

theorem isSg_isN {s : Sym} (h : s.isSg = true) : s.isN = true := by
  cases s <;> simp_all [isSg, isN, code]

end Sym

/-- a Boolean as 0 or 1 -/
def b2i (b : Bool) : ℤ := if b then 1 else 0

theorem b2i_true : b2i true = 1 := rfl
theorem b2i_false : b2i false = 0 := rfl
theorem b2i_nonneg (b : Bool) : 0 ≤ b2i b := by cases b <;> decide
theorem b2i_le_one (b : Bool) : b2i b ≤ 1 := by cases b <;> decide
theorem b2i_eq_one {b : Bool} : b2i b = 1 ↔ b = true := by cases b <;> decide
theorem b2i_eq_zero {b : Bool} : b2i b = 0 ↔ b = false := by cases b <;> decide

/-- a proposition as 0 or 1 -/
def bI (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

theorem bI_nonneg (P : Prop) [Decidable P] : 0 ≤ bI P := by unfold bI; split_ifs <;> norm_num
theorem bI_le_one (P : Prop) [Decidable P] : bI P ≤ 1 := by unfold bI; split_ifs <;> norm_num
theorem bI_eq_one {P : Prop} [Decidable P] : bI P = 1 ↔ P := by unfold bI; split_ifs with h <;> simp [h]
theorem bI_eq_zero {P : Prop} [Decidable P] : bI P = 0 ↔ ¬ P := by unfold bI; split_ifs with h <;> simp [h]
theorem bI_pos {P : Prop} [Decidable P] (h : P) : bI P = 1 := bI_eq_one.2 h
theorem bI_neg {P : Prop} [Decidable P] (h : ¬ P) : bI P = 0 := bI_eq_zero.2 h
theorem bI_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : bI P = bI Q := by
  unfold bI; by_cases hp : P
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]
theorem bI_or {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) : bI (P ∨ Q) = bI P + bI Q := by
  unfold bI; by_cases hp : P <;> by_cases hq : Q <;> simp_all
theorem bI_and {P Q : Prop} [Decidable P] [Decidable Q] : bI (P ∧ Q) = bI P * bI Q := by
  unfold bI; by_cases hp : P <;> by_cases hq : Q <;> simp_all
theorem bI_not {P : Prop} [Decidable P] : bI (¬ P) = 1 - bI P := by
  unfold bI; by_cases hp : P <;> simp_all
theorem b2i_eq_bI (b : Bool) : b2i b = bI (b = true) := by cases b <;> rfl

/-- the hidden value of an AND unit in integer form: 2 (S - N) + 1 when S >= N (the gate 256 (S - N) + 128 over 128), else 0 -/
def andOut (S N : ℤ) : ℤ := if N ≤ S then 2 * (S - N) + 1 else 0

/-- a clipped pair in integer form: 1 when S >= c, else 0 -/
def thr (S c : ℤ) : ℤ := if c ≤ S then 1 else 0

/-- the pair of layer 6 in integer form: 1 when its gate g is at least 384, else 0 (the layer writes minus this) -/
def keepOut (g : ℤ) : ℤ := if 384 ≤ g then 1 else 0

theorem andOut_of_lt {S N : ℤ} (h : S < N) : andOut S N = 0 := by
  unfold andOut; rw [if_neg (by omega)]

theorem andOut_of_eq {S N : ℤ} (h : S = N) : andOut S N = 1 := by
  unfold andOut; rw [if_pos (by omega)]; omega

/-- an AND unit whose sum never exceeds its threshold writes 1 exactly when the sum reaches it -/
theorem andOut_le {S N : ℤ} (h : S ≤ N) : andOut S N = b2i (decide (S = N)) := by
  unfold andOut b2i
  by_cases he : S = N
  · rw [if_pos (by omega), if_pos (by simp [he])]; omega
  · rw [if_neg (by omega), if_neg (by simp [he])]

theorem andOut_nonneg (S N : ℤ) : 0 ≤ andOut S N := by
  unfold andOut; split_ifs <;> omega

theorem thr_eq (S c : ℤ) : thr S c = b2i (decide (c ≤ S)) := by
  unfold thr b2i; by_cases h : c ≤ S <;> simp [h]

/-- an AND unit whose sum never exceeds its threshold: 1 exactly when the sum reaches it -/
theorem andOut_bI {S N : ℤ} (h : S ≤ N) : andOut S N = bI (S = N) := by
  unfold andOut bI
  by_cases he : S = N
  · rw [if_pos (by omega), if_pos he]; omega
  · rw [if_neg (by omega), if_neg he]

theorem thr_bI (S c : ℤ) : thr S c = bI (c ≤ S) := rfl

theorem keepOut_bI (g : ℤ) : keepOut g = bI (384 ≤ g) := rfl

end TM.Parse.Sem
