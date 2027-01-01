/-
TM.Parse.Sem.Model89: the whole-number functions that layers 8 and 9 compute at a MARK, as functions of the window (lemma P,
part P5), in the form of TM.Parse.IntModel (the name units fire as `firedS` says).

Slot s has 32 selection columns (TM.Parse.Feat.selCols): for slot 0 Bk[1..31] and DIST0_default, for slot s >= 1 DIST[s][1..32].
After layer 7 they hold the codes `selVal w s i` (i = 1..32).  The name unit of slot s and token t fires when the flag (the sum
of the first 31 codes) is 1 and the token at the selected place (the first code 1) is t; the tokens of slot 0 are the plain
forms of the 474 names, those of the slots 1..13 the spaced forms, and the unit of name n writes name.s = 1 and the slot code
+1 / -1 for the bits 1 / 0 of n's code word.  Layer 9 also writes DB[b] = slot 0's code bit on a line that defines a name.
-/
import TM.Parse.Sem.Model
import TM.Q4Data

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-- the code of selection column i (i = 1..32) of slot s after layer 7 -/
def selVal (s i : ℕ) : ℤ :=
  if s = 0 then (if i ≤ 31 then bk w i else d0def w)
  else (if i ≤ 31 then dist6 w s i else dist7def w s)

/-- the 32 selection codes of slot s after layer 7, in the order of TM.Parse.Feat.selCols -/
def selVals (s : ℕ) : List ℤ := (List.range 32).map fun i => selVal w s (i + 1)

/-- the flag of slot s (TM.Parse.IntModel.flag): the sum of its first 31 selection codes -/
def flagM (s : ℕ) : ℤ := ((selVals w s).take 31).sum

/-- the place slot s selects (TM.Parse.IntModel.selPlace): the position of the first code 1, else 32 -/
def selM (s : ℕ) : ℕ := (((selVals w s).findIdx? fun v => v == 1).map (· + 1)).getD 32

/-- the name that the name units of slot s read: at the selected place, when the flag is 1, a name in its plain form (slot 0)
or in its spaced form (slots 1..13) -/
def nameOfM (s : ℕ) : Option (Fin 474) :=
  if flagM w s = 1 then
    match w (selM w s) with
    | .pn n => if s = 0 then some n else none
    | .sn n => if s = 0 then none else some n
    | _ => none
  else none

/-- bit b of the code word of name n (TM.Interface.codeBit) -/
def codeBitN (n : Fin 474) (b : ℕ) : Bool := (Q4.nameCode.getD n.val []).getD b false

/-- name.s after the slot layer of s -/
def nameM (s : ℕ) : ℤ := bI ((nameOfM w s).isSome = true)

/-- the slot code of bit b of slot s: +1 / -1 for the bits 1 / 0 of the name's code word, 0 without a name -/
def scM (s b : ℕ) : ℤ :=
  match nameOfM w s with
  | some n => if codeBitN n b then 1 else -1
  | none => 0

/-- DB bit b (in units of 2^-6): slot 0's code bit b is 1 on a line that defines a name (layer 9) -/
def dbM (b : ℕ) : ℤ := andOut (scM w 0 b + df w) 2

end TM.Parse.Sem
