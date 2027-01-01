/-
TM.Parse.Sem.Model: the whole-number functions that the units of layers 1-9 compute at a MARK, as functions of the window
(lemma P, part P5).  Each definition is one unit family of a/lookup/build_layers.py (the final build of 2026-12-31 23:49,
a/FILE_LAYERS_1_15.sha256), with its terms, its constant and its threshold as built; the values of the earlier layers enter as
the earlier definitions.  Codes are in units of 2^-14 (the payload: DF, DB and DV, in units of 2^-6).

`w p` is the symbol at place p (p = 1..32).  Notation of the build: N = CLS[p][0] (a non-digit skeleton class), D = CLS[p][1]
(a digit), b / nb = the bit columns, BR / OP / SP / SG = the break, operator, space and sign flags.
-/
import TM.Parse.Sem.Basic

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-! ## Layer 1: the class units (960) and the flags -/

/-- N at place p: a non-digit skeleton class -/
def vN (p : ℕ) : ℤ := bI ((w p).isN = true)
/-- D at place p: a digit -/
def vD (p : ℕ) : ℤ := bI ((w p).isDig = true)
/-- the column of bit b set, at place p -/
def vB (p b : ℕ) : ℤ := bI ((w p).bitOf b = true)
/-- the column of bit b clear, at place p -/
def vNB (p b : ℕ) : ℤ := bI ((w p).nbitOf b = true)
/-- the break flag at place p -/
def vBR (p : ℕ) : ℤ := bI (w p = .br)
/-- the operator flag at place p (places 1..31) -/
def vOP (p : ℕ) : ℤ := bI ((w p).isOp = true)
/-- the space flag at place p (phase B) -/
def vSP (p : ℕ) : ℤ := bI (w p = .sp)
/-- the sign flag at place p (phase B; not the comma) -/
def vSG (p : ℕ) : ℤ := bI ((w p).isSg = true)

/-- the five columns that all hold 1 exactly when place p holds the non-digit class id (`pattern` of the build) -/
def patS (p i : ℕ) : ℤ :=
  vN w p + (if i.testBit 3 then vB w p 3 else vNB w p 3) + (if i.testBit 2 then vB w p 2 else vNB w p 2) +
    (if i.testBit 1 then vB w p 1 else vNB w p 1) + (if i.testBit 0 then vB w p 0 else vNB w p 0)

/-- the sum of f over the places a..b -/
def sumP (f : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ q ∈ Icc a b, f q

/-! ## Layer 2: line start, digit runs, the comma of // and % -/

/-- Bk[k], k = 1..31: a break at k + 1 and none at 1..k -/
def bk (k : ℕ) : ℤ := andOut (vBR w (k + 1) - sumP (vBR w) 1 k) 1
/-- RUN[r], r = 1..10: digits at 1..r -/
def run (r : ℕ) : ℤ := andOut (sumP (vD w) 1 r) r
/-- DIVR[c], c = 3..11: digits at 1..c-2, the space at c-1, the comma at c -/
def divr (c : ℕ) : ℤ := andOut (sumP (vD w) 1 (c - 2) + patS w (c - 1) 0 + patS w c 10) ((c - 2 : ℕ) + 10)

/-- the line starts at k + 2 or later: sum of Bk[k'] over k' = p+2..31 (`body` of the build) -/
def body (p : ℕ) : ℤ := sumP (bk w) (p + 2) 31
/-- the sum of all DIVR -/
def divrAll : ℤ := sumP (divr w) 3 11

/-! ## Layer 3 -/

/-- OPm[q], q = 1..31: an operator at q inside the body -/
def opm (q : ℕ) : ℤ := andOut (vOP w q + body w q) 2
/-- DF (in units of 2^-6): the first sign is ␣= and the line has at least four tokens -/
def df : ℤ := sumP (fun k => andOut (bk w k + patS w (k - 1) 1) 6) 4 31
/-- slot 0's default distance: no line start -/
def d0def : ℤ := andOut (-sumP (bk w) 1 31) 0
/-- V1 bit (j, b) from the units place: the written value at places 1..j+1, no DIVR -/
def v1a (j b : ℕ) : ℤ := andOut (run w (j + 1) + vB w (j + 1) b - divrAll w) 2
/-- V2 bit (j, b): the value at places 1..j+1 with a DIVR -/
def v2a (j b : ℕ) : ℤ := andOut (run w (j + 1) + vB w (j + 1) b + divrAll w) 3
/-- V1 bit (j, b) of the value in front of the comma at c: DIVR[c], digits at c+1..c+1+j -/
def v1b (j b c : ℕ) : ℤ := andOut (divr w c + vB w (c + 1 + j) b + sumP (vD w) (c + 1) (c + 1 + j)) (2 + (j + 1 : ℕ))
/-- V1 bit (j, b) after layer 3 (the units c with c + 1 + j <= 32) -/
def v1L3 (j b : ℕ) : ℤ := v1a w j b + ∑ c ∈ Icc 3 11, (if c + 1 + j ≤ 32 then v1b w j b c else 0)
/-- S0EQ: the line's first sign is ␣= -/
def s0eq : ℤ := sumP (fun k => andOut (bk w k + patS w (k - 1) 1) 6) 3 31
/-- E1: the line ends with ␣= ␣ d^n -/
def e1 : ℤ := sumP (fun n => andOut (sumP (vD w) 1 n + vSP w (n + 1) + patS w (n + 2) 1) (n + 6 : ℕ)) 1 9
/-- one unit of E2: DIVR[c], digits at c+1..c+a, the space at c+a+1, ␣= at c+a+2 -/
def e2u (c a : ℕ) : ℤ :=
  andOut (divr w c + sumP (vD w) (c + 1) (c + a) + vSP w (c + a + 1) + patS w (c + a + 2) 1) (a + 7 : ℕ)
/-- E2: the line ends with ␣= ␣ d^a , ␣ d^b -/
def e2 : ℤ := ∑ c ∈ Icc 3 11, ∑ a ∈ Icc 1 9, (if c + a + 2 ≤ 31 then e2u w c a else 0)
/-- the n-digit forms NAME sid ␣ d^n (sid = 1 given, 8 <, 9 >) -/
def formN (sid n : ℕ) : ℤ :=
  andOut (bk w (n + 3) + sumP (vD w) 1 n + vSP w (n + 1) + patS w (n + 2) sid) (n + 7 : ℕ)
/-- the three-token forms NAME sid X with X no skeleton token (sid = 1 =, 8 <, 9 >) -/
def form3 (sid : ℕ) : ℤ := andOut (bk w 3 + patS w 2 sid + (1 - vN w 1 - vD w 1)) 7
/-- form given after layer 3 -/
def fGiven : ℤ := sumP (formN w 1) 1 9
/-- form < after layer 3 -/
def fLt : ℤ := sumP (formN w 8) 1 9 + form3 w 8
/-- form > after layer 3 -/
def fGt : ℤ := sumP (formN w 9) 1 9 + form3 w 9
/-- form = (NAME ␣= ␣NAME) after layer 3 -/
def fEq : ℤ := form3 w 1
/-- the count of the body's signs of class id -/
def cnt (i : ℕ) : ℤ := sumP (fun p => andOut (body w p + patS w p i) 6) 1 29
/-- BP1: a sign not followed by a space or a name -/
def bp1 : ℤ := sumP (fun p => andOut (body w p + vSG w (p + 1) + (vN w p + vD w p - vSP w p)) 3) 1 29
/-- BP2: a space not followed by a digit -/
def bp2 : ℤ := sumP (fun p => andOut (body w p + vSP w (p + 1) + (1 - vD w p)) 3) 1 29
/-- BP3: a digit followed by a space or a name -/
def bp3 : ℤ := sumP (fun p => andOut (body w p + vD w (p + 1) + (1 + vSP w p - vN w p - vD w p)) 3) 1 29
/-- BP4: a name followed by a digit, a space or a name -/
def bp4 : ℤ := sumP (fun p => andOut (body w p + (1 - vN w (p + 1) - vD w (p + 1)) + (1 + vSP w p - vN w p)) 3) 1 29
/-- BP5: a comma not followed by a space -/
def bp5 : ℤ := sumP (fun p => andOut (body w p + patS w (p + 1) 10 + (1 - vSP w p)) 7) 1 29
/-- BP6: a comma behind a non-digit -/
def bp6 : ℤ := sumP (fun p => andOut (body w p + patS w p 10 + (1 - vD w (p + 1))) 7) 1 29
/-- BP7: a leading zero (a space, the digit 0, a digit) -/
def bp7 : ℤ :=
  sumP (fun p => andOut (body w p + vSP w (p + 1) + (vD w p + vNB w p 3 + vNB w p 2 + vNB w p 1 + vNB w p 0) + vD w (p - 1)) 8)
    2 29
/-- BP8: ten digits in a row inside the line -/
def bp8 : ℤ := sumP (fun p => andOut (sumP (bk w) (p + 10) 31 + sumP (vD w) p (p + 9)) 11) 1 21
/-- the digits e..e+n-1 and the space at e+n (`base` of VEND) -/
def vbase (e n : ℕ) : ℤ := sumP (vD w) e (e + n - 1) + vSP w (e + n)
/-- VEND, case 1: an operator in the body in front of the value -/
def vend1 (e n : ℕ) : ℤ :=
  if e + n + 3 ≤ 31 then
    (if e = 1 then andOut (vbase w e n + vOP w (e + n + 1) + sumP (bk w) (e + n + 3) 31) (n + 3 : ℕ)
     else andOut (vbase w e n + vOP w (e + n + 1) + sumP (bk w) (e + n + 3) 31 + (1 - vD w (e - 1))) (n + 4 : ℕ))
  else 0
/-- VEND, case 2: the line's first sign is sid (8 <, 9 >) in front of the value -/
def vend2 (e n sid : ℕ) : ℤ :=
  if e + n + 2 ≤ 31 then
    (if e = 1 then andOut (vbase w e n + bk w (e + n + 2) + patS w (e + n + 1) sid) (n + 7 : ℕ)
     else andOut (vbase w e n + bk w (e + n + 2) + patS w (e + n + 1) sid + (1 - vD w (e - 1))) (n + 8 : ℕ))
  else 0
/-- VEND, case 3: the line's first sign is ␣= in front of the value, an operator after it -/
def vend3 (e n : ℕ) : ℤ :=
  if e + n + 2 ≤ 31 ∧ 2 ≤ e then
    andOut (vbase w e n + bk w (e + n + 2) + patS w (e + n + 1) 1 + vOP w (e - 1)) (n + 8 : ℕ)
  else 0
/-- VEND[e], e = 1..31: a VALUE operand ends at place e -/
def vend (e : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 9, (if e + n + 1 ≤ 31 then vend1 w e n + vend2 w e n 8 + vend2 w e n 9 + vend3 w e n else 0)

/-! ## Layer 4 -/

/-- the operators in the body left of place p -/
def opsLeft (p : ℕ) : ℤ := sumP (opm w) (p + 1) 31
/-- T[p][c], p = 1..31, c = 1..12: at least c operators left of p -/
def tT (p c : ℕ) : ℤ := thr (opsLeft w p) c
/-- DV bit i (in units of 2^-6): the V1 bit of layer 3 on a line that defines a name -/
def dvL4 (j b : ℕ) : ℤ := andOut (v1L3 w j b + df w) 2
/-- V1 after layer 4: erased on < and > -/
def v1L4 (j b : ℕ) : ℤ := v1L3 w j b - andOut (fLt w + fGt w) 1 * v1L3 w j b
/-- the sum of all OPm -/
def opmAll : ℤ := sumP (opm w) 1 31
def tEQB1 : ℤ := thr (cnt w 1) 1
def tEQB2 : ℤ := thr (cnt w 1) 2
def tLTGT1 : ℤ := thr (cnt w 8 + cnt w 9) 1
def tCM1 : ℤ := thr (cnt w 10) 1
def tCM2 : ℤ := thr (cnt w 10) 2
def tTI1 : ℤ := thr (cnt w 4) 1
def tDV1 : ℤ := thr (cnt w 5) 1
def tFD1 : ℤ := thr (cnt w 6) 1
def tMO1 : ℤ := thr (cnt w 7) 1
def tOTH1 : ℤ := thr (cnt w 4 + cnt w 5 + cnt w 6 + cnt w 7) 1
def tOP1 : ℤ := thr (opmAll w) 1
def tOP2 : ℤ := thr (opmAll w) 2
/-- T_BPr -/
def tBP : ℕ → ℤ
  | 1 => thr (bp1 w) 1
  | 2 => thr (bp2 w) 1
  | 3 => thr (bp3 w) 1
  | 4 => thr (bp4 w) 1
  | 5 => thr (bp5 w) 1
  | 6 => thr (bp6 w) 1
  | 7 => thr (bp7 w) 1
  | 8 => thr (bp8 w) 1
  | _ => 0

/-! ## Layer 5 -/

/-- the slot window of a place: T[p][f-1] - T[p][f] with T[p][0] = 1 and no upper term for f = 13 -/
def slotWin (p f : ℕ) : ℤ :=
  (if f = 1 then 1 else tT w p (f - 1)) - (if f ≤ 12 then tT w p f else 0)
/-- DIST[f][p] from a name operand: place p holds no skeleton token, in the body, with f - 1 operators left of it -/
def distN (f p : ℕ) : ℤ := andOut ((1 - vD w p - vN w p) + body w p + slotWin w p f) 3
/-- DIST[f][e] from a VALUE operand ending at e -/
def distV (f e : ℕ) : ℤ := andOut (vend w e + slotWin w e f) 2
/-- DIST[f][p] after layer 5 (p = 1..31) -/
def dist5 (f p : ℕ) : ℤ := distN w f p + distV w f p
/-- the forms that need the counts, after layer 5 -/
def fProduct : ℤ := andOut (s0eq w + tEQB1 w + tOP1 w + e1 w + tTI1 w - tEQB2 w - tLTGT1 w - tOP2 w - tCM1 w) 5
def fExact : ℤ := andOut (s0eq w + tEQB1 w + tOP1 w + e1 w + tDV1 w - tEQB2 w - tLTGT1 w - tOP2 w - tCM1 w) 5
def fQuot : ℤ :=
  andOut (s0eq w + tEQB1 w + tOP1 w + e2 w + tFD1 w + tCM1 w - tEQB2 w - tLTGT1 w - tOP2 w - tCM2 w) 6
def fRem : ℤ :=
  andOut (s0eq w + tEQB1 w + tOP1 w + e2 w + tMO1 w + tCM1 w - tEQB2 w - tLTGT1 w - tOP2 w - tCM2 w) 6
def fSum : ℤ := andOut (s0eq w + tEQB1 w + tOP1 w + e1 w - tEQB2 w - tLTGT1 w - tOTH1 w - tCM1 w) 4

/-! ## Layer 6 -/

/-- the gate of the pair that clears DIST[f][p] when a place nearer the MARK has the same slot -/
def keepGate (f p : ℕ) : ℤ := 16384 * dist5 w f p + 512 * sumP (dist5 w f) 1 (p - 1) - 16512
/-- DIST[f][p] after layer 6 (p = 1..31) -/
def dist6 (f p : ℕ) : ℤ := if 2 ≤ p then dist5 w f p - keepOut (keepGate w f p) else dist5 w f p
/-- the nine forms, in the interface's order -/
def forms : ℤ := fGiven w + fProduct w + fExact w + fQuot w + fRem w + fSum w + fLt w + fGt w + fEq w
/-- WS into the WF column: exactly one form and no bad neighbour -/
def ws : ℤ := andOut (forms w - (tBP w 1 + tBP w 2 + tBP w 3 + tBP w 4 + tBP w 5 + tBP w 6 + tBP w 7 + tBP w 8)) 1
/-- V2 after layer 6: erased off // and % -/
def v2L6 (j b : ℕ) : ℤ := v2a w j b - andOut (-fQuot w - fRem w) 0 * v2a w j b

/-! ## Layer 7 -/

/-- the default distance 32 of slot f: no place 1..31 -/
def dist7def (f : ℕ) : ℤ := andOut (-sumP (dist6 w f) 1 31) 0
/-- number.f -/
def numberF (f : ℕ) : ℤ := sumP (fun e => andOut (dist6 w f e + vD w e) 2) 1 31
/-- HASNAME_f -/
def hasF (f : ℕ) : ℤ := sumP (fun e => andOut (dist6 w f e + (1 - vN w e - vD w e)) 2) 1 31
/-- the places a VALUE operand of slot f can end at: 1 (slot 1 only) and 4..30-2f -/
abbrev endOk (f e : ℕ) : Prop := (f = 1 ∧ e = 1) ∨ (4 ≤ e ∧ e + 2 * f ≤ 30)
/-- the BCD bit (j, b) of slot f -/
def valF (f j b : ℕ) : ℤ :=
  sumP (fun e => if endOk f e ∧ j ≤ 8 ∧ e + j + 2 * f ≤ 30 then
      andOut (dist6 w f e + sumP (vD w) e (e + j) + vB w (e + j) b) (j + 3 : ℕ) else 0) 1 31
/-- slot s is used: it has a place 1..31 -/
def usedS (s : ℕ) : ℤ := sumP (dist6 w s) 1 31
/-- minus.s, s = 2..13 -/
def minusS (s : ℕ) : ℤ :=
  sumP (fun q => andOut (fSum w + opm w q + patS w q 3 + usedS w s + (if s = 2 then 1 else tT w q (s - 2)) - tT w q (s - 1)) 9)
    1 31

end TM.Parse.Sem
