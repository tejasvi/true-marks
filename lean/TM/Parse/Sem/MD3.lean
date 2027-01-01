/-
TM.Parse.Sem.MD3: the expressions of the roles after layer 3 over the roles after layer 2 (lemma P, part P5 (b));
TM.Parse.Sem.ME3 proves their values.
-/
import TM.Parse.Sem.MM

namespace TM.Parse.Sem.MM

open TM.Parse.Sem

/-! ### Leaves of layers 2-6 -/

def pBK (k : ℕ) : PE := .lf (.bk k)
def pRun (r : ℕ) : PE := .lf (.run r)
def pDivr (c : ℕ) : PE := .lf (.divr c)
/-- the line starts at p + 2 or later -/
def pBody (p : ℕ) : PE := .sumR (p + 2) 31 pBK
/-- the sum of all DIVR -/
def pDivrAll : PE := .sumR 3 11 pDivr

/-! ### Layer 3 -/

def cOpm (q : ℕ) : CE := .andC (.add (pOP q) (pBody q)) 2
def cDF : CE := .sumR 4 31 fun k => .andC (.add (pBK k) (pPat (k - 1) 1)) 6
def cD0 : CE := .andC (.mulc (-1) (.sumR 1 31 pBK)) 0
def cV1a (j b : ℕ) : CE := .andC (.sub (.add (pRun (j + 1)) (pB (j + 1) b)) pDivrAll) 2
def cV2a (j b : ℕ) : CE := .andC (.add (.add (pRun (j + 1)) (pB (j + 1) b)) pDivrAll) 3
def cV1b (j b c : ℕ) : CE :=
  .andC (.add (.add (pDivr c) (pB (c + 1 + j) b)) (.sumR (c + 1) (c + 1 + j) pD)) (2 + ((j + 1 : ℕ) : ℤ))
def cV1L3 (j b : ℕ) : CE := .add (cV1a j b) (.sumR 3 11 fun c => if c + 1 + j ≤ 32 then cV1b j b c else .zero)
def cS0eq : CE := .sumR 3 31 fun k => .andC (.add (pBK k) (pPat (k - 1) 1)) 6
def cE1 : CE :=
  .sumR 1 9 fun n => .andC (.add (.add (.sumR 1 n pD) (pSP (n + 1))) (pPat (n + 2) 1)) ((n + 6 : ℕ) : ℤ)
def cE2u (c a : ℕ) : CE :=
  .andC (.add (.add (.add (pDivr c) (.sumR (c + 1) (c + a) pD)) (pSP (c + a + 1))) (pPat (c + a + 2) 1)) ((a + 7 : ℕ) : ℤ)
def cE2 : CE := .sumR 3 11 fun c => .sumR 1 9 fun a => if c + a + 2 ≤ 31 then cE2u c a else .zero
def cFormN (sid n : ℕ) : CE :=
  .andC (.add (.add (.add (pBK (n + 3)) (.sumR 1 n pD)) (pSP (n + 1))) (pPat (n + 2) sid)) ((n + 7 : ℕ) : ℤ)
def cForm3 (sid : ℕ) : CE := .andC (.add (.add (pBK 3) (pPat 2 sid)) (.sub (.sub (.cst 1) (pN 1)) (pD 1))) 7
def cFGiven : CE := .sumR 1 9 (cFormN 1)
def cFLt : CE := .add (.sumR 1 9 (cFormN 8)) (cForm3 8)
def cFGt : CE := .add (.sumR 1 9 (cFormN 9)) (cForm3 9)
def cFEq : CE := cForm3 1
def cCnt (i : ℕ) : CE := .sumR 1 29 fun p => .andC (.add (pBody p) (pPat p i)) 6
def cBP1 : CE := .sumR 1 29 fun p => .andC (.add (.add (pBody p) (pSG (p + 1))) (.sub (.add (pN p) (pD p)) (pSP p))) 3
def cBP2 : CE := .sumR 1 29 fun p => .andC (.add (.add (pBody p) (pSP (p + 1))) (.sub (.cst 1) (pD p))) 3
def cBP3 : CE :=
  .sumR 1 29 fun p => .andC (.add (.add (pBody p) (pD (p + 1))) (.sub (.sub (.add (.cst 1) (pSP p)) (pN p)) (pD p))) 3
def cBP4 : CE :=
  .sumR 1 29 fun p =>
    .andC (.add (.add (pBody p) (.sub (.sub (.cst 1) (pN (p + 1))) (pD (p + 1)))) (.sub (.add (.cst 1) (pSP p)) (pN p))) 3
def cBP5 : CE := .sumR 1 29 fun p => .andC (.add (.add (pBody p) (pPat (p + 1) 10)) (.sub (.cst 1) (pSP p))) 7
def cBP6 : CE := .sumR 1 29 fun p => .andC (.add (.add (pBody p) (pPat p 10)) (.sub (.cst 1) (pD (p + 1)))) 7
def cBP7 : CE :=
  .sumR 2 29 fun p =>
    .andC (.add (.add (.add (pBody p) (pSP (p + 1)))
      (.add (.add (.add (.add (pD p) (pNB p 3)) (pNB p 2)) (pNB p 1)) (pNB p 0))) (pD (p - 1))) 8
def cBP8 : CE := .sumR 1 21 fun p => .andC (.add (.sumR (p + 10) 31 pBK) (.sumR p (p + 9) pD)) 11
def pVbase (e n : ℕ) : PE := .add (.sumR e (e + n - 1) pD) (pSP (e + n))
def cVend1 (e n : ℕ) : CE :=
  if e + n + 3 ≤ 31 then
    (if e = 1 then .andC (.add (.add (pVbase e n) (pOP (e + n + 1))) (.sumR (e + n + 3) 31 pBK)) ((n + 3 : ℕ) : ℤ)
     else .andC (.add (.add (.add (pVbase e n) (pOP (e + n + 1))) (.sumR (e + n + 3) 31 pBK)) (.sub (.cst 1) (pD (e - 1))))
       ((n + 4 : ℕ) : ℤ))
  else .zero
def cVend2 (e n sid : ℕ) : CE :=
  if e + n + 2 ≤ 31 then
    (if e = 1 then .andC (.add (.add (pVbase e n) (pBK (e + n + 2))) (pPat (e + n + 1) sid)) ((n + 7 : ℕ) : ℤ)
     else .andC (.add (.add (.add (pVbase e n) (pBK (e + n + 2))) (pPat (e + n + 1) sid)) (.sub (.cst 1) (pD (e - 1))))
       ((n + 8 : ℕ) : ℤ))
  else .zero
def cVend3 (e n : ℕ) : CE :=
  if e + n + 2 ≤ 31 ∧ 2 ≤ e then
    .andC (.add (.add (.add (pVbase e n) (pBK (e + n + 2))) (pPat (e + n + 1) 1)) (pOP (e - 1))) ((n + 8 : ℕ) : ℤ)
  else .zero
def cVend (e : ℕ) : CE :=
  .sumR 1 9 fun n => if e + n + 1 ≤ 31 then .add (.add (.add (cVend1 e n) (cVend2 e n 8)) (cVend2 e n 9)) (cVend3 e n)
    else .zero

/-- the named scratch columns of layer 3 (k < 18) -/
def cScr3 (k : ℕ) : CE :=
  match k with
  | 0 => cS0eq | 1 => cE1 | 2 => cE2
  | 3 => cCnt 1 | 4 => .add (cCnt 8) (cCnt 9) | 5 => cCnt 10 | 6 => cCnt 4 | 7 => cCnt 5 | 8 => cCnt 6 | 9 => cCnt 7
  | 10 => cBP1 | 11 => cBP2 | 12 => cBP3 | 13 => cBP4 | 14 => cBP5 | 15 => cBP6 | 16 => cBP7 | 17 => cBP8
  | _ => .zero

/-- the form flags of layer 3 (given, <, >, =) -/
def cForm3k (k : ℕ) : CE :=
  match k with
  | 0 => cFGiven | 6 => cFLt | 7 => cFGt | _ => cFEq

def mrole3 : Role → CE
  | .opm q => cOpm q
  | .d0 => cD0
  | .scr k => cScr3 k
  | .vend e => cVend e
  | .form k => cForm3k k
  | .v1 i => cV1L3 (i / 4) (i % 4)
  | .v2 i => cV2a (i / 4) (i % 4)
  | .df => cDF
  | r => .leaf r

end TM.Parse.Sem.MM
