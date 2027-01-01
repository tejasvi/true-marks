/-
TM.Parse.Sem.MD4: the expressions of the roles after layers 4, 5, 6 and 7 over the roles after the layer before
(lemma P, part P5 (b)); TM.Parse.Sem.ME4 proves their values.
-/
import TM.Parse.Sem.MD3

namespace TM.Parse.Sem.MM

open TM.Parse.Sem

def pOPM (q : ℕ) : PE := .lf (.opm q)
def pScr (k : ℕ) : PE := .lf (.scr k)
def pT (p c : ℕ) : PE := .lf (.t p c)
def pForm (k : ℕ) : PE := .lf (.form k)
def pDist (f p : ℕ) : PE := .lf (.dist f p)
def pVend (e : ℕ) : PE := .lf (.vend e)

/-! ### Layer 4 -/

/-- the named scratch columns of layer 4 (k >= 18): the clipped pairs of the counts -/
def cScr4 (k : ℕ) : CE :=
  match k with
  | 18 => .thrC (pScr 3) 1
  | 19 => .thrC (pScr 3) 2
  | 20 => .thrC (pScr 4) 1
  | 21 => .thrC (pScr 5) 1
  | 22 => .thrC (pScr 5) 2
  | 23 => .thrC (pScr 6) 1
  | 24 => .thrC (pScr 7) 1
  | 25 => .thrC (pScr 8) 1
  | 26 => .thrC (pScr 9) 1
  | 27 => .thrC (.add (.add (.add (pScr 6) (pScr 7)) (pScr 8)) (pScr 9)) 1
  | 28 => .thrC (.sumR 1 31 pOPM) 1
  | 29 => .thrC (.sumR 1 31 pOPM) 2
  | k + 30 => if k + 1 ≤ 8 then .thrC (pScr (k + 10)) 1 else .zero
  | _ => .zero

def mrole4 : Role → CE
  | .scr k => if k < 18 then .leaf (.scr k) else cScr4 k
  | .t p c => .thrC (.sumR (p + 1) 31 pOPM) c
  | .dv i => .andC (.add (.lf (.v1 i)) (.lf .df)) 2
  | .v1 i => .sub (.leaf (.v1 i)) (.cerC (.add (pForm 6) (pForm 7)) 1 (.v1 i))
  | r => .leaf r

/-! ### Layer 5 -/

def pSlotWin (p f : ℕ) : PE := .sub (if f = 1 then .cst 1 else pT p (f - 1)) (if f ≤ 12 then pT p f else .cst 0)
def cDistN (f p : ℕ) : CE := .andC (.add (.add (.sub (.sub (.cst 1) (pD p)) (pN p)) (pBody p)) (pSlotWin p f)) 3
def cDistV (f e : ℕ) : CE := .andC (.add (pVend e) (pSlotWin e f)) 2
def cDist5 (f p : ℕ) : CE := .add (cDistN f p) (cDistV f p)

/-- the forms that need the counts -/
def cForm5k (k : ℕ) : CE :=
  match k with
  | 1 => .andC (.sub (.sub (.sub (.sub (.add (.add (.add (.add (pScr 0) (pScr 18)) (pScr 28)) (pScr 1)) (pScr 23))
      (pScr 19)) (pScr 20)) (pScr 29)) (pScr 21)) 5
  | 2 => .andC (.sub (.sub (.sub (.sub (.add (.add (.add (.add (pScr 0) (pScr 18)) (pScr 28)) (pScr 1)) (pScr 24))
      (pScr 19)) (pScr 20)) (pScr 29)) (pScr 21)) 5
  | 3 => .andC (.sub (.sub (.sub (.sub (.add (.add (.add (.add (.add (pScr 0) (pScr 18)) (pScr 28)) (pScr 2)) (pScr 25))
      (pScr 21)) (pScr 19)) (pScr 20)) (pScr 29)) (pScr 22)) 6
  | 4 => .andC (.sub (.sub (.sub (.sub (.add (.add (.add (.add (.add (pScr 0) (pScr 18)) (pScr 28)) (pScr 2)) (pScr 26))
      (pScr 21)) (pScr 19)) (pScr 20)) (pScr 29)) (pScr 22)) 6
  | 5 => .andC (.sub (.sub (.sub (.sub (.add (.add (.add (pScr 0) (pScr 18)) (pScr 28)) (pScr 1))
      (pScr 19)) (pScr 20)) (pScr 27)) (pScr 21)) 4
  | _ => .zero

def mrole5 : Role → CE
  | .dist f p => if p ≤ 31 then cDist5 f p else .leaf (.dist f p)
  | .form k => if 1 ≤ k ∧ k ≤ 5 then cForm5k k else .leaf (.form k)
  | r => .leaf r

/-! ### Layer 6 -/

def pKeepGate (f p : ℕ) : PE :=
  .sub (.add (.mulc 16384 (pDist f p)) (.mulc 512 (.sumR 1 (p - 1) (pDist f)))) (.cst 16512)

def cWS : CE :=
  .andC (.sub (.add (.add (.add (.add (.add (.add (.add (.add (pForm 0) (pForm 1)) (pForm 2)) (pForm 3)) (pForm 4))
      (pForm 5)) (pForm 6)) (pForm 7)) (pForm 8))
    (.add (.add (.add (.add (.add (.add (.add (pScr 30) (pScr 31)) (pScr 32)) (pScr 33)) (pScr 34)) (pScr 35)) (pScr 36))
      (pScr 37))) 1

def mrole6 : Role → CE
  | .dist f p => if p ≤ 31 ∧ 2 ≤ p then .sub (.leaf (.dist f p)) (.keepC (pKeepGate f p)) else .leaf (.dist f p)
  | .wf => cWS
  | .v2 i => .sub (.leaf (.v2 i)) (.cerC (.sub (.mulc (-1) (pForm 3)) (pForm 4)) 0 (.v2 i))
  | r => .leaf r

/-! ### Layer 7 -/

def cNumber (f : ℕ) : CE := .sumR 1 31 fun e => .andC (.add (pDist f e) (pD e)) 2
def cHas (f : ℕ) : CE := .sumR 1 31 fun e => .andC (.add (pDist f e) (.sub (.sub (.cst 1) (pN e)) (pD e))) 2
def cValF (f j b : ℕ) : CE :=
  .sumR 1 31 fun e => if endOk f e ∧ j ≤ 8 ∧ e + j + 2 * f ≤ 30 then
    .andC (.add (.add (pDist f e) (.sumR e (e + j) pD)) (pB (e + j) b)) ((j + 3 : ℕ) : ℤ) else .zero
def cMinus (s : ℕ) : CE :=
  .sumR 1 31 fun q => .andC (.sub (.add (.add (.add (.add (pForm 5) (pOPM q)) (pPat q 3)) (.sumR 1 31 (pDist s)))
    (if s = 2 then .cst 1 else pT q (s - 2))) (pT q (s - 1))) 9
def cDist7def (f : ℕ) : CE := .andC (.mulc (-1) (.sumR 1 31 (pDist f))) 0

def mrole7 : Role → CE
  | .dist f p => if p ≤ 31 then .leaf (.dist f p) else cDist7def f
  | .number s => cNumber s
  | .minus s => cMinus s
  | .value s i => cValF s (i / 4) (i % 4)
  | .has s => cHas s
  | r => .leaf r

end TM.Parse.Sem.MM
