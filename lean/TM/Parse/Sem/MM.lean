/-
TM.Parse.Sem.MM: the model's functions (TM.Parse.Sem.Model) as expressions over the roles of the layer before
(lemma P, part P5 (b)): `mroleN r` is the expression of role r after layer N, over the roles after layer N - 1 in the model's
own units (TM.Parse.Sem.DM2.roleU), and `mroleN_eval` says that it has the role's value.
-/
import TM.Parse.Sem.DM2

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse.Sem Finset

/-! ### Leaves -/

/-- N at place p -/
def pN (p : ℕ) : PE := .lf (.cls p 0)
/-- D at place p -/
def pD (p : ℕ) : PE := .lf (.cls p 1)
/-- bit b set at place p (b = 0..3) -/
def pB (p b : ℕ) : PE := .lf (.cls p (8 - 2 * b))
/-- bit b clear at place p (b = 0..3) -/
def pNB (p b : ℕ) : PE := .lf (.cls p (9 - 2 * b))
def pBR (p : ℕ) : PE := .lf (.br p)
def pOP (p : ℕ) : PE := .lf (.op p)
def pSP (p : ℕ) : PE := .lf (.sp p)
def pSG (p : ℕ) : PE := .lf (.sg p)

/-- the five columns of the class id i at place p -/
def pPat (p i : ℕ) : PE :=
  .add (.add (.add (.add (pN p) (if i.testBit 3 then pB p 3 else pNB p 3)) (if i.testBit 2 then pB p 2 else pNB p 2))
    (if i.testBit 1 then pB p 1 else pNB p 1)) (if i.testBit 0 then pB p 0 else pNB p 0)

section leaves

variable (w : ℕ → Sym) (l : ℕ)

theorem pN_eval (p : ℕ) : PE.eval (roleU w l) (pN p) = vN w p := rfl
theorem pD_eval (p : ℕ) : PE.eval (roleU w l) (pD p) = vD w p := rfl
theorem pBR_eval (p : ℕ) : PE.eval (roleU w l) (pBR p) = vBR w p := rfl
theorem pOP_eval (p : ℕ) : PE.eval (roleU w l) (pOP p) = vOP w p := rfl
theorem pSP_eval (p : ℕ) : PE.eval (roleU w l) (pSP p) = vSP w p := rfl
theorem pSG_eval (p : ℕ) : PE.eval (roleU w l) (pSG p) = vSG w p := rfl

theorem pB_eval (p b : ℕ) (hb : b < 4) : PE.eval (roleU w l) (pB p b) = vB w p b := by
  interval_cases b <;> rfl

theorem pNB_eval (p b : ℕ) (hb : b < 4) : PE.eval (roleU w l) (pNB p b) = vNB w p b := by
  interval_cases b <;> rfl

theorem pPat_eval (p i : ℕ) : PE.eval (roleU w l) (pPat p i) = patS w p i := by
  unfold pPat patS
  split_ifs <;> rfl

theorem sumR_eval (a b : ℕ) (f : ℕ → PE) :
    PE.eval (roleU w l) (.sumR a b f) = ∑ q ∈ Icc a b, PE.eval (roleU w l) (f q) := rfl

end leaves

/-! ### Layer 2 -/

def mrole2 : Role → CE
  | .bk k => .andC (.sub (pBR (k + 1)) (.sumR 1 k pBR)) 1
  | .run r => .andC (.sumR 1 r pD) r
  | .divr c => .andC (.add (.add (.sumR 1 (c - 2) pD) (pPat (c - 1) 0)) (pPat c 10)) ((c - 2 : ℕ) + 10)
  | r => .leaf r

theorem mrole2_eval (w : ℕ → Sym) (r : Role) : CE.eval (roleU w 1) (mrole2 r) = roleU w 2 r := by
  cases r with
  | bk k => rfl
  | run r => rfl
  | divr c =>
    show andOut (PE.eval (roleU w 1) (.add (.add (.sumR 1 (c - 2) pD) (pPat (c - 1) 0)) (pPat c 10))) ((c - 2 : ℕ) + 10) =
      divr w c
    simp only [PE.eval, pPat_eval]
    rfl
  | _ => rfl

end TM.Parse.Sem.MM
