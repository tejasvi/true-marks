/-
TM.Parse.Sem.Test.L17: tests of part 1 of P5 (layers 1-7 as predicates of the window).
* the axioms of the main statements;
* a concrete window, the line `x = a + 7 = 9` behind a break: the predicates of the layers, evaluated by the kernel, against
  the integer model of the build (so a wrong characterization would show here as a failed `decide`).
-/
import TM.Parse.Sem.L67

namespace TM.Parse.Sem.Test

open TM.Parse.Sem

/-- the window of `\n x = a + 7 = 9 <MARK>`: places 1..11 = 9, ␣, ␣=, 7, ␣, ␣+, ␣a, ␣=, x, break, other -/
def w1 : ℕ → Sym
  | 1 => .dig 9
  | 2 => .sp
  | 3 => .eq
  | 4 => .dig 7
  | 5 => .sp
  | 6 => .pl
  | 7 => .sn 0
  | 8 => .eq
  | 9 => .pn 22
  | 10 => .br
  | _ => .oth

-- the integer model (layer 2): the line starts at place 9
example : bk w1 9 = 1 := by decide
example : bk w1 8 = 0 := by decide
-- the characterization agrees
example : isStart w1 9 := by decide
example : ¬ isStart w1 8 := by decide
-- the operator + at place 6 lies in the body
example : opm w1 6 = 1 := by decide
example : opmP w1 6 := by decide
-- VEND at place 4 (the operand 7), none at place 1 (the written value)
example : vendP w1 4 := by decide
example : ¬ vendP w1 1 := by decide
-- the form sum, no bad neighbour, WS
example : fSumP w1 := by decide
example : noBP w1 := by decide
example : formsP w1 := by decide

end TM.Parse.Sem.Test

#print axioms TM.Parse.Sem.bk_eq
#print axioms TM.Parse.Sem.divr_eq
#print axioms TM.Parse.Sem.v1L3_eq
#print axioms TM.Parse.Sem.e1_eq
#print axioms TM.Parse.Sem.e2_eq
#print axioms TM.Parse.Sem.fLt_eq
#print axioms TM.Parse.Sem.cnt_eq
#print axioms TM.Parse.Sem.bp7_eq
#print axioms TM.Parse.Sem.vend_eq
#print axioms TM.Parse.Sem.v1L4_eq
#print axioms TM.Parse.Sem.dist5_eq
#print axioms TM.Parse.Sem.fProduct_eq
#print axioms TM.Parse.Sem.fSum_eq
#print axioms TM.Parse.Sem.dist6_eq
#print axioms TM.Parse.Sem.forms_eq
#print axioms TM.Parse.Sem.ws_eq
#print axioms TM.Parse.Sem.v2L6_eq
#print axioms TM.Parse.Sem.valF_eq
#print axioms TM.Parse.Sem.minusS_eq
