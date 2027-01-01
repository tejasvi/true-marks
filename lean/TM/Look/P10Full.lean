/-
TM.Look.P10Full: **P10, the part of layer 10 in the look-up lemma** (TM.Look.Inner.P10) for the file's layer 10
(TM.Look.A10, the block data TM.Look.Data.L10.B with v40):
* rows of tokens other than MARK, YES and GIVEN stay as they are (TM.Look.P10.p10_ord, the joint paper's layer_quiet2);
* MARK rows become `Mark10` (TM.Look.P10Mk3.p10_mark);
* YES and GIVEN rows become `Yes10` with the record the network writes there: behind a MARK the definition of its line
  (TM.Look.P10Ye9.yes_after_mark), behind any other token none (TM.Look.P10Ye10.yes_after_other).
-/
import TM.Look.P10Ye10

open B16 NetSem NetSem2 TM.System1

namespace TM.Look

/-- **P10 holds for the file's layer 10** -/
theorem p10 : P10 A10 := by
  intro host rowE hH hY K hK parse T ts hsh hheld x hx
  refine ⟨fun j h1 h2 h3 => p10_ord host rowE hH K hK parse ts hsh x hx j h1 h2 h3,
    fun j hj => P10A.p10_mark host rowE hH hY K hK parse ts hsh x hx j hj, fun j hj => ?_⟩
  have hnew : q4.isNew (ts j) := by rcases hj with h | h <;> rw [h] <;> decide
  have h32 : 32 ≤ j.val := hsh.2 j hnew
  set js : Fin T := ⟨j.val - 1, by omega⟩ with hjsd
  have hjs : js.val + 1 = j.val := by simp only [hjsd]; omega
  by_cases hjm : ts js = q4.MARK
  · exact P10A.yes_after_mark host rowE hH hY K hK parse ts hsh hheld x hx j hj js hjs hjm
  · exact P10A.yes_after_other host rowE hH hY K hK parse ts hsh x hx j hj js hjs hjm

end TM.Look

#print axioms TM.Look.p10
