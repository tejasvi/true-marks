/-
TM.Parse.Slot.Test.SlotTest: checks of the slot step's definitions on concrete inputs (kernel-evaluated examples).
* the selected place and the flag of a slot: a code 1 at the third selection column of slot 0 selects place 3 with flag 1; no
  code selects place 32 with flag 0; the default column (the 32nd) selects place 32 with flag 0;
* onehot_idx finds the code's index;
* the library query of distance d is the bits Q1.qy[d - 1];
* the axioms of the main theorems.
-/
import TM.Parse.Slot.Step

namespace TM.Parse.Slot.Test

open TM.Parse TM.Parse.Slot

/-- a code 1 at the third selection column of slot 0 -/
def z3 : ℕ → ℤ := fun c => if c = (selCols.getD 0 []).getD 2 0 then 1 else 0

example : selPlace z3 0 = 3 := by decide
example : flag z3 0 = 1 := by decide
example : selPlace (fun _ => 0) 0 = 32 := by decide
example : flag (fun _ => 0) 0 = 0 := by decide

/-- a code 1 at the default column (the 32nd) of slot 0 -/
def zd : ℕ → ℤ := fun c => if c = (selCols.getD 0 []).getD 31 0 then 1 else 0

example : selPlace zd 0 = 32 := by decide
example : flag zd 0 = 0 := by decide

/-- a code 1 at the fifth selection column of slot 9 (layer 9's slot 2) -/
def z9 : ℕ → ℤ := fun c => if c = (selCols.getD 9 []).getD 4 0 then 1 else 0

example : selPlace z9 9 = 5 := by decide
example : SelOK z9 9 := by
  constructor
  · intro c _; unfold z9; split_ifs <;> simp
  · decide

/-- onehot_idx finds the index of the code -/
example : ∃ k < (selCols.getD 0 []).length, z3 ((selCols.getD 0 []).getD k 0) = 1 ∧
    (∀ k' < (selCols.getD 0 []).length, k' ≠ k → z3 ((selCols.getD 0 []).getD k' 0) = 0) ∧
    (selCols.getD 0 []).findIdx? (fun c => z3 c == 1) = some k :=
  onehot_idx z3 (selCols.getD 0 []) (fun c _ => by unfold z3; split_ifs <;> simp) (by decide)

/-- the library query of distance 3 -/
example : QvL 2 = fun f => (B16.val (Cert.bv ((Q1.qy.getD 2 []).getD (Cert.flatF f) 0))) := rfl

end TM.Parse.Slot.Test

#print axioms TM.Parse.Slot.step_slot
#print axioms TM.Parse.Slot.head_slot
#print axioms TM.Parse.Slot.norm_slot
#print axioms TM.Parse.Slot.layer_mark
#print axioms TM.Parse.Slot.mlp_modelT
