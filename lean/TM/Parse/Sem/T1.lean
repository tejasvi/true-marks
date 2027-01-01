/-
TM.Parse.Sem.T1: the trees of layer 1's rows, of the roles after layers 0 and 1, of the feature table featL1 and of the head
output columns (lemma P, part P5 (b); TM.Parse.Sem.DS1).
-/
import TM.Parse.Sem.MH1

namespace TM.Parse.Sem.C1

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 0)
def R' : BT Role := mkT 12 (roleL 1)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 0).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 0).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 0).dn)
def FT : BT (ℕ × ℕ) := mkT 14 (featL1.map fun e => (e.1, e.2))
def HT : BT Unit := mkT 12 ((hcols (BsQ 0)).map fun c => (c, ()))
/-- the head output columns, by the tree -/
def hm (c : ℕ) : Bool := if c < 2 ^ 12 then (HT.get c).isSome else false

end TM.Parse.Sem.C1
