/-
TM.Parse.Sem.T5: the trees of layer 5's rows and of the roles after layers 4 and 5 (lemma P, part P5 (b);
TM.Parse.Sem.DS5).
-/
import TM.Parse.Sem.MD4

namespace TM.Parse.Sem.C5

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 4)
def R' : BT Role := mkT 12 (roleL 5)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 4).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 4).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 4).dn)

end TM.Parse.Sem.C5
