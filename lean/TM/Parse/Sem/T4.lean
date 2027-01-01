/-
TM.Parse.Sem.T4: the trees of layer 4's rows and of the roles after layers 3 and 4 (lemma P, part P5 (b);
TM.Parse.Sem.DS4).
-/
import TM.Parse.Sem.MD4

namespace TM.Parse.Sem.C4

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 3)
def R' : BT Role := mkT 12 (roleL 4)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 3).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 3).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 3).dn)

end TM.Parse.Sem.C4
