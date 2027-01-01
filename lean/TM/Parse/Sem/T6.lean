/-
TM.Parse.Sem.T6: the trees of layer 6's rows and of the roles after layers 5 and 6 (lemma P, part P5 (b);
TM.Parse.Sem.DS6).
-/
import TM.Parse.Sem.MD4

namespace TM.Parse.Sem.C6

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 5)
def R' : BT Role := mkT 12 (roleL 6)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 5).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 5).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 5).dn)

end TM.Parse.Sem.C6
