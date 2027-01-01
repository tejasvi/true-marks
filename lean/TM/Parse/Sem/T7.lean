/-
TM.Parse.Sem.T7: the trees of layer 7's rows and of the roles after layers 6 and 7 (lemma P, part P5 (b);
TM.Parse.Sem.DS7).
-/
import TM.Parse.Sem.MD4

namespace TM.Parse.Sem.C7

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 6)
def R' : BT Role := mkT 12 (roleL 7)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 6).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 6).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 6).dn)

end TM.Parse.Sem.C7
