/-
TM.Parse.Sem.T3: the trees of layer 3's rows and of the roles after layers 2 and 3 (lemma P, part P5 (b); TM.Parse.Sem.DS3).
-/
import TM.Parse.Sem.MD3

namespace TM.Parse.Sem.C3

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 2)
def R' : BT Role := mkT 12 (roleL 3)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 2).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 2).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 2).dn)

end TM.Parse.Sem.C3
