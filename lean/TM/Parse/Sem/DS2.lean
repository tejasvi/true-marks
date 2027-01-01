/-
TM.Parse.Sem.DS2: the data match of layer 2 (lemma P, part P5 (b)): `dataStep1 : DataStep 1`, from the trees of the layer's
rows and of the roles after layers 1 and 2, the model's expressions of the roles after layer 2 (TM.Parse.Sem.MM.mrole2) and
the kernel's check of the 2560 columns.
-/
import TM.Parse.Sem.MM

namespace TM.Parse.Sem.DS2

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

def R : BT Role := mkT 12 (roleL 1)
def R' : BT Role := mkT 12 (roleL 2)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 1).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 1).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 1).dn)

set_option maxRecDepth 100000 in
theorem chk : (List.range' 0 2560).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole2 c) c) = true := by
  decide +kernel

theorem hB : (BsQ 1).o = [] := rfl

/-- **the data match of layer 2** -/
theorem dataStep1 : DataStep 1 :=
  dataStep_of_tries 1 hB rfl rfl rfl rfl rfl mrole2 (fun w r _ => mrole2_eval w r)
    (fun c hc => all_range' _ 0 2560 chk c (Nat.zero_le c) (by simpa using hc))

end TM.Parse.Sem.DS2
