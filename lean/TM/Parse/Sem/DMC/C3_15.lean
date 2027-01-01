/-
TM.Parse.Sem.DMC.C3_15: the kernel's check of the columns 1854 .. 2088 of layer 3 (lemma P, part P5 (b);
TM.Parse.Sem.DS3).
-/
import TM.Parse.Sem.T3

namespace TM.Parse.Sem.C3

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_15 : (List.range' 1854 235).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole3 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C3
