/-
TM.Parse.Sem.DMC.C4_03: the kernel's check of the columns 1760 .. 2272 of layer 4 (lemma P, part P5 (b);
TM.Parse.Sem.DS4).
-/
import TM.Parse.Sem.T4

namespace TM.Parse.Sem.C4

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_03 : (List.range' 1760 513).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole4 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C4
