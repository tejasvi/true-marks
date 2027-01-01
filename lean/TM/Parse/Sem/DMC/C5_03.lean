/-
TM.Parse.Sem.DMC.C5_03: the kernel's check of the columns 1994 .. 2559 of layer 5 (lemma P, part P5 (b);
TM.Parse.Sem.DS5).
-/
import TM.Parse.Sem.T5

namespace TM.Parse.Sem.C5

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_03 : (List.range' 1994 566).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole5 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C5
