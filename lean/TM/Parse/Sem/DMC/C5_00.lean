/-
TM.Parse.Sem.DMC.C5_00: the kernel's check of the columns 0 .. 669 of layer 5 (lemma P, part P5 (b);
TM.Parse.Sem.DS5).
-/
import TM.Parse.Sem.T5

namespace TM.Parse.Sem.C5

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_00 : (List.range' 0 670).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole5 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C5
