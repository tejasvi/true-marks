/-
TM.Parse.Sem.DMC.C7_03: the kernel's check of the columns 192 .. 221 of layer 7 (lemma P, part P5 (b);
TM.Parse.Sem.DS7).
-/
import TM.Parse.Sem.T7

namespace TM.Parse.Sem.C7

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_03 : (List.range' 192 30).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole7 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C7
