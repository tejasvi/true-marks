/-
TM.Parse.Sem.DMC.C7_32: the kernel's check of the columns 1710 .. 1754 of layer 7 (lemma P, part P5 (b);
TM.Parse.Sem.DS7).
-/
import TM.Parse.Sem.T7

namespace TM.Parse.Sem.C7

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_32 : (List.range' 1710 45).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole7 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C7
