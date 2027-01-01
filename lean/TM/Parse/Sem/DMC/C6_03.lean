/-
TM.Parse.Sem.DMC.C6_03: the kernel's check of the columns 1689 .. 2202 of layer 6 (lemma P, part P5 (b);
TM.Parse.Sem.DS6).
-/
import TM.Parse.Sem.T6

namespace TM.Parse.Sem.C6

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_03 : (List.range' 1689 514).all (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole6 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C6
