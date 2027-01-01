/-
TM.Parse.Sem.DMC.C1_02: the kernel's check of the columns 640 .. 959 of layer 1 (lemma P, part P5 (b);
TM.Parse.Sem.DS1).
-/
import TM.Parse.Sem.T1

namespace TM.Parse.Sem.C1

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

set_option maxRecDepth 100000 in
theorem chk_02 : (List.range' 640 320).all (fun c => colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole1 c) (mtokT R' mtok1 c) c) = true := by
  decide +kernel

end TM.Parse.Sem.C1
