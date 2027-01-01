/-
TM.Parse.Sem.DMC.C9_05: the kernel's check of the columns 1600 .. 1919 of layer 9 but its feature columns (lemma P,
part P5 (b); TM.Parse.Sem.DS9).
-/
import TM.Parse.Sem.T9

namespace TM.Parse.Sem.C9

set_option maxRecDepth 100000 in
theorem chk_05 : (List.range' 1600 320).all (fun c => featC.contains c || ok c) = true := by
  decide +kernel

end TM.Parse.Sem.C9
