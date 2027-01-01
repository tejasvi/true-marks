/-
TM.Parse.Sem.DMC.C8_05: the kernel's check of the columns 1600 .. 1919 of layer 8 but its feature columns (lemma P,
part P5 (b); TM.Parse.Sem.DS8).
-/
import TM.Parse.Sem.T8

namespace TM.Parse.Sem.C8

set_option maxRecDepth 100000 in
theorem chk_05 : (List.range' 1600 320).all (fun c => featC.contains c || ok c) = true := by
  decide +kernel

end TM.Parse.Sem.C8
