/-
TM.Parse.Sem.DMC.C8_00: the kernel's check of the columns 0 .. 319 of layer 8 but its feature columns (lemma P,
part P5 (b); TM.Parse.Sem.DS8).
-/
import TM.Parse.Sem.T8

namespace TM.Parse.Sem.C8

set_option maxRecDepth 100000 in
theorem chk_00 : (List.range' 0 320).all (fun c => featC.contains c || ok c) = true := by
  decide +kernel

end TM.Parse.Sem.C8
