/-
TM.Parse.Sem.DMC.C9_04: the kernel's check of the columns 1280 .. 1599 of layer 9 but its feature columns (lemma P,
part P5 (b); TM.Parse.Sem.DS9).
-/
import TM.Parse.Sem.T9

namespace TM.Parse.Sem.C9

set_option maxRecDepth 100000 in
theorem chk_04 : (List.range' 1280 320).all (fun c => featC.contains c || ok c) = true := by
  decide +kernel

end TM.Parse.Sem.C9
