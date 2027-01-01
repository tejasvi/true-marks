/-
TM.Parse.Sem.DS5: the data match of layer 5 (lemma P, part P5 (b)): `dataStep4 : DataStep 4`, from the trees of the
layer's rows and of the roles after layers 4 and 5 (TM.Parse.Sem.T5), the model's expressions of the roles after layer 5
(TM.Parse.Sem.MM.mrole5, values by mrole5_eval) and the kernel's check of the 2560 columns in 4 parts.
-/
import TM.Parse.Sem.ME4
import TM.Parse.Sem.DMC.C5_00
import TM.Parse.Sem.DMC.C5_01
import TM.Parse.Sem.DMC.C5_02
import TM.Parse.Sem.DMC.C5_03

namespace TM.Parse.Sem.C5

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 → (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole5 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 670
  · exact all_range' _ 0 670 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 1360
  · exact all_range' _ 670 690 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 1994
  · exact all_range' _ 1360 634 chk_02 c (by omega) (by omega)
  exact all_range' _ 1994 566 chk_03 c (by omega) (by omega)

theorem hB : (BsQ 4).o = [] := rfl

/-- **the data match of layer 5** -/
theorem dataStep4 : DataStep 4 :=
  dataStep_of_tries 4 hB rfl rfl rfl rfl rfl mrole5 (fun w r hr => mrole5_eval w r hr) hchk

end TM.Parse.Sem.C5
