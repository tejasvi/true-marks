/-
TM.Parse.Sem.DS6: the data match of layer 6 (lemma P, part P5 (b)): `dataStep5 : DataStep 5`, from the trees of the
layer's rows and of the roles after layers 5 and 6 (TM.Parse.Sem.T6), the model's expressions of the roles after layer 6
(TM.Parse.Sem.MM.mrole6, values by mrole6_eval) and the kernel's check of the 2560 columns in 5 parts.
-/
import TM.Parse.Sem.ME4
import TM.Parse.Sem.DMC.C6_00
import TM.Parse.Sem.DMC.C6_01
import TM.Parse.Sem.DMC.C6_02
import TM.Parse.Sem.DMC.C6_03
import TM.Parse.Sem.DMC.C6_04

namespace TM.Parse.Sem.C6

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 → (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole6 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 587
  · exact all_range' _ 0 587 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 1132
  · exact all_range' _ 587 545 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 1689
  · exact all_range' _ 1132 557 chk_02 c (by omega) (by omega)
  by_cases h03 : c < 2203
  · exact all_range' _ 1689 514 chk_03 c (by omega) (by omega)
  exact all_range' _ 2203 357 chk_04 c (by omega) (by omega)

theorem hB : (BsQ 5).o = [] := rfl

/-- **the data match of layer 6** -/
theorem dataStep5 : DataStep 5 :=
  dataStep_of_tries 5 hB rfl rfl rfl rfl rfl mrole6 (fun w r hr => mrole6_eval w r hr) hchk

end TM.Parse.Sem.C6
