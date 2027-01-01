/-
TM.Parse.Sem.DS4: the data match of layer 4 (lemma P, part P5 (b)): `dataStep3 : DataStep 3`, from the trees of the
layer's rows and of the roles after layers 3 and 4 (TM.Parse.Sem.T4), the model's expressions of the roles after layer 4
(TM.Parse.Sem.MM.mrole4, values by mrole4_eval) and the kernel's check of the 2560 columns in 5 parts.
-/
import TM.Parse.Sem.ME4
import TM.Parse.Sem.DMC.C4_00
import TM.Parse.Sem.DMC.C4_01
import TM.Parse.Sem.DMC.C4_02
import TM.Parse.Sem.DMC.C4_03
import TM.Parse.Sem.DMC.C4_04

namespace TM.Parse.Sem.C4

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 → (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole4 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 641
  · exact all_range' _ 0 641 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 1183
  · exact all_range' _ 641 542 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 1760
  · exact all_range' _ 1183 577 chk_02 c (by omega) (by omega)
  by_cases h03 : c < 2273
  · exact all_range' _ 1760 513 chk_03 c (by omega) (by omega)
  exact all_range' _ 2273 287 chk_04 c (by omega) (by omega)

theorem hB : (BsQ 3).o = [] := rfl

/-- **the data match of layer 4** -/
theorem dataStep3 : DataStep 3 :=
  dataStep_of_tries 3 hB rfl rfl rfl rfl rfl mrole4 (fun w r hr => mrole4_eval w r hr) hchk

end TM.Parse.Sem.C4
