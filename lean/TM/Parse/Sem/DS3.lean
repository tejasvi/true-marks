/-
TM.Parse.Sem.DS3: the data match of layer 3 (lemma P, part P5 (b)): `dataStep2 : DataStep 2`, from the trees of the
layer's rows and of the roles after layers 2 and 3 (TM.Parse.Sem.T3), the model's expressions of the roles after layer 3
(TM.Parse.Sem.MM.mrole3, values by mrole3_eval) and the kernel's check of the 2560 columns in 20 parts.
-/
import TM.Parse.Sem.ME3
import TM.Parse.Sem.DMC.C3_00
import TM.Parse.Sem.DMC.C3_01
import TM.Parse.Sem.DMC.C3_02
import TM.Parse.Sem.DMC.C3_03
import TM.Parse.Sem.DMC.C3_04
import TM.Parse.Sem.DMC.C3_05
import TM.Parse.Sem.DMC.C3_06
import TM.Parse.Sem.DMC.C3_07
import TM.Parse.Sem.DMC.C3_08
import TM.Parse.Sem.DMC.C3_09
import TM.Parse.Sem.DMC.C3_10
import TM.Parse.Sem.DMC.C3_11
import TM.Parse.Sem.DMC.C3_12
import TM.Parse.Sem.DMC.C3_13
import TM.Parse.Sem.DMC.C3_14
import TM.Parse.Sem.DMC.C3_15
import TM.Parse.Sem.DMC.C3_16
import TM.Parse.Sem.DMC.C3_17
import TM.Parse.Sem.DMC.C3_18
import TM.Parse.Sem.DMC.C3_19

namespace TM.Parse.Sem.C3

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 → (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole3 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 118
  · exact all_range' _ 0 118 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 207
  · exact all_range' _ 118 89 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 302
  · exact all_range' _ 207 95 chk_02 c (by omega) (by omega)
  by_cases h03 : c < 370
  · exact all_range' _ 302 68 chk_03 c (by omega) (by omega)
  by_cases h04 : c < 519
  · exact all_range' _ 370 149 chk_04 c (by omega) (by omega)
  by_cases h05 : c < 717
  · exact all_range' _ 519 198 chk_05 c (by omega) (by omega)
  by_cases h06 : c < 873
  · exact all_range' _ 717 156 chk_06 c (by omega) (by omega)
  by_cases h07 : c < 959
  · exact all_range' _ 873 86 chk_07 c (by omega) (by omega)
  by_cases h08 : c < 1100
  · exact all_range' _ 959 141 chk_08 c (by omega) (by omega)
  by_cases h09 : c < 1229
  · exact all_range' _ 1100 129 chk_09 c (by omega) (by omega)
  by_cases h10 : c < 1322
  · exact all_range' _ 1229 93 chk_10 c (by omega) (by omega)
  by_cases h11 : c < 1413
  · exact all_range' _ 1322 91 chk_11 c (by omega) (by omega)
  by_cases h12 : c < 1495
  · exact all_range' _ 1413 82 chk_12 c (by omega) (by omega)
  by_cases h13 : c < 1640
  · exact all_range' _ 1495 145 chk_13 c (by omega) (by omega)
  by_cases h14 : c < 1854
  · exact all_range' _ 1640 214 chk_14 c (by omega) (by omega)
  by_cases h15 : c < 2089
  · exact all_range' _ 1854 235 chk_15 c (by omega) (by omega)
  by_cases h16 : c < 2275
  · exact all_range' _ 2089 186 chk_16 c (by omega) (by omega)
  by_cases h17 : c < 2343
  · exact all_range' _ 2275 68 chk_17 c (by omega) (by omega)
  by_cases h18 : c < 2538
  · exact all_range' _ 2343 195 chk_18 c (by omega) (by omega)
  exact all_range' _ 2538 22 chk_19 c (by omega) (by omega)

theorem hB : (BsQ 2).o = [] := rfl

/-- **the data match of layer 3** -/
theorem dataStep2 : DataStep 2 :=
  dataStep_of_tries 2 hB rfl rfl rfl rfl rfl mrole3 (fun w r hr => mrole3_eval w r hr) hchk

end TM.Parse.Sem.C3
