/-
TM.Parse.Sem.DS7: the data match of layer 7 (lemma P, part P5 (b)): `dataStep6 : DataStep 6`, from the trees of the
layer's rows and of the roles after layers 6 and 7 (TM.Parse.Sem.T7), the model's expressions of the roles after layer 7
(TM.Parse.Sem.MM.mrole7, values by mrole7_eval) and the kernel's check of the 2560 columns in 44 parts.
-/
import TM.Parse.Sem.ME4
import TM.Parse.Sem.DMC.C7_00
import TM.Parse.Sem.DMC.C7_01
import TM.Parse.Sem.DMC.C7_02
import TM.Parse.Sem.DMC.C7_03
import TM.Parse.Sem.DMC.C7_04
import TM.Parse.Sem.DMC.C7_05
import TM.Parse.Sem.DMC.C7_06
import TM.Parse.Sem.DMC.C7_07
import TM.Parse.Sem.DMC.C7_08
import TM.Parse.Sem.DMC.C7_09
import TM.Parse.Sem.DMC.C7_10
import TM.Parse.Sem.DMC.C7_11
import TM.Parse.Sem.DMC.C7_12
import TM.Parse.Sem.DMC.C7_13
import TM.Parse.Sem.DMC.C7_14
import TM.Parse.Sem.DMC.C7_15
import TM.Parse.Sem.DMC.C7_16
import TM.Parse.Sem.DMC.C7_17
import TM.Parse.Sem.DMC.C7_18
import TM.Parse.Sem.DMC.C7_19
import TM.Parse.Sem.DMC.C7_20
import TM.Parse.Sem.DMC.C7_21
import TM.Parse.Sem.DMC.C7_22
import TM.Parse.Sem.DMC.C7_23
import TM.Parse.Sem.DMC.C7_24
import TM.Parse.Sem.DMC.C7_25
import TM.Parse.Sem.DMC.C7_26
import TM.Parse.Sem.DMC.C7_27
import TM.Parse.Sem.DMC.C7_28
import TM.Parse.Sem.DMC.C7_29
import TM.Parse.Sem.DMC.C7_30
import TM.Parse.Sem.DMC.C7_31
import TM.Parse.Sem.DMC.C7_32
import TM.Parse.Sem.DMC.C7_33
import TM.Parse.Sem.DMC.C7_34
import TM.Parse.Sem.DMC.C7_35
import TM.Parse.Sem.DMC.C7_36
import TM.Parse.Sem.DMC.C7_37
import TM.Parse.Sem.DMC.C7_38
import TM.Parse.Sem.DMC.C7_39
import TM.Parse.Sem.DMC.C7_40
import TM.Parse.Sem.DMC.C7_41
import TM.Parse.Sem.DMC.C7_42
import TM.Parse.Sem.DMC.C7_43

namespace TM.Parse.Sem.C7

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 → (fun c => colOK (lookT R U G) (DN.get c) (mcolT R' mrole7 c) c) c = true := by
  intro c hc
  by_cases h00 : c < 46
  · exact all_range' _ 0 46 chk_00 c (by omega) (by omega)
  by_cases h01 : c < 111
  · exact all_range' _ 46 65 chk_01 c (by omega) (by omega)
  by_cases h02 : c < 192
  · exact all_range' _ 111 81 chk_02 c (by omega) (by omega)
  by_cases h03 : c < 222
  · exact all_range' _ 192 30 chk_03 c (by omega) (by omega)
  by_cases h04 : c < 245
  · exact all_range' _ 222 23 chk_04 c (by omega) (by omega)
  by_cases h05 : c < 332
  · exact all_range' _ 245 87 chk_05 c (by omega) (by omega)
  by_cases h06 : c < 405
  · exact all_range' _ 332 73 chk_06 c (by omega) (by omega)
  by_cases h07 : c < 469
  · exact all_range' _ 405 64 chk_07 c (by omega) (by omega)
  by_cases h08 : c < 510
  · exact all_range' _ 469 41 chk_08 c (by omega) (by omega)
  by_cases h09 : c < 577
  · exact all_range' _ 510 67 chk_09 c (by omega) (by omega)
  by_cases h10 : c < 643
  · exact all_range' _ 577 66 chk_10 c (by omega) (by omega)
  by_cases h11 : c < 731
  · exact all_range' _ 643 88 chk_11 c (by omega) (by omega)
  by_cases h12 : c < 761
  · exact all_range' _ 731 30 chk_12 c (by omega) (by omega)
  by_cases h13 : c < 829
  · exact all_range' _ 761 68 chk_13 c (by omega) (by omega)
  by_cases h14 : c < 896
  · exact all_range' _ 829 67 chk_14 c (by omega) (by omega)
  by_cases h15 : c < 955
  · exact all_range' _ 896 59 chk_15 c (by omega) (by omega)
  by_cases h16 : c < 1022
  · exact all_range' _ 955 67 chk_16 c (by omega) (by omega)
  by_cases h17 : c < 1123
  · exact all_range' _ 1022 101 chk_17 c (by omega) (by omega)
  by_cases h18 : c < 1222
  · exact all_range' _ 1123 99 chk_18 c (by omega) (by omega)
  by_cases h19 : c < 1292
  · exact all_range' _ 1222 70 chk_19 c (by omega) (by omega)
  by_cases h20 : c < 1320
  · exact all_range' _ 1292 28 chk_20 c (by omega) (by omega)
  by_cases h21 : c < 1364
  · exact all_range' _ 1320 44 chk_21 c (by omega) (by omega)
  by_cases h22 : c < 1440
  · exact all_range' _ 1364 76 chk_22 c (by omega) (by omega)
  by_cases h23 : c < 1477
  · exact all_range' _ 1440 37 chk_23 c (by omega) (by omega)
  by_cases h24 : c < 1506
  · exact all_range' _ 1477 29 chk_24 c (by omega) (by omega)
  by_cases h25 : c < 1513
  · exact all_range' _ 1506 7 chk_25 c (by omega) (by omega)
  by_cases h26 : c < 1548
  · exact all_range' _ 1513 35 chk_26 c (by omega) (by omega)
  by_cases h27 : c < 1575
  · exact all_range' _ 1548 27 chk_27 c (by omega) (by omega)
  by_cases h28 : c < 1592
  · exact all_range' _ 1575 17 chk_28 c (by omega) (by omega)
  by_cases h29 : c < 1616
  · exact all_range' _ 1592 24 chk_29 c (by omega) (by omega)
  by_cases h30 : c < 1673
  · exact all_range' _ 1616 57 chk_30 c (by omega) (by omega)
  by_cases h31 : c < 1710
  · exact all_range' _ 1673 37 chk_31 c (by omega) (by omega)
  by_cases h32 : c < 1755
  · exact all_range' _ 1710 45 chk_32 c (by omega) (by omega)
  by_cases h33 : c < 1848
  · exact all_range' _ 1755 93 chk_33 c (by omega) (by omega)
  by_cases h34 : c < 1877
  · exact all_range' _ 1848 29 chk_34 c (by omega) (by omega)
  by_cases h35 : c < 1950
  · exact all_range' _ 1877 73 chk_35 c (by omega) (by omega)
  by_cases h36 : c < 1965
  · exact all_range' _ 1950 15 chk_36 c (by omega) (by omega)
  by_cases h37 : c < 2067
  · exact all_range' _ 1965 102 chk_37 c (by omega) (by omega)
  by_cases h38 : c < 2139
  · exact all_range' _ 2067 72 chk_38 c (by omega) (by omega)
  by_cases h39 : c < 2248
  · exact all_range' _ 2139 109 chk_39 c (by omega) (by omega)
  by_cases h40 : c < 2323
  · exact all_range' _ 2248 75 chk_40 c (by omega) (by omega)
  by_cases h41 : c < 2398
  · exact all_range' _ 2323 75 chk_41 c (by omega) (by omega)
  by_cases h42 : c < 2503
  · exact all_range' _ 2398 105 chk_42 c (by omega) (by omega)
  exact all_range' _ 2503 57 chk_43 c (by omega) (by omega)

theorem hB : (BsQ 6).o = [] := rfl

/-- **the data match of layer 7** -/
theorem dataStep6 : DataStep 6 :=
  dataStep_of_tries 6 hB rfl rfl rfl rfl rfl mrole7 (fun w r hr => mrole7_eval w r hr) hchk

end TM.Parse.Sem.C7
