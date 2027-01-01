/-
TM.Parse.Sem.DMC.F8_all: the feature columns of layer 8 pass the check (lemma P, part P5 (b); TM.Parse.Sem.DS8).
-/
import TM.Parse.Sem.DMC.F8_00
import TM.Parse.Sem.DMC.F8_01
import TM.Parse.Sem.DMC.F8_02
import TM.Parse.Sem.DMC.F8_03
import TM.Parse.Sem.DMC.F8_04
import TM.Parse.Sem.DMC.F8_05
import TM.Parse.Sem.DMC.F8_06
import TM.Parse.Sem.DMC.F8_07

namespace TM.Parse.Sem.C8

set_option maxRecDepth 100000 in
theorem chkF_all : featC.all ok = true := by
  simp only [featC, List.all_cons, List.all_nil, chkF_43, chkF_47, chkF_125, chkF_147, chkF_157, chkF_158, chkF_185, chkF_239, chkF_249, chkF_265, chkF_288, chkF_303, chkF_316, chkF_335, chkF_368, chkF_369, chkF_420, chkF_427, chkF_433, chkF_449, chkF_455, chkF_464, chkF_480, chkF_527, chkF_537, chkF_539, chkF_541, chkF_548, chkF_551, chkF_599, chkF_600, chkF_604, chkF_612, chkF_618, chkF_680, chkF_701, chkF_726, chkF_727, chkF_756, chkF_758, chkF_779, chkF_795, chkF_805, chkF_809, chkF_828, chkF_856, chkF_867, chkF_877, chkF_902, chkF_941, chkF_951, chkF_1014, chkF_1026, chkF_1030, chkF_1037, chkF_1054, chkF_1060, chkF_1066, chkF_1071, chkF_1079, chkF_1081, chkF_1085, chkF_1091, chkF_1107, chkF_1126, chkF_1144, chkF_1148, chkF_1153, chkF_1157, chkF_1158, chkF_1165, chkF_1174, chkF_1185, chkF_1193, chkF_1194, chkF_1197, chkF_1200, chkF_1206, chkF_1234, chkF_1236, chkF_1269, chkF_1300, chkF_1336, chkF_1363, chkF_1390, chkF_1391, chkF_1401, chkF_1405, chkF_1416, chkF_1427, chkF_1452, chkF_1480, chkF_1481, chkF_1491, chkF_1493, chkF_1536, chkF_1537, chkF_1551, chkF_1554, chkF_1609, chkF_1610, chkF_1624, chkF_1630, chkF_1645, chkF_1683, chkF_1723, chkF_1746, chkF_1749, chkF_1775, chkF_1777, chkF_1778, chkF_1787, chkF_1814, chkF_1850, chkF_1877, chkF_1896, chkF_1909, chkF_1938, chkF_1945, chkF_1947, chkF_1962, chkF_1970, chkF_1976, chkF_2025, chkF_2049, chkF_2081, chkF_2120, chkF_2128, chkF_2144, chkF_2145, chkF_2152, chkF_2177, chkF_2178, chkF_2179, chkF_2192, chkF_2209, chkF_2214, chkF_2225, chkF_2247, chkF_2278, chkF_2285, chkF_2288, chkF_2290, chkF_2315, chkF_2318, chkF_2331, chkF_2341, chkF_2348, chkF_2354, chkF_2368, chkF_2380, chkF_2395, chkF_2421, chkF_2431, chkF_2433, chkF_2437, chkF_2457, chkF_2461, chkF_2497, chkF_2535, chkF_2542, Bool.and_self, Bool.true_and, Bool.and_true]

end TM.Parse.Sem.C8
