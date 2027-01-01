/-
TM.Parse.Sem.DMC.F9_all: the feature columns of layer 9 pass the check (lemma P, part P5 (b); TM.Parse.Sem.DS9).
-/
import TM.Parse.Sem.DMC.F9_00
import TM.Parse.Sem.DMC.F9_01
import TM.Parse.Sem.DMC.F9_02
import TM.Parse.Sem.DMC.F9_03
import TM.Parse.Sem.DMC.F9_04
import TM.Parse.Sem.DMC.F9_05
import TM.Parse.Sem.DMC.F9_06
import TM.Parse.Sem.DMC.F9_07

namespace TM.Parse.Sem.C9

set_option maxRecDepth 100000 in
theorem chkF_all : featC.all ok = true := by
  simp only [featC, List.all_cons, List.all_nil, chkF_40, chkF_177, chkF_187, chkF_205, chkF_232, chkF_240, chkF_248, chkF_268, chkF_285, chkF_305, chkF_315, chkF_337, chkF_343, chkF_352, chkF_355, chkF_388, chkF_389, chkF_398, chkF_399, chkF_422, chkF_434, chkF_456, chkF_481, chkF_482, chkF_488, chkF_497, chkF_534, chkF_535, chkF_550, chkF_553, chkF_556, chkF_561, chkF_566, chkF_570, chkF_588, chkF_590, chkF_597, chkF_606, chkF_609, chkF_631, chkF_639, chkF_660, chkF_665, chkF_674, chkF_694, chkF_702, chkF_718, chkF_724, chkF_736, chkF_791, chkF_802, chkF_881, chkF_889, chkF_905, chkF_929, chkF_931, chkF_952, chkF_987, chkF_1003, chkF_1013, chkF_1067, chkF_1068, chkF_1073, chkF_1096, chkF_1118, chkF_1140, chkF_1155, chkF_1182, chkF_1203, chkF_1205, chkF_1214, chkF_1219, chkF_1283, chkF_1304, chkF_1309, chkF_1312, chkF_1321, chkF_1328, chkF_1347, chkF_1378, chkF_1418, chkF_1447, chkF_1487, chkF_1514, chkF_1524, chkF_1526, chkF_1576, chkF_1636, chkF_1643, chkF_1653, chkF_1675, chkF_1677, chkF_1695, chkF_1721, chkF_1722, chkF_1730, chkF_1734, chkF_1737, chkF_1743, chkF_1751, chkF_1759, chkF_1764, chkF_1806, chkF_1819, chkF_1826, chkF_1829, chkF_1888, chkF_1892, chkF_1893, chkF_1895, chkF_1910, chkF_1911, chkF_1914, chkF_1924, chkF_1944, chkF_1949, chkF_1954, chkF_1957, chkF_1965, chkF_1966, chkF_1967, chkF_1980, chkF_2026, chkF_2074, chkF_2076, chkF_2109, chkF_2110, chkF_2124, chkF_2138, chkF_2160, chkF_2166, chkF_2190, chkF_2216, chkF_2226, chkF_2257, chkF_2263, chkF_2273, chkF_2276, chkF_2283, chkF_2337, chkF_2345, chkF_2362, chkF_2382, chkF_2398, chkF_2399, chkF_2405, chkF_2419, chkF_2429, chkF_2450, chkF_2468, chkF_2469, chkF_2474, chkF_2478, chkF_2489, chkF_2506, chkF_2509, chkF_2516, chkF_2519, chkF_2536, chkF_2558, chkF_2559, Bool.and_self, Bool.true_and, Bool.and_true]

end TM.Parse.Sem.C9
