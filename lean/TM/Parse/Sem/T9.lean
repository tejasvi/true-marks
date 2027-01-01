/-
TM.Parse.Sem.T9: the trees of layer 9's rows, of the roles after layers 8 and 9, of the feature table featL9 and of
the head output columns, and the list of the layer's feature columns (the name flags and slot codes of its slots) (lemma P,
part P5 (b); TM.Parse.Sem.DS9).
-/
import TM.Parse.Sem.MH9

namespace TM.Parse.Sem.C9

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 8)
def R' : BT Role := mkT 12 (roleL 9)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 8).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 8).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 8).dn)
def FT : BT (ℕ × ℕ) := mkT 14 (featL9.map fun e => (e.1, e.2))
def HT : BT Unit := mkT 12 ((hcols (BsQ 8)).map fun c => (c, ()))
/-- the head output columns, by the tree -/
def hm (c : ℕ) : Bool := if c < 2 ^ 12 then (HT.get c).isSome else false
/-- the check of column c -/
def ok (c : ℕ) : Bool := colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' MM.mrole9 c) (mtokT R' MM.mtok9 c) c
/-- the feature columns of the layer (checked one by one) -/
def featC : List ℕ := [40, 177, 187, 205, 232, 240, 248, 268, 285, 305, 315, 337, 343, 352, 355, 388, 389, 398, 399, 422, 434, 456, 481, 482, 488, 497, 534, 535, 550, 553, 556, 561, 566, 570, 588, 590, 597, 606, 609, 631, 639, 660, 665, 674, 694, 702, 718, 724, 736, 791, 802, 881, 889, 905, 929, 931, 952, 987, 1003, 1013, 1067, 1068, 1073, 1096, 1118, 1140, 1155, 1182, 1203, 1205, 1214, 1219, 1283, 1304, 1309, 1312, 1321, 1328, 1347, 1378, 1418, 1447, 1487, 1514, 1524, 1526, 1576, 1636, 1643, 1653, 1675, 1677, 1695, 1721, 1722, 1730, 1734, 1737, 1743, 1751, 1759, 1764, 1806, 1819, 1826, 1829, 1888, 1892, 1893, 1895, 1910, 1911, 1914, 1924, 1944, 1949, 1954, 1957, 1965, 1966, 1967, 1980, 2026, 2074, 2076, 2109, 2110, 2124, 2138, 2160, 2166, 2190, 2216, 2226, 2257, 2263, 2273, 2276, 2283, 2337, 2345, 2362, 2382, 2398, 2399, 2405, 2419, 2429, 2450, 2468, 2469, 2474, 2478, 2489, 2506, 2509, 2516, 2519, 2536, 2558, 2559]

end TM.Parse.Sem.C9
