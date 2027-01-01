/-
TM.Parse.Sem.T8: the trees of layer 8's rows, of the roles after layers 7 and 8, of the feature table featL8 and of
the head output columns, and the list of the layer's feature columns (the name flags and slot codes of its slots) (lemma P,
part P5 (b); TM.Parse.Sem.DS8).
-/
import TM.Parse.Sem.MH9

namespace TM.Parse.Sem.C8

open TM.Parse TM.Parse.Sem

def R : BT Role := mkT 12 (roleL 7)
def R' : BT Role := mkT 12 (roleL 8)
def U : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 7).u)
def G : BT (List (ℕ × ℕ)) := mkT 14 (rowsKV (BsQ 7).g)
def DN : BT (List (ℕ × ℕ)) := mkT 12 (rowsKV (BsQ 7).dn)
def FT : BT (ℕ × ℕ) := mkT 14 (featL8.map fun e => (e.1, e.2))
def HT : BT Unit := mkT 12 ((hcols (BsQ 7)).map fun c => (c, ()))
/-- the head output columns, by the tree -/
def hm (c : ℕ) : Bool := if c < 2 ^ 12 then (HT.get c).isSome else false
/-- the check of column c -/
def ok (c : ℕ) : Bool := colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' MM.mrole8 c) (mtokT R' MM.mtok8 c) c
/-- the feature columns of the layer (checked one by one) -/
def featC : List ℕ := [43, 47, 125, 147, 157, 158, 185, 239, 249, 265, 288, 303, 316, 335, 368, 369, 420, 427, 433, 449, 455, 464, 480, 527, 537, 539, 541, 548, 551, 599, 600, 604, 612, 618, 680, 701, 726, 727, 756, 758, 779, 795, 805, 809, 828, 856, 867, 877, 902, 941, 951, 1014, 1026, 1030, 1037, 1054, 1060, 1066, 1071, 1079, 1081, 1085, 1091, 1107, 1126, 1144, 1148, 1153, 1157, 1158, 1165, 1174, 1185, 1193, 1194, 1197, 1200, 1206, 1234, 1236, 1269, 1300, 1336, 1363, 1390, 1391, 1401, 1405, 1416, 1427, 1452, 1480, 1481, 1491, 1493, 1536, 1537, 1551, 1554, 1609, 1610, 1624, 1630, 1645, 1683, 1723, 1746, 1749, 1775, 1777, 1778, 1787, 1814, 1850, 1877, 1896, 1909, 1938, 1945, 1947, 1962, 1970, 1976, 2025, 2049, 2081, 2120, 2128, 2144, 2145, 2152, 2177, 2178, 2179, 2192, 2209, 2214, 2225, 2247, 2278, 2285, 2288, 2290, 2315, 2318, 2331, 2341, 2348, 2354, 2368, 2380, 2395, 2421, 2431, 2433, 2437, 2457, 2461, 2497, 2535, 2542]

end TM.Parse.Sem.C8
