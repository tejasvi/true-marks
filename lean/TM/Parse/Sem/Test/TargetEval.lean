/-
TM.Parse.Sem.Test.TargetEval: spot checks of the roles of TM.Parse.Sem.Target (which column holds what after which layer),
by the kernel.
-/
import TM.Parse.Sem.Target

namespace TM.Parse.Sem.Test

open TM.Parse.Sem

-- WF after layer 9, not before layer 6
example : role 9 Q4.colWF = some .wf := by decide +kernel
example : role 5 Q4.colWF = none := by decide +kernel
-- DIST[1][1] carries PLACE_SP[1] after layers 1, 2, nothing after 3, 4, DIST after 5..7, nothing after 8
example : role 1 2320 = some (.sp 1) := by decide +kernel
example : role 3 2320 = none := by decide +kernel
example : role 6 2320 = some (.dist 1 1) := by decide +kernel
example : role 8 2320 = none := by decide +kernel
-- DIST[7][1] lives one layer longer (slot 7 is read in layer 9)
example : role 8 1474 = some (.dist 7 1) := by decide +kernel
example : role 9 1474 = none := by decide +kernel
-- CLS[1][0] until layer 6, then slot 0's code bit 0 from layer 8
example : role 6 157 = some (.cls 1 0) := by decide +kernel
example : role 7 157 = none := by decide +kernel
example : role 8 157 = some (.sc 0 0) := by decide +kernel
-- DIST0_default until layer 7
example : role 7 1124 = some .d0 := by decide +kernel
example : role 8 1124 = none := by decide +kernel

end TM.Parse.Sem.Test
