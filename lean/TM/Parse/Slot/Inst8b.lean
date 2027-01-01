/- TM.Parse.Slot.Inst8b: layer 8 gate-row chunks. -/
import TM.Parse.Slot.Inst8a


set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot.Inst8

open Cert TM TM.Parse TM.Parse.Slot Models.Qwen3_4B TM.Gen

theorem gok_0 : Data.L08.g_0.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_0 : Data.L08.g_0.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_0 : Data.L08.g_0.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_1 : Data.L08.g_1.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_1 : Data.L08.g_1.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_1 : Data.L08.g_1.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_2 : Data.L08.g_2.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_2 : Data.L08.g_2.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_2 : Data.L08.g_2.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_3 : Data.L08.g_3.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_3 : Data.L08.g_3.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_3 : Data.L08.g_3.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_4 : Data.L08.g_4.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_4 : Data.L08.g_4.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_4 : Data.L08.g_4.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_5 : Data.L08.g_5.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_5 : Data.L08.g_5.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_5 : Data.L08.g_5.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_6 : Data.L08.g_6.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_6 : Data.L08.g_6.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_6 : Data.L08.g_6.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_7 : Data.L08.g_7.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_7 : Data.L08.g_7.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_7 : Data.L08.g_7.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_8 : Data.L08.g_8.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_8 : Data.L08.g_8.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_8 : Data.L08.g_8.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_9 : Data.L08.g_9.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_9 : Data.L08.g_9.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_9 : Data.L08.g_9.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_10 : Data.L08.g_10.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_10 : Data.L08.g_10.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_10 : Data.L08.g_10.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_11 : Data.L08.g_11.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_11 : Data.L08.g_11.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_11 : Data.L08.g_11.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_12 : Data.L08.g_12.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_12 : Data.L08.g_12.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_12 : Data.L08.g_12.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_13 : Data.L08.g_13.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_13 : Data.L08.g_13.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_13 : Data.L08.g_13.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_14 : Data.L08.g_14.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_14 : Data.L08.g_14.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_14 : Data.L08.g_14.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_15 : Data.L08.g_15.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_15 : Data.L08.g_15.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_15 : Data.L08.g_15.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_16 : Data.L08.g_16.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_16 : Data.L08.g_16.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_16 : Data.L08.g_16.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_17 : Data.L08.g_17.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_17 : Data.L08.g_17.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_17 : Data.L08.g_17.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_18 : Data.L08.g_18.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_18 : Data.L08.g_18.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_18 : Data.L08.g_18.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_19 : Data.L08.g_19.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_19 : Data.L08.g_19.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_19 : Data.L08.g_19.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel
theorem gok_20 : Data.L08.g_20.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by decide +kernel
theorem name_20 : Data.L08.g_20.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L08.B.u r.i == some [(1, 14848)]) = true := by decide +kernel
theorem heads_20 : Data.L08.g_20.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by decide +kernel

end TM.Parse.Slot.Inst8
