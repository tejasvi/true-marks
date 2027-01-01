/- TM.Parse.Slot.Inst9d: layer 9 down-row chunks. -/
import TM.Parse.Slot.Inst9a


set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot.Inst9

open Cert TM TM.Parse TM.Parse.Slot Models.Qwen3_4B TM.Gen

theorem dnv_0 : Data.L09.dn_0.all noVeto = true := by decide +kernel
theorem off_0 : Data.L09.dn_0.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by decide +kernel
theorem on_0 : Data.L09.dn_0.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by decide +kernel
theorem dnv_1 : Data.L09.dn_1.all noVeto = true := by decide +kernel
theorem off_1 : Data.L09.dn_1.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by decide +kernel
theorem on_1 : Data.L09.dn_1.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by decide +kernel
theorem dnv_2 : Data.L09.dn_2.all noVeto = true := by decide +kernel
theorem off_2 : Data.L09.dn_2.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by decide +kernel
theorem on_2 : Data.L09.dn_2.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by decide +kernel
theorem dnv_3 : Data.L09.dn_3.all noVeto = true := by decide +kernel
theorem off_3 : Data.L09.dn_3.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by decide +kernel
theorem on_3 : Data.L09.dn_3.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by decide +kernel
theorem dnv_4 : Data.L09.dn_4.all noVeto = true := by decide +kernel
theorem off_4 : Data.L09.dn_4.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by decide +kernel
theorem on_4 : Data.L09.dn_4.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by decide +kernel

end TM.Parse.Slot.Inst9
