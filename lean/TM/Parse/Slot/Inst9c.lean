/- TM.Parse.Slot.Inst9c: layer 9 up-row chunks. -/
import TM.Parse.Slot.Inst9a


set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot.Inst9

open Cert TM TM.Parse TM.Parse.Slot Models.Qwen3_4B TM.Gen

theorem up_0 : Data.L09.u_0.all upOK = true := by decide +kernel
theorem un_0 : Data.L09.u_0.all noVeto = true := by decide +kernel
theorem erase_0 : Data.L09.u_0.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_1 : Data.L09.u_1.all upOK = true := by decide +kernel
theorem un_1 : Data.L09.u_1.all noVeto = true := by decide +kernel
theorem erase_1 : Data.L09.u_1.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_2 : Data.L09.u_2.all upOK = true := by decide +kernel
theorem un_2 : Data.L09.u_2.all noVeto = true := by decide +kernel
theorem erase_2 : Data.L09.u_2.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_3 : Data.L09.u_3.all upOK = true := by decide +kernel
theorem un_3 : Data.L09.u_3.all noVeto = true := by decide +kernel
theorem erase_3 : Data.L09.u_3.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_4 : Data.L09.u_4.all upOK = true := by decide +kernel
theorem un_4 : Data.L09.u_4.all noVeto = true := by decide +kernel
theorem erase_4 : Data.L09.u_4.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_5 : Data.L09.u_5.all upOK = true := by decide +kernel
theorem un_5 : Data.L09.u_5.all noVeto = true := by decide +kernel
theorem erase_5 : Data.L09.u_5.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_6 : Data.L09.u_6.all upOK = true := by decide +kernel
theorem un_6 : Data.L09.u_6.all noVeto = true := by decide +kernel
theorem erase_6 : Data.L09.u_6.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_7 : Data.L09.u_7.all upOK = true := by decide +kernel
theorem un_7 : Data.L09.u_7.all noVeto = true := by decide +kernel
theorem erase_7 : Data.L09.u_7.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_8 : Data.L09.u_8.all upOK = true := by decide +kernel
theorem un_8 : Data.L09.u_8.all noVeto = true := by decide +kernel
theorem erase_8 : Data.L09.u_8.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_9 : Data.L09.u_9.all upOK = true := by decide +kernel
theorem un_9 : Data.L09.u_9.all noVeto = true := by decide +kernel
theorem erase_9 : Data.L09.u_9.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_10 : Data.L09.u_10.all upOK = true := by decide +kernel
theorem un_10 : Data.L09.u_10.all noVeto = true := by decide +kernel
theorem erase_10 : Data.L09.u_10.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_11 : Data.L09.u_11.all upOK = true := by decide +kernel
theorem un_11 : Data.L09.u_11.all noVeto = true := by decide +kernel
theorem erase_11 : Data.L09.u_11.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_12 : Data.L09.u_12.all upOK = true := by decide +kernel
theorem un_12 : Data.L09.u_12.all noVeto = true := by decide +kernel
theorem erase_12 : Data.L09.u_12.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_13 : Data.L09.u_13.all upOK = true := by decide +kernel
theorem un_13 : Data.L09.u_13.all noVeto = true := by decide +kernel
theorem erase_13 : Data.L09.u_13.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_14 : Data.L09.u_14.all upOK = true := by decide +kernel
theorem un_14 : Data.L09.u_14.all noVeto = true := by decide +kernel
theorem erase_14 : Data.L09.u_14.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_15 : Data.L09.u_15.all upOK = true := by decide +kernel
theorem un_15 : Data.L09.u_15.all noVeto = true := by decide +kernel
theorem erase_15 : Data.L09.u_15.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_16 : Data.L09.u_16.all upOK = true := by decide +kernel
theorem un_16 : Data.L09.u_16.all noVeto = true := by decide +kernel
theorem erase_16 : Data.L09.u_16.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_17 : Data.L09.u_17.all upOK = true := by decide +kernel
theorem un_17 : Data.L09.u_17.all noVeto = true := by decide +kernel
theorem erase_17 : Data.L09.u_17.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_18 : Data.L09.u_18.all upOK = true := by decide +kernel
theorem un_18 : Data.L09.u_18.all noVeto = true := by decide +kernel
theorem erase_18 : Data.L09.u_18.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_19 : Data.L09.u_19.all upOK = true := by decide +kernel
theorem un_19 : Data.L09.u_19.all noVeto = true := by decide +kernel
theorem erase_19 : Data.L09.u_19.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel
theorem up_20 : Data.L09.u_20.all upOK = true := by decide +kernel
theorem un_20 : Data.L09.u_20.all noVeto = true := by decide +kernel
theorem erase_20 : Data.L09.u_20.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by decide +kernel

end TM.Parse.Slot.Inst9
