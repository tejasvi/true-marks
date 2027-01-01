/-
TM.Parse.Slot.Inst9: **the slot step of layer 9** (`slotStep9`): the data of the layer (SlotData) from the kernel
checks of parts a-d, and TM.Parse.Slot.step_slot with the block conditions and the library's query checks.
-/
import TM.Parse.Slot.Inst9b
import TM.Parse.Slot.Inst9c
import TM.Parse.Slot.Inst9d


set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot.Inst9

open Cert TM TM.Parse TM.Parse.Slot Models.Qwen3_4B TM.Gen

theorem all_append_of {l1 l2 : List Cert.RowSpec} {p : Cert.RowSpec → Bool} (h1 : l1.all p = true) (h2 : l2.all p = true) :
    (l1 ++ l2).all p = true := by
  rw [List.all_append, h1, h2]; rfl
theorem gok : Data.L09.B.g.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true := by
  show Data.L09.g.all (fun r => r.rest.any (fun e => HM.testBit e.1) || gateRowOKFast vq r.rest) = true
  simp only [Data.L09.g, List.all_append, gok_0, gok_1, gok_2, gok_3, gok_4, gok_5, gok_6, gok_7, gok_8, gok_9, gok_10, gok_11, gok_12, gok_13, gok_14, gok_15, gok_16, gok_17, gok_18, gok_19, gok_20, Bool.and_self, Bool.true_and]
theorem name : Data.L09.B.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L09.B.u r.i == some [(1, 14848)]) = true := by
  show Data.L09.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || restOf Data.L09.B.u r.i == some [(1, 14848)]) = true
  simp only [Data.L09.g, List.all_append, name_0, name_1, name_2, name_3, name_4, name_5, name_6, name_7, name_8, name_9, name_10, name_11, name_12, name_13, name_14, name_15, name_16, name_17, name_18, name_19, name_20, Bool.and_self, Bool.true_and]
theorem heads : Data.L09.B.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true := by
  show Data.L09.g.all (fun r => !(r.rest.any (fun e => HM.testBit e.1)) || TMk.testBit r.i) = true
  simp only [Data.L09.g, List.all_append, heads_0, heads_1, heads_2, heads_3, heads_4, heads_5, heads_6, heads_7, heads_8, heads_9, heads_10, heads_11, heads_12, heads_13, heads_14, heads_15, heads_16, heads_17, heads_18, heads_19, heads_20, Bool.and_self, Bool.true_and]
theorem up : Data.L09.B.u.all (upOK) = true := by
  show Data.L09.u.all (upOK) = true
  simp only [Data.L09.u, List.all_append, up_0, up_1, up_2, up_3, up_4, up_5, up_6, up_7, up_8, up_9, up_10, up_11, up_12, up_13, up_14, up_15, up_16, up_17, up_18, up_19, up_20, Bool.and_self, Bool.true_and]
theorem un : Data.L09.B.u.all (noVeto) = true := by
  show Data.L09.u.all (noVeto) = true
  simp only [Data.L09.u, List.all_append, un_0, un_1, un_2, un_3, un_4, un_5, un_6, un_7, un_8, un_9, un_10, un_11, un_12, un_13, un_14, un_15, un_16, un_17, un_18, un_19, un_20, Bool.and_self, Bool.true_and]
theorem erase : Data.L09.B.u.all (fun r => match r.rest with | [(c0, _)] => !(HM.testBit c0) || restOf Data.L09.B.g r.i == some [(1, 16640)] | _ => true) = true := by
  show Data.L09.u.all _ = true
  exact all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (all_append_of (erase_0) erase_1) erase_2) erase_3) erase_4) erase_5) erase_6) erase_7) erase_8) erase_9) erase_10) erase_11) erase_12) erase_13) erase_14) erase_15) erase_16) erase_17) erase_18) erase_19) erase_20
theorem mlpData : MlpData Data.L09.B vq := mlpData_of hHM gok un up name erase Chk.L09.s_g hcv hca

theorem dnv : Data.L09.B.dn.all (noVeto) = true := by
  show Data.L09.dn.all (noVeto) = true
  simp only [Data.L09.dn, List.all_append, dnv_0, dnv_1, dnv_2, dnv_3, dnv_4, Bool.and_self, Bool.true_and]
theorem off : Data.L09.B.dn.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true := by
  show Data.L09.dn.all (fun r => HM.testBit r.i || (dnRowF vq NM r && r.rest.all (fun e => !(UHM.testBit e.1)))) = true
  simp only [Data.L09.dn, List.all_append, off_0, off_1, off_2, off_3, off_4, Bool.and_self, Bool.true_and]
theorem on : Data.L09.B.dn.all (fun r => !(HM.testBit r.i) || (match r.rest with | [(j, 49024)] => decide (j < 9728) && upCol Data.L09.B j == some r.i | _ => false)) = true := by
  show Data.L09.dn.all _ = true
  exact all_append_of (all_append_of (all_append_of (all_append_of (on_0) on_1) on_2) on_3) on_4
theorem dnData : DnData Data.L09.B vq := by
  refine dnData_of hHM hUHM Chk.L09.s_u dnv ?_ on hall
  rw [hNM]; exact off

theorem tblData : TblData Data.L09.B featL9 := tblData_of hHM hTM tsorted tmark heads

theorem slotData : SlotData Data.L09.B featL9 7 := ⟨keyData9, queryData, copyData, mlpData, dnData, tblData⟩

theorem hβ : ((Data.L09.B.bN : ℕ) : ℝ) / Data.L09.B.bD ≤ 2 ^ 20 := by
  rw [show Data.L09.B.bN = 5120 from rfl, show Data.L09.B.bD = 1 from rfl]; norm_num

theorem slotStep9 (host : Net Vq dq Hq Gq mq Fq) (rowN : Fin Vq → Fin dq → B16) :
    SlotStepS Data.L09.B featL9 7 host rowN :=
  step_slot (B := Data.L09.B) (tbl := featL9) (b0 := 7) slotData Q1.chk_qhat Q1.chk_qy hβ
    (fun Ws Ns hd hm hsq hsk hso hsg hsd => Chk.L09.block_ok hd hm hsq hsk hso hsg hsd) host rowN


end TM.Parse.Slot.Inst9

#print axioms TM.Parse.Slot.Inst9.slotData
#print axioms TM.Parse.Slot.Inst9.slotStep9
