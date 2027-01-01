/-
TM.Parse.Chk.L1M: the data checks of layer 1's MLP (TM.Parse.Mlp1.Read1OK) on TM.Parse.Data.L01, computed by the kernel one chunk
of rows at a time, with the bit masks of the feature columns (the output columns of the o rows) and of the class units (featL1).
-/
import TM.Parse.Mlp1
import TM.Parse.Feat
import TM.Parse.Rows1
import TM.Parse.Veto

namespace TM.Parse.Chk.L1M

open TM.Parse Cert Models.Qwen3_4B

/-- the bit mask of the feature columns -/
def FM1 : Nat := 0x7a9043e41681a8140d511010023ce5452100c4113d5a04891f82564a21831c0db8ac021ff21bb6ba1e86018e98aa940af9e0e4c19622cb6985382184b4e4d1d8cb321ef80c40abb069b01dc5452ce4e091db04115832c7acb84d4c2c61c11cb385154692a012c229003d42460c1a26ac8de506aa6f1e15e4b9bcbead5a224a874804bee87004c692bb0c4172dc231b0d0b809e03617f2803e241dac02cd13334e4692ef838a18d790025901850bc885404693293f8478445830234cb5550422c21d91cbcffb5b81f6161cb4da8f501990104fd5ecf4a6a56c339c19954b31708e0a22389d0833211120e062c000fc1f0e4492c5240a011e4f00610c18084e1de602ce809c22e02097e0108071213483686c2a02a13154cc05a4e405c608674a1c2a60d8dccedbc2a1100d1d03432b05c050004eda747038c403242a12b00000

/-- the bit mask of the class units -/
def CM1 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem fm_eq : maskOf (hcols Data.L01.B) = FM1 := by decide +kernel
theorem cm_eq : maskOf (featL1.map (·.1)) = CM1 := by decide +kernel

theorem hsg : sortedI Data.L01.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L01.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L01.B.dn = true := by decide +kernel
theorem hso : sortedI Data.L01.B.o = true := by decide +kernel

theorem c_g_g_0 : Data.L01.g_0.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_1 : Data.L01.g_1.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_2 : Data.L01.g_2.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_3 : Data.L01.g_3.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_4 : Data.L01.g_4.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_5 : Data.L01.g_5.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_6 : Data.L01.g_6.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_7 : Data.L01.g_7.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_8 : Data.L01.g_8.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_9 : Data.L01.g_9.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem c_g_g_10 : Data.L01.g_10.all (gRow1 FM1 CM1) = true := by decide +kernel
theorem h_g : Data.L01.B.g.all (gRow1 FM1 CM1) = true := by
  show Data.L01.g.all (gRow1 FM1 CM1) = true
  simp only [Data.L01.g, List.all_append, c_g_g_0, c_g_g_1, c_g_g_2, c_g_g_3, c_g_g_4, c_g_g_5, c_g_g_6, c_g_g_7, c_g_g_8, c_g_g_9, c_g_g_10, Bool.and_self, Bool.true_and]
theorem c_u_u_0 : Data.L01.u_0.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_1 : Data.L01.u_1.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_2 : Data.L01.u_2.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_3 : Data.L01.u_3.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_4 : Data.L01.u_4.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_5 : Data.L01.u_5.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_6 : Data.L01.u_6.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_7 : Data.L01.u_7.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_8 : Data.L01.u_8.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_9 : Data.L01.u_9.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem c_u_u_10 : Data.L01.u_10.all (uRow1 FM1 CM1) = true := by decide +kernel
theorem h_u : Data.L01.B.u.all (uRow1 FM1 CM1) = true := by
  show Data.L01.u.all (uRow1 FM1 CM1) = true
  simp only [Data.L01.u, List.all_append, c_u_u_0, c_u_u_1, c_u_u_2, c_u_u_3, c_u_u_4, c_u_u_5, c_u_u_6, c_u_u_7, c_u_u_8, c_u_u_9, c_u_u_10, Bool.and_self, Bool.true_and]
theorem c_ug_u_0 : Data.L01.u_0.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_1 : Data.L01.u_1.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_2 : Data.L01.u_2.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_3 : Data.L01.u_3.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_4 : Data.L01.u_4.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_5 : Data.L01.u_5.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_6 : Data.L01.u_6.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_7 : Data.L01.u_7.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_8 : Data.L01.u_8.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_9 : Data.L01.u_9.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem c_ug_u_10 : Data.L01.u_10.all (ugRow1 Data.L01.B CM1) = true := by decide +kernel
theorem h_ug : Data.L01.B.u.all (ugRow1 Data.L01.B CM1) = true := by
  show Data.L01.u.all (ugRow1 Data.L01.B CM1) = true
  simp only [Data.L01.u, List.all_append, c_ug_u_0, c_ug_u_1, c_ug_u_2, c_ug_u_3, c_ug_u_4, c_ug_u_5, c_ug_u_6, c_ug_u_7, c_ug_u_8, c_ug_u_9, c_ug_u_10, Bool.and_self, Bool.true_and]
theorem c_dn_dn_0 : Data.L01.dn_0.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_1 : Data.L01.dn_1.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_2 : Data.L01.dn_2.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_3 : Data.L01.dn_3.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_4 : Data.L01.dn_4.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_5 : Data.L01.dn_5.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_6 : Data.L01.dn_6.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem c_dn_dn_7 : Data.L01.dn_7.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by decide +kernel
theorem h_dn : Data.L01.B.dn.all (dnRow1 Data.L01.B vq FM1 CM1) = true := by
  show Data.L01.dn.all (dnRow1 Data.L01.B vq FM1 CM1) = true
  simp only [Data.L01.dn, List.all_append, c_dn_dn_0, c_dn_dn_1, c_dn_dn_2, c_dn_dn_3, c_dn_dn_4, c_dn_dn_5, c_dn_dn_6, c_dn_dn_7, Bool.and_self, Bool.true_and]
theorem c_gv_g_0 : Data.L01.g_0.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_1 : Data.L01.g_1.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_2 : Data.L01.g_2.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_3 : Data.L01.g_3.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_4 : Data.L01.g_4.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_5 : Data.L01.g_5.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_6 : Data.L01.g_6.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_7 : Data.L01.g_7.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_8 : Data.L01.g_8.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_9 : Data.L01.g_9.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem c_gv_g_10 : Data.L01.g_10.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by decide +kernel
theorem h_gv : Data.L01.B.g.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true := by
  show Data.L01.g.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true
  simp only [Data.L01.g, List.all_append, c_gv_g_0, c_gv_g_1, c_gv_g_2, c_gv_g_3, c_gv_g_4, c_gv_g_5, c_gv_g_6, c_gv_g_7, c_gv_g_8, c_gv_g_9, c_gv_g_10, Bool.and_self, Bool.true_and]

theorem chk_cu : featL1.all (fun e => (restOf Data.L01.B.u e.1).isSome) = true := by decide +kernel
theorem chk_cg : featL1.all (fun e => (restOf Data.L01.B.g e.1).isSome) = true := by decide +kernel
theorem chk_fd : (hcols Data.L01.B).all (fun c => (restOf Data.L01.B.dn c).isSome) = true := by decide +kernel

end TM.Parse.Chk.L1M
