/-
TM.Parse.Chk.Int07: the data checks of the integer MARK step (TM.Parse.MarkLayer.intLayerOK) on layer 7
(TM.Parse.Data.L07), computed by the kernel through the fast check (TM.Parse.IntFast), one chunk of rows at a time, with the mask
of the units whose up row reads a column that is no anchor.
-/
import TM.Parse.Data.L07
import TM.Parse.IntFast
import TM.Parse.Veto

namespace TM.Parse.Chk.Int07

open TM.Parse Models.Qwen3_4B

/-- the mask of the units whose up row reads a column that is no anchor -/
def M : Nat := 0x1fffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000

theorem mask : nonAncMask Data.L07.B.u = M := by decide +kernel

theorem hq : Data.L07.B.q.isEmpty = true := by decide +kernel
theorem hk : Data.L07.B.k.isEmpty = true := by decide +kernel
theorem hv : Data.L07.B.v.isEmpty = true := by decide +kernel
theorem ho : Data.L07.B.o.isEmpty = true := by decide +kernel
theorem hsg : sortedI Data.L07.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L07.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L07.B.dn = true := by decide +kernel

theorem c_g_0 : Data.L07.g_0.all (gRowF vq) = true := by decide +kernel
theorem c_g_1 : Data.L07.g_1.all (gRowF vq) = true := by decide +kernel
theorem c_g_2 : Data.L07.g_2.all (gRowF vq) = true := by decide +kernel
theorem c_g_3 : Data.L07.g_3.all (gRowF vq) = true := by decide +kernel
theorem c_g_4 : Data.L07.g_4.all (gRowF vq) = true := by decide +kernel
theorem c_g_5 : Data.L07.g_5.all (gRowF vq) = true := by decide +kernel
theorem c_g_6 : Data.L07.g_6.all (gRowF vq) = true := by decide +kernel
theorem c_g_7 : Data.L07.g_7.all (gRowF vq) = true := by decide +kernel
theorem c_g_8 : Data.L07.g_8.all (gRowF vq) = true := by decide +kernel
theorem c_g_9 : Data.L07.g_9.all (gRowF vq) = true := by decide +kernel
theorem c_g_10 : Data.L07.g_10.all (gRowF vq) = true := by decide +kernel
theorem c_g_11 : Data.L07.g_11.all (gRowF vq) = true := by decide +kernel
theorem c_g_12 : Data.L07.g_12.all (gRowF vq) = true := by decide +kernel
theorem c_g_13 : Data.L07.g_13.all (gRowF vq) = true := by decide +kernel
theorem c_g_14 : Data.L07.g_14.all (gRowF vq) = true := by decide +kernel
theorem c_g_15 : Data.L07.g_15.all (gRowF vq) = true := by decide +kernel
theorem c_g_16 : Data.L07.g_16.all (gRowF vq) = true := by decide +kernel
theorem c_g_17 : Data.L07.g_17.all (gRowF vq) = true := by decide +kernel
theorem c_g_18 : Data.L07.g_18.all (gRowF vq) = true := by decide +kernel
theorem c_g_19 : Data.L07.g_19.all (gRowF vq) = true := by decide +kernel
theorem c_g_20 : Data.L07.g_20.all (gRowF vq) = true := by decide +kernel
theorem c_g_21 : Data.L07.g_21.all (gRowF vq) = true := by decide +kernel
theorem c_g_22 : Data.L07.g_22.all (gRowF vq) = true := by decide +kernel
theorem c_g_23 : Data.L07.g_23.all (gRowF vq) = true := by decide +kernel
theorem c_g_24 : Data.L07.g_24.all (gRowF vq) = true := by decide +kernel
theorem c_g_25 : Data.L07.g_25.all (gRowF vq) = true := by decide +kernel
theorem c_g_26 : Data.L07.g_26.all (gRowF vq) = true := by decide +kernel
theorem c_g_27 : Data.L07.g_27.all (gRowF vq) = true := by decide +kernel
theorem c_g_28 : Data.L07.g_28.all (gRowF vq) = true := by decide +kernel
theorem c_g_29 : Data.L07.g_29.all (gRowF vq) = true := by decide +kernel
theorem c_g_30 : Data.L07.g_30.all (gRowF vq) = true := by decide +kernel
theorem c_g_31 : Data.L07.g_31.all (gRowF vq) = true := by decide +kernel
theorem c_g_32 : Data.L07.g_32.all (gRowF vq) = true := by decide +kernel
theorem c_g_33 : Data.L07.g_33.all (gRowF vq) = true := by decide +kernel
theorem hg : Data.L07.B.g.all (gRowF vq) = true := by
  show Data.L07.g.all (gRowF vq) = true
  simp only [Data.L07.g, List.all_append, c_g_0, c_g_1, c_g_2, c_g_3, c_g_4, c_g_5, c_g_6, c_g_7, c_g_8, c_g_9, c_g_10, c_g_11, c_g_12, c_g_13, c_g_14, c_g_15, c_g_16, c_g_17, c_g_18, c_g_19, c_g_20, c_g_21, c_g_22, c_g_23, c_g_24, c_g_25, c_g_26, c_g_27, c_g_28, c_g_29, c_g_30, c_g_31, c_g_32, c_g_33, Bool.and_self, Bool.true_and]
theorem c_u_0 : Data.L07.u_0.all (upOK) = true := by decide +kernel
theorem c_u_1 : Data.L07.u_1.all (upOK) = true := by decide +kernel
theorem c_u_2 : Data.L07.u_2.all (upOK) = true := by decide +kernel
theorem c_u_3 : Data.L07.u_3.all (upOK) = true := by decide +kernel
theorem c_u_4 : Data.L07.u_4.all (upOK) = true := by decide +kernel
theorem c_u_5 : Data.L07.u_5.all (upOK) = true := by decide +kernel
theorem c_u_6 : Data.L07.u_6.all (upOK) = true := by decide +kernel
theorem c_u_7 : Data.L07.u_7.all (upOK) = true := by decide +kernel
theorem c_u_8 : Data.L07.u_8.all (upOK) = true := by decide +kernel
theorem c_u_9 : Data.L07.u_9.all (upOK) = true := by decide +kernel
theorem c_u_10 : Data.L07.u_10.all (upOK) = true := by decide +kernel
theorem c_u_11 : Data.L07.u_11.all (upOK) = true := by decide +kernel
theorem c_u_12 : Data.L07.u_12.all (upOK) = true := by decide +kernel
theorem c_u_13 : Data.L07.u_13.all (upOK) = true := by decide +kernel
theorem c_u_14 : Data.L07.u_14.all (upOK) = true := by decide +kernel
theorem c_u_15 : Data.L07.u_15.all (upOK) = true := by decide +kernel
theorem c_u_16 : Data.L07.u_16.all (upOK) = true := by decide +kernel
theorem c_u_17 : Data.L07.u_17.all (upOK) = true := by decide +kernel
theorem c_u_18 : Data.L07.u_18.all (upOK) = true := by decide +kernel
theorem c_u_19 : Data.L07.u_19.all (upOK) = true := by decide +kernel
theorem c_u_20 : Data.L07.u_20.all (upOK) = true := by decide +kernel
theorem c_u_21 : Data.L07.u_21.all (upOK) = true := by decide +kernel
theorem c_u_22 : Data.L07.u_22.all (upOK) = true := by decide +kernel
theorem c_u_23 : Data.L07.u_23.all (upOK) = true := by decide +kernel
theorem c_u_24 : Data.L07.u_24.all (upOK) = true := by decide +kernel
theorem c_u_25 : Data.L07.u_25.all (upOK) = true := by decide +kernel
theorem c_u_26 : Data.L07.u_26.all (upOK) = true := by decide +kernel
theorem c_u_27 : Data.L07.u_27.all (upOK) = true := by decide +kernel
theorem c_u_28 : Data.L07.u_28.all (upOK) = true := by decide +kernel
theorem c_u_29 : Data.L07.u_29.all (upOK) = true := by decide +kernel
theorem c_u_30 : Data.L07.u_30.all (upOK) = true := by decide +kernel
theorem c_u_31 : Data.L07.u_31.all (upOK) = true := by decide +kernel
theorem c_u_32 : Data.L07.u_32.all (upOK) = true := by decide +kernel
theorem c_u_33 : Data.L07.u_33.all (upOK) = true := by decide +kernel
theorem hu : Data.L07.B.u.all (upOK) = true := by
  show Data.L07.u.all (upOK) = true
  simp only [Data.L07.u, List.all_append, c_u_0, c_u_1, c_u_2, c_u_3, c_u_4, c_u_5, c_u_6, c_u_7, c_u_8, c_u_9, c_u_10, c_u_11, c_u_12, c_u_13, c_u_14, c_u_15, c_u_16, c_u_17, c_u_18, c_u_19, c_u_20, c_u_21, c_u_22, c_u_23, c_u_24, c_u_25, c_u_26, c_u_27, c_u_28, c_u_29, c_u_30, c_u_31, c_u_32, c_u_33, Bool.and_self, Bool.true_and]
theorem c_dn_0 : Data.L07.dn_0.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_1 : Data.L07.dn_1.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_2 : Data.L07.dn_2.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_3 : Data.L07.dn_3.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_4 : Data.L07.dn_4.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_5 : Data.L07.dn_5.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_6 : Data.L07.dn_6.all (dnRowF vq M) = true := by decide +kernel
theorem hdn : Data.L07.B.dn.all (dnRowF vq M) = true := by
  show Data.L07.dn.all (dnRowF vq M) = true
  simp only [Data.L07.dn, List.all_append, c_dn_0, c_dn_1, c_dn_2, c_dn_3, c_dn_4, c_dn_5, c_dn_6, Bool.and_self, Bool.true_and]

theorem fast : intFast Data.L07.B vq M = true := by
  unfold intFast
  rw [hq, hk, hv, ho, hsg, hsu, hsd, hg, hu, hdn]
  rfl

theorem int_ok : intLayerOK Data.L07.B vq = true := intFast_sound (by rw [mask]; exact fast)

end TM.Parse.Chk.Int07
