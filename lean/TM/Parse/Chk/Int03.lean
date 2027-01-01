/-
TM.Parse.Chk.Int03: the data checks of the integer MARK step (TM.Parse.MarkLayer.intLayerOK) on layer 3
(TM.Parse.Data.L03), computed by the kernel through the fast check (TM.Parse.IntFast), one chunk of rows at a time, with the mask
of the units whose up row reads a column that is no anchor.
-/
import TM.Parse.Data.L03
import TM.Parse.IntFast
import TM.Parse.Veto

namespace TM.Parse.Chk.Int03

open TM.Parse Models.Qwen3_4B

/-- the mask of the units whose up row reads a column that is no anchor -/
def M : Nat := 0x3fffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask : nonAncMask Data.L03.B.u = M := by decide +kernel

theorem hq : Data.L03.B.q.isEmpty = true := by decide +kernel
theorem hk : Data.L03.B.k.isEmpty = true := by decide +kernel
theorem hv : Data.L03.B.v.isEmpty = true := by decide +kernel
theorem ho : Data.L03.B.o.isEmpty = true := by decide +kernel
theorem hsg : sortedI Data.L03.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L03.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L03.B.dn = true := by decide +kernel

theorem c_g_0 : Data.L03.g_0.all (gRowF vq) = true := by decide +kernel
theorem c_g_1 : Data.L03.g_1.all (gRowF vq) = true := by decide +kernel
theorem c_g_2 : Data.L03.g_2.all (gRowF vq) = true := by decide +kernel
theorem c_g_3 : Data.L03.g_3.all (gRowF vq) = true := by decide +kernel
theorem c_g_4 : Data.L03.g_4.all (gRowF vq) = true := by decide +kernel
theorem c_g_5 : Data.L03.g_5.all (gRowF vq) = true := by decide +kernel
theorem c_g_6 : Data.L03.g_6.all (gRowF vq) = true := by decide +kernel
theorem c_g_7 : Data.L03.g_7.all (gRowF vq) = true := by decide +kernel
theorem c_g_8 : Data.L03.g_8.all (gRowF vq) = true := by decide +kernel
theorem c_g_9 : Data.L03.g_9.all (gRowF vq) = true := by decide +kernel
theorem c_g_10 : Data.L03.g_10.all (gRowF vq) = true := by decide +kernel
theorem hg : Data.L03.B.g.all (gRowF vq) = true := by
  show Data.L03.g.all (gRowF vq) = true
  simp only [Data.L03.g, List.all_append, c_g_0, c_g_1, c_g_2, c_g_3, c_g_4, c_g_5, c_g_6, c_g_7, c_g_8, c_g_9, c_g_10, Bool.and_self, Bool.true_and]
theorem c_u_0 : Data.L03.u_0.all (upOK) = true := by decide +kernel
theorem c_u_1 : Data.L03.u_1.all (upOK) = true := by decide +kernel
theorem c_u_2 : Data.L03.u_2.all (upOK) = true := by decide +kernel
theorem c_u_3 : Data.L03.u_3.all (upOK) = true := by decide +kernel
theorem c_u_4 : Data.L03.u_4.all (upOK) = true := by decide +kernel
theorem c_u_5 : Data.L03.u_5.all (upOK) = true := by decide +kernel
theorem c_u_6 : Data.L03.u_6.all (upOK) = true := by decide +kernel
theorem c_u_7 : Data.L03.u_7.all (upOK) = true := by decide +kernel
theorem c_u_8 : Data.L03.u_8.all (upOK) = true := by decide +kernel
theorem c_u_9 : Data.L03.u_9.all (upOK) = true := by decide +kernel
theorem c_u_10 : Data.L03.u_10.all (upOK) = true := by decide +kernel
theorem hu : Data.L03.B.u.all (upOK) = true := by
  show Data.L03.u.all (upOK) = true
  simp only [Data.L03.u, List.all_append, c_u_0, c_u_1, c_u_2, c_u_3, c_u_4, c_u_5, c_u_6, c_u_7, c_u_8, c_u_9, c_u_10, Bool.and_self, Bool.true_and]
theorem c_dn_0 : Data.L03.dn_0.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_1 : Data.L03.dn_1.all (dnRowF vq M) = true := by decide +kernel
theorem hdn : Data.L03.B.dn.all (dnRowF vq M) = true := by
  show Data.L03.dn.all (dnRowF vq M) = true
  simp only [Data.L03.dn, List.all_append, c_dn_0, c_dn_1, Bool.and_self, Bool.true_and]

theorem fast : intFast Data.L03.B vq M = true := by
  unfold intFast
  rw [hq, hk, hv, ho, hsg, hsu, hsd, hg, hu, hdn]
  rfl

theorem int_ok : intLayerOK Data.L03.B vq = true := intFast_sound (by rw [mask]; exact fast)

end TM.Parse.Chk.Int03
