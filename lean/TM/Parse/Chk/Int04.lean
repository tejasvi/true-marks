/-
TM.Parse.Chk.Int04: the data checks of the integer MARK step (TM.Parse.MarkLayer.intLayerOK) on layer 4
(TM.Parse.Data.L04), computed by the kernel through the fast check (TM.Parse.IntFast), one chunk of rows at a time, with the mask
of the units whose up row reads a column that is no anchor.
-/
import TM.Parse.Data.L04
import TM.Parse.IntFast
import TM.Parse.Veto

namespace TM.Parse.Chk.Int04

open TM.Parse Models.Qwen3_4B

/-- the mask of the units whose up row reads a column that is no anchor -/
def M : Nat := 0xaaaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem mask : nonAncMask Data.L04.B.u = M := by decide +kernel

theorem hq : Data.L04.B.q.isEmpty = true := by decide +kernel
theorem hk : Data.L04.B.k.isEmpty = true := by decide +kernel
theorem hv : Data.L04.B.v.isEmpty = true := by decide +kernel
theorem ho : Data.L04.B.o.isEmpty = true := by decide +kernel
theorem hsg : sortedI Data.L04.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L04.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L04.B.dn = true := by decide +kernel

theorem c_g_0 : Data.L04.g_0.all (gRowF vq) = true := by decide +kernel
theorem c_g_1 : Data.L04.g_1.all (gRowF vq) = true := by decide +kernel
theorem c_g_2 : Data.L04.g_2.all (gRowF vq) = true := by decide +kernel
theorem c_g_3 : Data.L04.g_3.all (gRowF vq) = true := by decide +kernel
theorem c_g_4 : Data.L04.g_4.all (gRowF vq) = true := by decide +kernel
theorem hg : Data.L04.B.g.all (gRowF vq) = true := by
  show Data.L04.g.all (gRowF vq) = true
  simp only [Data.L04.g, List.all_append, c_g_0, c_g_1, c_g_2, c_g_3, c_g_4, Bool.and_self, Bool.true_and]
theorem c_u_0 : Data.L04.u_0.all (upOK) = true := by decide +kernel
theorem c_u_1 : Data.L04.u_1.all (upOK) = true := by decide +kernel
theorem c_u_2 : Data.L04.u_2.all (upOK) = true := by decide +kernel
theorem c_u_3 : Data.L04.u_3.all (upOK) = true := by decide +kernel
theorem c_u_4 : Data.L04.u_4.all (upOK) = true := by decide +kernel
theorem hu : Data.L04.B.u.all (upOK) = true := by
  show Data.L04.u.all (upOK) = true
  simp only [Data.L04.u, List.all_append, c_u_0, c_u_1, c_u_2, c_u_3, c_u_4, Bool.and_self, Bool.true_and]
theorem c_dn_0 : Data.L04.dn_0.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_1 : Data.L04.dn_1.all (dnRowF vq M) = true := by decide +kernel
theorem c_dn_2 : Data.L04.dn_2.all (dnRowF vq M) = true := by decide +kernel
theorem hdn : Data.L04.B.dn.all (dnRowF vq M) = true := by
  show Data.L04.dn.all (dnRowF vq M) = true
  simp only [Data.L04.dn, List.all_append, c_dn_0, c_dn_1, c_dn_2, Bool.and_self, Bool.true_and]

theorem fast : intFast Data.L04.B vq M = true := by
  unfold intFast
  rw [hq, hk, hv, ho, hsg, hsu, hsd, hg, hu, hdn]
  rfl

theorem int_ok : intLayerOK Data.L04.B vq = true := intFast_sound (by rw [mask]; exact fast)

end TM.Parse.Chk.Int04
