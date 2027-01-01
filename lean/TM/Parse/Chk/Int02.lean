/-
TM.Parse.Chk.Int02: the data checks of the integer MARK step (TM.Parse.MarkLayer.intLayerOK) on layer 2
(TM.Parse.Data.L02), computed by the kernel through the fast check (TM.Parse.IntFast), one chunk of rows at a time, with the mask
of the units whose up row reads a column that is no anchor.
-/
import TM.Parse.Data.L02
import TM.Parse.IntFast
import TM.Parse.Veto

namespace TM.Parse.Chk.Int02

open TM.Parse Models.Qwen3_4B

/-- the mask of the units whose up row reads a column that is no anchor -/
def M : Nat := 0x0

theorem mask : nonAncMask Data.L02.B.u = M := by decide +kernel

theorem hq : Data.L02.B.q.isEmpty = true := by decide +kernel
theorem hk : Data.L02.B.k.isEmpty = true := by decide +kernel
theorem hv : Data.L02.B.v.isEmpty = true := by decide +kernel
theorem ho : Data.L02.B.o.isEmpty = true := by decide +kernel
theorem hsg : sortedI Data.L02.B.g = true := by decide +kernel
theorem hsu : sortedI Data.L02.B.u = true := by decide +kernel
theorem hsd : sortedI Data.L02.B.dn = true := by decide +kernel

theorem c_g_0 : Data.L02.g_0.all (gRowF vq) = true := by decide +kernel
theorem hg : Data.L02.B.g.all (gRowF vq) = true := by
  show Data.L02.g.all (gRowF vq) = true
  simp only [Data.L02.g, List.all_append, c_g_0, Bool.and_self, Bool.true_and]
theorem c_u_0 : Data.L02.u_0.all (upOK) = true := by decide +kernel
theorem hu : Data.L02.B.u.all (upOK) = true := by
  show Data.L02.u.all (upOK) = true
  simp only [Data.L02.u, List.all_append, c_u_0, Bool.and_self, Bool.true_and]
theorem c_dn_0 : Data.L02.dn_0.all (dnRowF vq M) = true := by decide +kernel
theorem hdn : Data.L02.B.dn.all (dnRowF vq M) = true := by
  show Data.L02.dn.all (dnRowF vq M) = true
  simp only [Data.L02.dn, List.all_append, c_dn_0, Bool.and_self, Bool.true_and]

theorem fast : intFast Data.L02.B vq M = true := by
  unfold intFast
  rw [hq, hk, hv, ho, hsg, hsu, hsd, hg, hu, hdn]
  rfl

theorem int_ok : intLayerOK Data.L02.B vq = true := intFast_sound (by rw [mask]; exact fast)

end TM.Parse.Chk.Int02
