/- TM.Look.P12ChkA: the data checks of the integer model of layer 12, by the fast check (TM.Look.IntFastE) (TM.Look.P12Data; one module per heavy check, within the memory cap). -/
import TM.Look.P12Data

set_option maxRecDepth 100000

namespace TM.Look.P12

open Cert TM.Parse

/-- the units whose up row reads a non-anchor column of shift 0 -/
def M0 : ℕ := 0x7ffffffff0000000007ffffe000000000fffffc000000001fffff8000000003fffff0000000007ffffe000000000fffffc000000001fffff8000000003fffff0000000007ffffe000000000fffffc000000001fffff8000000003fffff0000000007ffffe000000000fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem mask0 : maskE s12 0 TM.Look.Data.L12.B.u = M0 := by decide +kernel
/-- the units whose up row reads a non-anchor column of shift 44 -/
def M44 : ℕ := 0xfff800001fffffffff000003ffffffffe000007ffffffffc00000fffffffff800001fffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem mask44 : maskE s12 44 TM.Look.Data.L12.B.u = M44 := by decide +kernel
/-- the units whose up row reads a non-anchor column of shift 45 -/
def M45 : ℕ := 0xfffffffff800001fffffffff000003ffffffffe000007ffffffffc00000fffffffff800001fffffffff000003ffffffffe000007ffffffffc00000ffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem mask45 : maskE s12 45 TM.Look.Data.L12.B.u = M45 := by decide +kernel

theorem hq : TM.Look.Data.L12.B.q.isEmpty = true := by decide +kernel
theorem hk : TM.Look.Data.L12.B.k.isEmpty = true := by decide +kernel
theorem hv : TM.Look.Data.L12.B.v.isEmpty = true := by decide +kernel
theorem ho : TM.Look.Data.L12.B.o.isEmpty = true := by decide +kernel
theorem hsu : sortedI TM.Look.Data.L12.B.u = true := by decide +kernel
theorem hup : TM.Look.Data.L12.B.u.all upOK = true := by decide +kernel
theorem c_g_0 : TM.Look.Data.L12.g_0.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_1 : TM.Look.Data.L12.g_1.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_2 : TM.Look.Data.L12.g_2.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_3 : TM.Look.Data.L12.g_3.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_4 : TM.Look.Data.L12.g_4.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_5 : TM.Look.Data.L12.g_5.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_6 : TM.Look.Data.L12.g_6.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_g_7 : TM.Look.Data.L12.g_7.all (gRowFE s12 Models.Qwen3_4B.vq) = true := by decide +kernel
theorem c_d_0 : TM.Look.Data.L12.dn_0.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_1 : TM.Look.Data.L12.dn_1.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_2 : TM.Look.Data.L12.dn_2.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_3 : TM.Look.Data.L12.dn_3.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_4 : TM.Look.Data.L12.dn_4.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_5 : TM.Look.Data.L12.dn_5.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_6 : TM.Look.Data.L12.dn_6.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel
theorem c_d_7 : TM.Look.Data.L12.dn_7.all (dnRowFE s12 Models.Qwen3_4B.vq M0 M44 M45) = true := by decide +kernel

/-- **the data checks of the integer model with the shifts s12** -/
theorem data_ok : intLayerOKE s12 TM.Look.Data.L12.B Models.Qwen3_4B.vq = true := by
  apply intFastE_sound s12_range
  rw [mask0, mask44, mask45]
  unfold intFastE
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, hv⟩, ho⟩, hsu⟩, ?_⟩, hup⟩, ?_⟩
  · show (TM.Look.Data.L12.g_0 ++ TM.Look.Data.L12.g_1 ++ TM.Look.Data.L12.g_2 ++ TM.Look.Data.L12.g_3 ++ TM.Look.Data.L12.g_4 ++ TM.Look.Data.L12.g_5 ++ TM.Look.Data.L12.g_6 ++ TM.Look.Data.L12.g_7).all _ = true
    simp only [List.all_append, c_g_0, c_g_1, c_g_2, c_g_3, c_g_4, c_g_5, c_g_6, c_g_7, Bool.and_self]
  · show (TM.Look.Data.L12.dn_0 ++ TM.Look.Data.L12.dn_1 ++ TM.Look.Data.L12.dn_2 ++ TM.Look.Data.L12.dn_3 ++ TM.Look.Data.L12.dn_4 ++ TM.Look.Data.L12.dn_5 ++ TM.Look.Data.L12.dn_6 ++ TM.Look.Data.L12.dn_7).all _ = true
    simp only [List.all_append, c_d_0, c_d_1, c_d_2, c_d_3, c_d_4, c_d_5, c_d_6, c_d_7, Bool.and_self]

end TM.Look.P12
