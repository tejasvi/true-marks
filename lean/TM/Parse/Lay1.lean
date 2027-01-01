/-
TM.Parse.Lay1: facts of layer 1 (Cert.layerOf TM.Parse.Data.L01.B vq ...) from its stored bits, by kernel checks of the block data,
as R1.Lay4B does for the joint paper's read layer:
* the key rows: all 8 groups (rows 0..1023) are 2^-4 v + (-1/2 at the anchor column 1) (`A_keq`, `A_kv`: R1.KeyRows4A.key_rows4);
* n1 = 1 and kn = 1 in every entry (`A_n1`, `A_kn`).
-/
import TM.Parse.Data.L01
import R1.KeyRows4A
import M3.HeadAGen
import Models.Qwen3_4B.P

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Lay1

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B

/-- layer 1 -/
def A : Layer 2560 32 8 64 9728 := layerOf Data.L01.B vq 2560 32 8 64 9728

theorem chk_krows : Data.L01.B.k.all (fun r => r.vexp == some (-4) && r.rest == [(1, 48896)]) = true := by decide +kernel
theorem chk_kidx : (List.range 1024).all (fun i => (Data.L01.B.k.find? (fun r => r.i == i)).isSome) = true := by decide +kernel
theorem chk_kenc : (List.range 2560).all (fun c => encOk (vInt vq c) (-4)) = true := by decide +kernel
theorem chk_v1 : fld vq 1 % 32768 = 0 := by decide
theorem chk_kn : (List.range 128).all (fun i => Data.L01.B.kn.getD i 0 == 16256) = true := by decide +kernel

theorem A_n1 (c : Fin 2560) : A.n1 c = bv 16256 := rfl

theorem A_kn (f : HD 64) : A.kn f = bv 16256 := by
  show bv (Data.L01.B.kn.getD (flatF f) 0) = bv 16256
  have h := all_range chk_kn (flatF f) (flatF_lt f)
  simp only [beq_iff_eq] at h
  rw [h]

theorem flatQ_lt1024 (g : Fin 8) (f : HD 64) : flatQ (g, f) < 1024 := by
  show g.val * (2 * 64) + f.1.val * 64 + f.2.val < 1024
  have := g.isLt; have := f.1.isLt; have := f.2.isLt; omega

/-- the anchor column 1 -/
def ca1 : Fin 2560 := ⟨1, by norm_num⟩

/-- **every key row equals the first** -/
theorem A_keq (g : Fin 8) (f : HD 64) (c : Fin 2560) : A.k (g, f) c = A.k (0, (0, 0)) c := by
  show bentry Data.L01.B.k vq (flatQ (g, f)) c = bentry Data.L01.B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  exact (key_rows4 chk_krows chk_kidx chk_kenc chk_v1 (flatQ (g, f)) (flatQ_lt1024 g f) (by norm_num) c).1

/-- **the key row**: 2^-4 v_c, and -1/2 at the anchor column 1 -/
theorem A_kv (c : Fin 2560) : (A.k (0, (0, 0)) c).fin ∧
    (A.k (0, (0, 0)) c).val = (2:ℝ) ^ (-4:ℤ) * vecV vq 2560 c + (if c = ca1 then -(1 / 2) else 0) := by
  show (bentry Data.L01.B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).fin ∧
    (bentry Data.L01.B.k vq (flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64)))) c).val = _
  have h0 : flatQ ((0 : Fin 8), ((0 : Fin 2), (0 : Fin 64))) = 0 := rfl
  rw [h0]
  obtain ⟨-, h1, h2⟩ := key_rows4 chk_krows chk_kidx chk_kenc chk_v1 0 (by norm_num) (by norm_num) c
  refine ⟨h1, ?_⟩
  rw [h2]
  have e : (c = ca1) ↔ c.val = 1 := by simp [ca1, Fin.ext_iff]
  by_cases hc : c.val = 1
  · rw [if_pos hc, if_pos (e.mpr hc)]
  · rw [if_neg hc, if_neg (fun h => hc (e.mp h))]

end TM.Parse.Lay1
