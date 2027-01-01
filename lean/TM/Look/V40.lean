/-
TM.Look.V40: the packed sparse veto of layers 10 and 11 (`TM.Look.vq40`, TM/Look/Veto40.lean, the vector the block checks of
TM/Look/Chk use) is the table certificate's (`Models.Qwen3_4B.V40.q40`, Models/Qwen3_4B/V40/P40.lean) and, as real numbers,
the interface's v40 (`veto40`: the full veto on the 40 columns Q4.v40Cols, 0 elsewhere).  Kernel checks over the 2560 columns.
-/
import TM.Interface
import TM.Look.Veto40
import Models.Qwen3_4B.V40.P40

set_option maxRecDepth 100000

namespace TM.Look.V40

open Cert

set_option exponentiation.threshold 30000 in
/-- the block checks' packed v40 is the table certificate's -/
theorem vq40_eq_q40 : TM.Look.vq40 = Models.Qwen3_4B.V40.q40 := by decide

/-- every field of vq40 is the full veto's on the columns of v40 and 0 elsewhere -/
theorem fld_vq40_chk : (List.range 2560).all (fun c =>
    fld TM.Look.vq40 c == if Q4.v40Cols.contains c then fld Models.Qwen3_4B.vq c else 0) = true := by
  decide +kernel

theorem fld_vq40 (c : ℕ) (hc : c < 2560) :
    fld TM.Look.vq40 c = if c ∈ Q4.v40Cols then fld Models.Qwen3_4B.vq c else 0 := by
  have h := List.all_eq_true.mp fld_vq40_chk c (List.mem_range.mpr hc)
  rw [beq_iff_eq] at h
  rw [h]
  simp only [List.contains_iff_mem]

/-- **the packed v40 is the interface's v40** -/
theorem vecV_vq40 (c : Fin dq) : vecV TM.Look.vq40 dq c = veto40 c := by
  unfold veto40 vetoFull vecV
  rw [fld_vq40 c.val c.isLt]
  split_ifs
  · rfl
  · simp [vdec]

/-- the block checks' margin is at most K40 -/
theorem Kn40_le_K40 : (TM.Look.Kn40 : ℝ) / 2 ^ 64 ≤ K40 := by
  have h := TM.Look.Kn40_le
  unfold K40
  rw [div_le_iff₀ (by positivity)]
  have h' : ((TM.Look.Kn40 * 10 : ℕ) : ℝ) ≤ ((109727 * 2 ^ 64 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end TM.Look.V40
