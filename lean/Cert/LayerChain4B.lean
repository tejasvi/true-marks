/-
Cert.LayerChain4B: paper 1's `Cert.LayerChain` bound on `NetSem.grow` for the 36 layers of Qwen3-4B
(paper 1: 28 layers, (257/256)^56 <= 63/50).  Here (257/256)^72 <= 4/3, so grow Bd 36 y <= 4/3 (y + 72 (Bd + 1)).
-/
import Cert.LayerChain

open NetSem NetSem2

namespace CertL4B

open CertL

theorem c72 : (257 / 256 : ℝ) ^ 72 ≤ 4 / 3 := by
  have h8 : (257 / 256 : ℝ) ^ 8 ≤ 10318 / 10000 := by norm_num
  calc (257 / 256 : ℝ) ^ 72 = ((257 / 256) ^ 8) ^ 9 := by ring
    _ ≤ (10318 / 10000) ^ 9 := pow_le_pow_left₀ (by positivity) h8 9
    _ ≤ 4 / 3 := by norm_num

theorem grow36 {Bd y : ℝ} (hB : 0 ≤ Bd) (hy : 0 ≤ y) : grow Bd 36 y ≤ 4 / 3 * (y + 72 * (Bd + 1)) := by
  have h := grow_le hB 36 y hy
  have h2 : (0:ℝ) ≤ y + 2 * ((36:ℕ):ℝ) * (Bd + 1) := by positivity
  calc grow Bd 36 y ≤ (257 / 256 : ℝ) ^ (2 * 36) * (y + 2 * ((36:ℕ):ℝ) * (Bd + 1)) := h
    _ ≤ 4 / 3 * (y + 2 * ((36:ℕ):ℝ) * (Bd + 1)) := mul_le_mul_of_nonneg_right c72 h2
    _ = 4 / 3 * (y + 72 * (Bd + 1)) := by push_cast; ring

end CertL4B
