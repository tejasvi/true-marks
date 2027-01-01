/-
Cert.LayerChain: the numbers of the survival chain for a uniform layer bound Bd <= 9950623 (Qwen3-0.6B: Bd = 2^23.2464), 28 layers and
eZ = 34 .. 52: the conditions of `NetSem2.answer_survives_rowsW` on `NetSem.grow`, with X0 = 2^eZ + 2^20 (|u| <= 1 at the answer position,
ordinary rows elsewhere below 2^20) and the noise Y0 = 2^14 that the added block leaves off the support (as in stage one).
-/
import NetSem2.Answer2

open NetSem NetSem2

namespace CertL

theorem stp_le {Bd y : ℝ} (hB : 0 ≤ Bd) (hy : 0 ≤ y) : stp Bd y ≤ 257 / 256 * (y + Bd + 1) := by
  unfold stp; nlinarith

/-- a closed bound for `grow` -/
theorem grow_le {Bd : ℝ} (hB : 0 ≤ Bd) : ∀ (n : ℕ) (y : ℝ), 0 ≤ y →
    grow Bd n y ≤ (257 / 256 : ℝ) ^ (2 * n) * (y + 2 * n * (Bd + 1)) := by
  intro n
  induction n with
  | zero => intro y _; simp [grow]
  | succ n ih =>
    intro y hy
    have hy1 : 0 ≤ stp Bd y := hy.trans (le_stp hB hy)
    have hy2 : 0 ≤ stp Bd (stp Bd y) := hy1.trans (le_stp hB hy1)
    have s1 := stp_le hB hy
    have s2 := stp_le hB hy1
    show grow Bd n (stp Bd (stp Bd y)) ≤ (257 / 256 : ℝ) ^ (2 * (n + 1)) * (y + 2 * ((n + 1 : ℕ) : ℝ) * (Bd + 1))
    refine (ih _ hy2).trans ?_
    have e : (257 / 256 : ℝ) ^ (2 * (n + 1)) = (257 / 256) ^ (2 * n) * (257 / 256) ^ 2 := by
      rw [← pow_add, show 2 * (n + 1) = 2 * n + 2 by ring]
    rw [e]
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hs : stp Bd (stp Bd y) + 2 * n * (Bd + 1) ≤ (257 / 256) ^ 2 * (y + 2 * ((n + 1 : ℕ) : ℝ) * (Bd + 1)) := by
      push_cast
      have h3 : stp Bd (stp Bd y) ≤ 257 / 256 * (257 / 256 * (y + Bd + 1) + Bd + 1) := by linarith
      nlinarith
    calc (257 / 256 : ℝ) ^ (2 * n) * (stp Bd (stp Bd y) + 2 * n * (Bd + 1)) ≤
          (257 / 256) ^ (2 * n) * ((257 / 256) ^ 2 * (y + 2 * ((n + 1 : ℕ) : ℝ) * (Bd + 1))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (257 / 256) ^ (2 * n) * (257 / 256) ^ 2 * (y + 2 * ((n + 1 : ℕ) : ℝ) * (Bd + 1)) := by ring

theorem c56 : (257 / 256 : ℝ) ^ 56 ≤ 63 / 50 := by
  have h8 : (257 / 256 : ℝ) ^ 8 ≤ 10318 / 10000 := by norm_num
  calc (257 / 256 : ℝ) ^ 56 = ((257 / 256) ^ 8) ^ 7 := by ring
    _ ≤ (10318 / 10000) ^ 7 := pow_le_pow_left₀ (by positivity) h8 7
    _ ≤ 63 / 50 := by norm_num

theorem grow28 {Bd y : ℝ} (hB : 0 ≤ Bd) (hy : 0 ≤ y) : grow Bd 28 y ≤ 63 / 50 * (y + 56 * (Bd + 1)) := by
  have h := grow_le hB 28 y hy
  have h2 : (0:ℝ) ≤ y + 2 * ((28:ℕ):ℝ) * (Bd + 1) := by positivity
  calc grow Bd 28 y ≤ (257 / 256 : ℝ) ^ (2 * 28) * (y + 2 * ((28:ℕ):ℝ) * (Bd + 1)) := h
    _ ≤ 63 / 50 * (y + 2 * ((28:ℕ):ℝ) * (Bd + 1)) := mul_le_mul_of_nonneg_right c56 h2
    _ = 63 / 50 * (y + 56 * (Bd + 1)) := by push_cast; ring

/-- the numbers of the chain for eZ = 34 .. 52 -/
theorem chain_numbers {Bd : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ 9950623) {eZ : ℤ} (hZ1 : 34 ≤ eZ) (hZ2 : eZ ≤ 52) :
    Bd ≤ 2 ^ 90 ∧ Bd ≤ (2:ℝ) ^ eZ / 1024 ∧ grow Bd 28 ((2:ℝ) ^ eZ + 2 ^ 20) ≤ (2:ℝ) ^ (56:ℤ) ∧
      grow Bd 28 (2 ^ 14) ≤ 256 * (2:ℝ) ^ eZ ∧ grow Bd 28 (2 ^ 14) / (2:ℝ) ^ eZ ≤ 1 / 24 := by
  have hz1 : (2:ℝ) ^ (34:ℤ) ≤ (2:ℝ) ^ eZ := zpow_le_zpow_right₀ (by norm_num) hZ1
  have hz2 : (2:ℝ) ^ eZ ≤ (2:ℝ) ^ (52:ℤ) := zpow_le_zpow_right₀ (by norm_num) hZ2
  have e34 : (2:ℝ) ^ (34:ℤ) = 2 ^ 34 := by norm_num
  have e52 : (2:ℝ) ^ (52:ℤ) = 2 ^ 52 := by norm_num
  have e56 : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
  rw [e34] at hz1; rw [e52] at hz2
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have gY := grow28 hB0 (show (0:ℝ) ≤ 2 ^ 14 by norm_num)
  have gX := grow28 hB0 (show (0:ℝ) ≤ (2:ℝ) ^ eZ + 2 ^ 20 by positivity)
  rw [e56]
  generalize (2:ℝ) ^ eZ = Z at *
  have hgY : grow Bd 28 (2 ^ 14) ≤ 702136674 := by
    refine gY.trans ?_
    have : (63:ℝ) / 50 * (2 ^ 14 + 56 * (Bd + 1)) ≤ 63 / 50 * (2 ^ 14 + 56 * (9950623 + 1)) := by gcongr
    exact this.trans (by norm_num)
  refine ⟨hB.trans (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    calc Bd * 1024 ≤ 9950623 * 1024 := by gcongr
      _ ≤ 2 ^ 34 := by norm_num
      _ ≤ Z := hz1
  · refine gX.trans ?_
    calc (63:ℝ) / 50 * (Z + 2 ^ 20 + 56 * (Bd + 1)) ≤ 63 / 50 * (2 ^ 52 + 2 ^ 20 + 56 * (9950623 + 1)) := by gcongr
      _ ≤ 2 ^ 56 := by norm_num
  · refine hgY.trans ?_
    calc (702136674:ℝ) ≤ 256 * 2 ^ 34 := by norm_num
      _ ≤ 256 * Z := by gcongr
  · rw [div_le_iff₀ hZ0]
    refine hgY.trans ?_
    calc (702136674:ℝ) ≤ 1 / 24 * 2 ^ 34 := by norm_num
      _ ≤ 1 / 24 * Z := by gcongr

end CertL
