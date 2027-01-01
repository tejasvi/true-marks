/-
R1.Mark4A: the marker row of the public Qwen3-4B after the input norm.  The marker row holds 1 at its 10
anchor columns and +0 elsewhere; with d = 2560 = 10 * 4^4 its mean square is 1/256, so every anchor normalises to 1/sqrt(1/256 + eps),
within 2^-16 relative (rms_tight) of a number within 0.021 of 16, hence (round_known) to exactly 16; every other entry to 0 (rms_zero).
With norm weights 1 the norm is the rms (norm_one2).  `mark_norm16`.
-/
import R1.Key4A

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem iv_16 : iv 16768 = 2 ^ 137 := by decide

theorem bv_16 : (bv 16768).fin ∧ (bv 16768).val = 16 ∧ 2 ≤ (bv 16768).ex ∧ lgap (bv 16768) = 2 ^ 129 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [val_iv, iv_16]
  norm_num [zpow_neg]

set_option maxHeartbeats 4000000 in
/-- **the marker row normalises to exactly 16 at its 10 anchors and to 0 elsewhere** -/
theorem mark_norm16 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hd : Sz2 Ns 2560)
    (n1 : Fin 2560 → B16) (hn1 : ∀ c, n1 c = bv 16256) {T : ℕ} (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (anc : Finset (Fin 2560)) (hanc : anc.card = 10) (hx : ∀ c, x j c = if c ∈ anc then bv 16256 else 0#16) (c : Fin 2560) :
    (K.norm n1 x j c).fin ∧ (K.norm n1 x j c).val = if c ∈ anc then 16 else 0 := by
  have hw : ∀ c, (n1 c).fin ∧ (n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  have hxv : ∀ c, (x j c).fin ∧ (x j c).val = if c ∈ anc then 1 else 0 := by
    intro c
    rw [hx c]
    split_ifs with h
    · exact bv_one
    · exact ⟨by decide, NetSem2.val_zero16⟩
  have hxf : ∀ c, (x j c).fin := fun c => (hxv c).1
  have hx56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro c; rw [(hxv c).2]; split_ifs <;> norm_num
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  have hone := norm_one2 hK.toOk2 heps0 n1 x j c (hw c) hxf hx56 hcard
  rw [hone.2.1]
  refine ⟨hone.1, ?_⟩
  split_ifs with hc
  · -- an anchor
    have hsum : ∑ c', (x j c').val ^ 2 = 10 := by
      have e : ∀ c', (x j c').val ^ 2 = if c' ∈ anc then 1 else 0 := by
        intro c'; rw [(hxv c').2]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun c' _ => e c', Finset.sum_boole]
      simp [hanc]
    have hrho2 : rho eps (x j) ^ 2 = 1 / 256 + eps := by
      rw [rho_sq heps0, hsum, Fintype.card_fin]; norm_num
    have hrpos := rho_pos heps0 (x j)
    set r := rho eps (x j) with hr_def
    set s0 := (x j c).val / r with hs0
    have hs0v : s0 = 1 / r := by rw [hs0, (hxv c).2, if_pos hc]
    have hs0pos : 0 < s0 := by rw [hs0v]; positivity
    have hs0sq : s0 ^ 2 = 256 / (1 + 256 * eps) := by
      rw [hs0v, div_pow, one_pow, hrho2]; field_simp
    have hs0le : s0 ≤ 16 := by
      have : s0 ^ 2 ≤ 16 ^ 2 := by
        rw [hs0sq, div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    have hs0ge15 : 15 ≤ s0 := by
      have : (15:ℝ) ^ 2 ≤ s0 ^ 2 := by
        rw [hs0sq, le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    have hclose : 16 - s0 ≤ 3 / 128 := by
      have h1 : (16 - s0) * (16 + s0) = 256 * (256 * eps) / (1 + 256 * eps) := by
        have : (16 - s0) * (16 + s0) = 256 - s0 ^ 2 := by ring
        rw [this, hs0sq]; field_simp; ring
      have h2 : 256 * (256 * eps) / (1 + 256 * eps) ≤ 65536 * eps := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h3 : 65536 * eps ≤ 65536 / 10 ^ 5 := by linarith
      nlinarith
    have hnormal : (2:ℝ) ^ (-126:ℤ) ≤ |(x j c).val / rho eps (x j)| := by
      rw [← hr_def, ← hs0, abs_of_pos hs0pos]
      have : (2:ℝ) ^ (-126:ℤ) ≤ 1 := by norm_num [zpow_neg]
      linarith
    obtain ⟨t, ht, hrt⟩ := hK.rms_tight x j hcard hxf hx56 c hnormal
    rw [← hr_def, ← hs0, abs_of_pos hs0pos] at ht
    have hts : |t - s0| ≤ 1 / 4096 := by
      have h16 : (2:ℝ) ^ (-16:ℤ) = 1 / 65536 := by norm_num [zpow_neg]
      rw [h16] at ht
      calc |t - s0| ≤ 1 / 65536 * s0 := ht
        _ ≤ 1 / 65536 * 16 := mul_le_mul_of_nonneg_left hs0le (by norm_num)
        _ = 1 / 4096 := by norm_num
    obtain ⟨hbf, hbv, hbex, hbl⟩ := bv_16
    have hk := round_known hbf hbex hrt (by
      rw [hbv, hbl]
      have e : |t - 16| ≤ |t - s0| + |s0 - 16| := by
        have : t - 16 = (t - s0) + (s0 - 16) := by ring
        rw [this]; exact abs_add_le _ _
      have e2 : |s0 - 16| = 16 - s0 := by rw [abs_of_nonpos (by linarith)]; ring
      have h129 : ((2 ^ 129 : ℤ) : ℝ) * (2:ℝ) ^ (-133:ℤ) = 1 / 16 := by norm_num [zpow_neg]
      rw [h129]
      linarith)
    rw [hk, hbv]
  · -- elsewhere
    have h0 : (x j c).val = 0 := by rw [(hxv c).2, if_neg hc]
    exact (rms_zero hK.toOk2 x j c hcard hxf hx56 h0).2

end R1
