/-
NetSem.Blank: rows that are known exactly.  The marker's row ("blank sheet") has one large anchor entry and otherwise zeros; after the
norm it is again known exactly, because rounding to 8 bits removes the small error of the reciprocal square root.
-/
import NetSem.Ident

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {m0 Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- with weight 1 the norm returns a rounded value whose argument is within 2^-14 of the exact one -/
theorem norm_one (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ ∃ t r, |t - (x i c).val / rho eps (x i)| ≤ |(x i c).val / rho eps (x i)| / 16384 ∧ IsRound t r ∧
      (K.norm w x i c).val = r.val := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hn hx hxb c
  have h14 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num [zpow_neg]
  rw [h14] at ht
  have hXb := (div_rho_le heps (x i) c).trans hn.real
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have htb := abs_le_of_close ht
  have hX0 := abs_nonneg ((x i c).val / rho eps (x i))
  have hrb : |(K.rms x i c).val| ≤ 2 ^ 120 := by
    have e1 := hr.err (by rw [h120]; norm_num at hXb ⊢; linarith)
    have e2 := abs_le_of_close e1
    have hsm : ∀ q : ℝ, q ≤ 1 / 2 → |(K.rms x i c).val| ≤ |t| + (|t| / 256 + q) → |(K.rms x i c).val| ≤ 2 ^ 120 := by
      intro q hq hh; norm_num at hXb ⊢; linarith
    exact hsm _ (two_zpow_small (by norm_num)) e2
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw.1 hr.fin (by
    simp only [hw.2, one_mul]; rw [h120]; exact hrb)
  simp only [hw.2, one_mul] at hm
  exact ⟨hm.fin, t, K.rms x i c, by linarith, hr, hm.exact hr.fin rfl⟩

theorem norm_zero (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz Ns (Fintype.card κ)) (h0 : (x i c).val = 0) : (K.norm w x i c).fin ∧ (K.norm w x i c).val = 0 := by
  obtain ⟨h1, t, r, h2, h3, h4⟩ := norm_one hK heps w x i c hw hx hxb hn
  rw [h0, zero_div, abs_zero, zero_div, sub_zero] at h2
  have : t = 0 := abs_nonpos_iff.mp h2
  rw [this] at h3
  exact ⟨h1, by rw [h4]; exact h3.zero⟩

/-- if the exact scale is 1/8 up to 2^-13, the norm divides a representable entry by exactly 8 -/
theorem norm_eighth (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz Ns (Fintype.card κ)) (hr1 : 8 ≤ rho eps (x i)) (hr2 : rho eps (x i) ≤ 8 * (1 + 1 / 8192))
    (z e : ℤ) (hz : |z| ≤ 256) (he : -130 ≤ e) (he' : e ≤ 100) (hv : (x i c).val = z * (2:ℝ) ^ e) :
    (K.norm w x i c).fin ∧ (K.norm w x i c).val = z * (2:ℝ) ^ (e - 3) := by
  by_cases h0 : (x i c).val = 0
  · obtain ⟨h1, h2⟩ := norm_zero hK heps w x i c hw hx hxb hn h0
    refine ⟨h1, ?_⟩
    rw [h2]
    have : (z:ℝ) = 0 := by
      rw [h0] at hv; rcases mul_eq_zero.mp hv.symm with h | h
      · exact h
      · exact absurd h (by positivity)
    rw [this, zero_mul]
  · obtain ⟨h1, t, r, h2, h3, h4⟩ := norm_one hK heps w x i c hw hx hxb hn
    refine ⟨h1, ?_⟩
    obtain ⟨b, hb1, hb2⟩ := exists_val z (e - 3) hz (by omega) (by omega)
    set X := (x i c).val with hX
    set ρ := rho eps (x i) with hρ
    have hρ0 : 0 < ρ := by linarith
    have hb3 : b.val = X / 8 := by
      rw [hb2, hv, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num; ring
    have hbne : b.val ≠ 0 := by rw [hb3]; exact div_ne_zero h0 (by norm_num)
    have h5 : |X / ρ - X / 8| ≤ |X / 8| / 8192 := by
      have e1 : X / ρ - X / 8 = (X / 8) * ((8 - ρ) / ρ) := by field_simp
      rw [e1, abs_mul]
      have e2 : |(8 - ρ) / ρ| ≤ 1 / 8192 := by
        rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0, abs_of_nonpos (by linarith)]; linarith
      calc |X / 8| * |(8 - ρ) / ρ| ≤ |X / 8| * (1 / 8192) := mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
        _ = _ := by ring
    have h6 := abs_le_of_close h5
    have h7 : |t - b.val| ≤ |b.val| / 1024 := by
      rw [hb3]
      have h8 : |t - X / 8| ≤ |t - X / ρ| + |X / ρ - X / 8| := abs_sub_le _ _ _
      have h9 := abs_nonneg (X / 8)
      linarith
    rw [h4, h3.snap hb1 hbne h7, hb2]

/-- the scale of a row that holds one anchor `8*α` with `α^2 = d`, a tiny entry, and zeros -/
theorem blank_rho {d : ℕ} (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) (x : Fin d → B16) (c0 c1 : Fin d) (h01 : c0 ≠ c1) {α y : ℝ}
    (hα : 1 ≤ α) (hd : (d:ℝ) = α ^ 2) (h0 : (x c0).val = 8 * α) (h1 : (x c1).val = y) (hy : |y| ≤ 1 / 1024)
    (hz : ∀ c, c ≠ c0 → c ≠ c1 → (x c).val = 0) : 8 ≤ rho eps x ∧ rho eps x ≤ 8 * (1 + 1 / 8192) := by
  have hpos := rho_pos heps x
  have hsq := rho_sq heps x
  have hsum : ∑ c, (x c).val ^ 2 = (8 * α) ^ 2 + y ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {c0, c1}) (fun c _ hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [hz c hc.1 hc.2]; norm_num)]
    rw [Finset.sum_pair h01, h0, h1]
  rw [hsum, Fintype.card_fin, hd] at hsq
  have hα2 : 0 < α ^ 2 := by positivity
  have hy2 : y ^ 2 ≤ 1 / 1048576 := by
    have := sq_le_sq' (by linarith [abs_nonneg y, neg_abs_le y] : -(1/1024:ℝ) ≤ y) ((le_abs_self y).trans hy)
    norm_num at this ⊢; linarith
  have e1 : ((8 * α) ^ 2 + y ^ 2) / α ^ 2 = 64 + y ^ 2 / α ^ 2 := by field_simp; ring
  rw [e1] at hsq
  have hq0 : 0 ≤ y ^ 2 / α ^ 2 := by positivity
  have hq1 : y ^ 2 / α ^ 2 ≤ 1 / 1048576 := by
    rw [div_le_iff₀ hα2]; nlinarith
  constructor
  · nlinarith
  · have : rho eps x ^ 2 ≤ (8 * (1 + 1 / 8192)) ^ 2 := by rw [hsq]; norm_num at heps2 ⊢; linarith
    exact (pow_le_pow_iff_left₀ hpos.le (by norm_num) (by norm_num)).mp this

/-- **the blank sheet after a norm**: anchor `α`, the tiny entry divided by 8, zeros elsewhere — all exact -/
theorem blank_norm {d : ℕ} (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) {I : Type} (w : Fin d → B16)
    (x : I → Fin d → B16) (i : I) (c0 c1 : Fin d) (h01 : c0 ≠ c1) (hw : ∀ c, (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin)
    (dszN : Sz Ns d) (k : ℤ) (hk : 0 ≤ k) (hd : (d:ℝ) = ((2:ℝ) ^ k) ^ 2) (h0 : (x i c0).val = 8 * (2:ℝ) ^ k)
    (z e : ℤ) (hz : |z| ≤ 256) (he : -130 ≤ e) (he' : e ≤ 100) (h1 : (x i c1).val = z * (2:ℝ) ^ e) (hy : |(x i c1).val| ≤ 1 / 1024)
    (h2 : ∀ c, c ≠ c0 → c ≠ c1 → (x i c).val = 0) :
    (∀ c, (K.norm w x i c).fin) ∧ (K.norm w x i c0).val = (2:ℝ) ^ k ∧ (K.norm w x i c1).val = z * (2:ℝ) ^ (e - 3) ∧
      ∀ c, c ≠ c0 → c ≠ c1 → (K.norm w x i c).val = 0 := by
  have dsz : (d:ℝ) ≤ 2 ^ 12 := by
    have : (d:ℝ) ≤ 1024 := by exact_mod_cast dszN.1
    linarith
  have hα : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_zpow₀ (by norm_num) hk
  obtain ⟨hr1, hr2⟩ := blank_rho heps heps2 (x i) c0 c1 h01 hα hd h0 rfl hy h2
  have hα2 : (2:ℝ) ^ k ≤ 2 ^ 12 := by nlinarith
  have hk12 : k ≤ 12 := by
    have : (2:ℝ) ^ k ≤ (2:ℝ) ^ (12:ℤ) := by rw [show (2:ℝ) ^ (12:ℤ) = 2 ^ 12 by norm_num]; exact hα2
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
  have hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ) := by
    intro c; rw [h60]
    by_cases hc0 : c = c0
    · rw [hc0, h0, abs_of_pos (by positivity)]; norm_num at hα2 ⊢; linarith
    · by_cases hc1 : c = c1
      · rw [hc1]; exact hy.trans (by norm_num)
      · rw [h2 c hc0 hc1]; norm_num
  have hn : Sz Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact dszN
  have a0 := norm_eighth hK heps w x i c0 (hw c0) hx hxb hn hr1 hr2 1 (k + 3) (by norm_num) (by omega) (by omega) (by
    rw [h0, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num; ring)
  have a1 := norm_eighth hK heps w x i c1 (hw c1) hx hxb hn hr1 hr2 z e hz he he' h1
  refine ⟨fun c => (norm_one hK heps w x i c (hw c) hx hxb hn).1, ?_, a1.2, fun c hc0 hc1 => (norm_zero hK heps w x i c (hw c) hx hxb hn (h2 c hc0 hc1)).2⟩
  rw [a0.2]; simp

end NetSem
