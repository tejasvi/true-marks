/-
TM.VerdictGap (true-marks): the verdict gap at a mark.
* `logit_close2`: the bound inside `NetSem2.final_logits2` (its step `key`), as a lemma: every logit of the head is within
  sigma D_t / 50 + (103/100) sigma kappa W_t + 2^-60 of sigma L_t, sigma = 2^eZ / rho; the same proof, with only the range conditions of
  `AnsSpec2` (`HeadOK2`).
* `final_gap2`: with sigma >= 1 / Qp (from Held: rho^2 <= 2^(2 eZ) (sum u^2 / d + kappa^2 + 2^(-2 eZ))) and the per-row inequality
  (G + 2^-59) Qp <= L_v - L_t - (D_v + D_t)/50 - (103/100) kappa (W_v + W_t), the logit of v leads every other logit by at least G.
* `survive_gap4`: the same after the 36 original layers of Qwen3-4B, as `CertL4B.survive_range4` (a single eZ).
-/
import NetSem2.Answer2
import Cert.LayerChain4B

open scoped BigOperators
open B16 NetSem NetSem2

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- the range conditions of `AnsSpec2` that the logit bound needs -/
structure HeadOK2 (head : Fin V → Fin d → B16) (fnorm : Fin d → B16) : Prop where
  hf : ∀ t c, (head t c).fin
  hsz : ∀ t, ∑ c, |(head t c).val| ≤ 2 ^ 20
  nf : ∀ c, (fnorm c).fin ∧ |(fnorm c).val| ≤ 2 ^ 10

/-- **The logit bound** of `final_logits2` (its step `key`), for every row of the head. -/
theorem logit_close2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz2 Ns d)
    (hhd : Sh2 Ws (Fin V) (Fin d)) {head : Fin V → Fin d → B16} {fnorm : Fin d → B16} {u : Fin d → ℤ} {eZ : ℤ}
    {X Y : ℝ} (hZ1 : 0 ≤ eZ) (hY0 : 0 ≤ Y) (hu : ∀ c, |u c| ≤ 256) (hYZ : Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : HeadOK2 head fnorm) (x : Fin T → Fin d → B16) (p : Fin T) (hH : Held x p u eZ X Y)
    (hX : X ≤ (2:ℝ) ^ (56:ℤ)) (t : Fin V) :
    (K.lin head (K.norm fnorm x) p t).fin ∧
      |(K.lin head (K.norm fnorm x) p t).val - (2:ℝ) ^ eZ / rho eps (x p) * ∑ c, (head t c).val * (fnorm c).val * u c| ≤
        (2:ℝ) ^ eZ / rho eps (x p) * (∑ c, |(head t c).val * (fnorm c).val * u c|) / 50 +
          103 / 100 * ((2:ℝ) ^ eZ / rho eps (x p) * (Y / (2:ℝ) ^ eZ * ∑ c, |(head t c).val * (fnorm c).val|)) +
            (2:ℝ) ^ (-60:ℤ) := by
  have dR : (d:ℝ) ≤ 2 ^ 16 := hd.real
  set Z := (2:ℝ) ^ eZ with hZ
  have hZ0 : 0 < Z := by positivity
  set ρ := rho eps (x p) with hρ
  have hρ0 : 0 < ρ := rho_pos heps _
  set σ := Z / ρ with hσ
  have hσ0 : 0 < σ := by positivity
  set κ := Y / Z with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hxf : ∀ c, (x p c).fin := fun c => (hH.all p c).1
  have hxb : ∀ c, |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hH.all p c).2.trans hX
  have hcd : Sz2 Ns (Fintype.card (Fin d)) := by rw [Fintype.card_fin]; exact hd
  -- the scale is not too large
  have hZ1' : 1 ≤ Z := one_le_zpow₀ (by norm_num) hZ1
  have hxZ : ∀ c, |(x p c).val| ≤ 256 * Z := by
    intro c
    by_cases h0 : u c = 0
    · exact (hH.off c h0).trans hYZ
    · rw [hH.on c h0, abs_mul, abs_of_pos hZ0]
      have : |(u c : ℝ)| ≤ 256 := by exact_mod_cast hu c
      exact mul_le_mul_of_nonneg_right this hZ0.le
  have hρ2 : ρ ≤ 512 * Z := by
    have h1 : ρ ^ 2 ≤ (512 * Z) ^ 2 := by
      rw [hρ, rho_sq heps]
      have h2 : ∑ c, (x p c).val ^ 2 ≤ (Fintype.card (Fin d) : ℝ) * (256 * Z) ^ 2 := by
        calc ∑ c, (x p c).val ^ 2 ≤ ∑ _c : Fin d, (256 * Z) ^ 2 := Finset.sum_le_sum fun c _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hxZ c) 2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3 : (∑ c, (x p c).val ^ 2) / (Fintype.card (Fin d) : ℝ) ≤ (256 * Z) ^ 2 := by
        rcases eq_or_lt_of_le (show (0:ℝ) ≤ Fintype.card (Fin d) by positivity) with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]; linarith
      nlinarith
    exact (pow_le_pow_iff_left₀ hρ0.le (by positivity) (by norm_num)).mp h1
  have hσ1 : 1 / 512 ≤ σ := by rw [hσ, le_div_iff₀ hρ0]; linarith
  -- normalised entries against `σ w_c u_c`
  have hn : ∀ c, (K.norm fnorm x p c).fin ∧ |(K.norm fnorm x p c).val - σ * ((fnorm c).val * u c)| ≤
      σ / 100 * |(fnorm c).val * u c| + 101 / 100 * σ * κ * |(fnorm c).val| + (2:ℝ) ^ (-100:ℤ) := by
    intro c
    obtain ⟨h1, h2⟩ := norm_close2 hK heps fnorm x p c (hA.nf c).1 ((hA.nf c).2.trans (by norm_num)) hxf hxb hcd
    refine ⟨h1, ?_⟩
    have hq := (show (0:ℝ) ≤ (2:ℝ) ^ (-100:ℤ) by positivity)
    by_cases h0 : u c = 0
    · have h3 : |(fnorm c).val * ((x p c).val / ρ)| ≤ σ * κ * |(fnorm c).val| := by
        rw [abs_mul, abs_div, abs_of_pos hρ0]
        have e : σ * κ * |(fnorm c).val| = |(fnorm c).val| * (Y / ρ) := by rw [hσ, hκ]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hH.off c h0) hρ0.le) (abs_nonneg _)
      have h4 := abs_le_of_close h2
      rw [h0]; simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero, zero_div, zero_add]
      generalize (2:ℝ) ^ (-100:ℤ) = q at h4 hq ⊢
      linarith
    · have e : (fnorm c).val * ((x p c).val / ρ) = σ * ((fnorm c).val * u c) := by rw [hH.on c h0, hσ]; ring
      rw [e, abs_mul σ, abs_of_pos hσ0] at h2
      have : 0 ≤ 101 / 100 * σ * κ * |(fnorm c).val| := by positivity
      generalize (2:ℝ) ^ (-100:ℤ) = q at h2 hq ⊢
      linarith
  -- each logit against its exact value
  have key : ∀ t : Fin V, (K.lin head (K.norm fnorm x) p t).fin ∧
      |(K.lin head (K.norm fnorm x) p t).val - σ * ∑ c, (head t c).val * (fnorm c).val * u c| ≤
        σ * (∑ c, |(head t c).val * (fnorm c).val * u c|) / 50 +
          103 / 100 * (σ * (κ * ∑ c, |(head t c).val * (fnorm c).val|)) + (2:ℝ) ^ (-60:ℤ) := by
    intro t
    set L := ∑ c, (head t c).val * (fnorm c).val * u c with hL
    set Dt := ∑ c, |(head t c).val * (fnorm c).val * u c| with hD
    set Ww := ∑ c, |(head t c).val * (fnorm c).val| with hWw
    set W1 := ∑ c, |(head t c).val| with hW1
    have hD0 : 0 ≤ Dt := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hWw0 : 0 ≤ Ww := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hW10 : 0 ≤ W1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hLD : |L| ≤ Dt := Finset.abs_sum_le_sum_abs _ _
    -- entry by entry
    have h3 : ∀ c, |(head t c).val * (K.norm fnorm x p c).val - σ * ((head t c).val * (fnorm c).val * u c)| ≤
        σ / 100 * |(head t c).val * (fnorm c).val * u c| + 101 / 100 * σ * κ * |(head t c).val * (fnorm c).val| +
          (2:ℝ) ^ (-100:ℤ) * |(head t c).val| := by
      intro c
      have e : (head t c).val * (K.norm fnorm x p c).val - σ * ((head t c).val * (fnorm c).val * u c) =
          (head t c).val * ((K.norm fnorm x p c).val - σ * ((fnorm c).val * u c)) := by ring
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hn c).2 (abs_nonneg _)).trans (le_of_eq ?_)
      rw [mul_assoc (head t c).val, abs_mul (head t c).val ((fnorm c).val * u c), abs_mul (head t c).val (fnorm c).val]; ring
    have h3' : ∀ c, |(head t c).val * (K.norm fnorm x p c).val| ≤
        101 / 100 * σ * |(head t c).val * (fnorm c).val * u c| + 101 / 100 * σ * κ * |(head t c).val * (fnorm c).val| +
          (2:ℝ) ^ (-100:ℤ) * |(head t c).val| := by
      intro c
      have h5 := abs_le_of_close (h3 c)
      rw [abs_mul σ, abs_of_pos hσ0] at h5
      linarith
    -- crude sizes, needed only for the ranges of the contract
    have hnb : ∀ c, |(K.norm fnorm x p c).val| ≤ 2 ^ 27 := by
      intro c
      have h6 := (norm_le2 hK heps fnorm x p c (hA.nf c).1 ((hA.nf c).2.trans (by norm_num)) hxf hxb hcd).2
      have hyb : |(x p c).val / rho eps (x p)| ≤ 2 ^ 16 := (div_rho_le heps (x p) c).trans hcd.real
      have h7 : |(fnorm c).val| * |(x p c).val / rho eps (x p)| ≤ 2 ^ 10 * 2 ^ 16 :=
        mul_le_mul (hA.nf c).2 hyb (abs_nonneg _) (by positivity)
      have h8 : (2:ℝ) ^ (-100:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      generalize (2:ℝ) ^ (-100:ℤ) = q at h6 h8
      linarith
    have hQ47 : ∑ c, |(head t c).val * (K.norm fnorm x p c).val| ≤ 2 ^ 20 * 2 ^ 27 :=
      (sum_abs_mul_le (fun c => (head t c).val) (fun c => (K.norm fnorm x p c).val) hnb).trans
        (mul_le_mul_of_nonneg_right (hA.hsz t) (by positivity))
    have hsz : ∑ c, (|(head t c).val| + |(K.norm fnorm x p c).val|) ≤ (2:ℝ) ^ (44:ℤ) := by
      have h6 := size_le2 (head t) (K.norm fnorm x p) (hA.hsz t) hnb
      rw [Fintype.card_fin] at h6
      have h44 : (2:ℝ) ^ (44:ℤ) = 2 ^ 44 := by norm_num
      rw [h44]
      have : (d:ℝ) * 2 ^ 27 ≤ 2 ^ 16 * 2 ^ 27 := mul_le_mul_of_nonneg_right dR (by positivity)
      linarith
    obtain ⟨s, hr, hs⟩ := lin_err2 hK head (K.norm fnorm x) p t hhd (hA.hf t) (fun c => (hn c).1) (hQ47.trans (by norm_num))
      (s := 44) (by norm_num) hsz
    refine ⟨hr.fin, ?_⟩
    have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
    rw [h8] at hs
    set S := ∑ c, (head t c).val * (K.norm fnorm x p c).val with hS
    set Q := ∑ c, |(head t c).val * (K.norm fnorm x p c).val| with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h4 : |S - σ * L| ≤ σ / 100 * Dt + 101 / 100 * σ * κ * Ww + (2:ℝ) ^ (-100:ℤ) * W1 := by
      rw [hS, hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => h3 c).trans (le_of_eq ?_))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hD, hWw, hW1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have h5 : Q ≤ 101 / 100 * σ * Dt + 101 / 100 * σ * κ * Ww + (2:ℝ) ^ (-100:ℤ) * W1 := by
      rw [hQ]
      refine (Finset.sum_le_sum fun c _ => h3' c).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hD, hWw, hW1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have h81 : (2:ℝ) ^ ((44:ℤ) - 125) ≤ 1 / 2 ^ 70 := by
      calc (2:ℝ) ^ ((44:ℤ) - 125) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 ^ 70 := by norm_num [zpow_neg]
    have hSQ : |S| ≤ Q := Finset.abs_sum_le_sum_abs _ _
    have hsb : |s| ≤ (2:ℝ) ^ (120:ℤ) := by
      have h9 := abs_le_of_close hs
      rw [show (2:ℝ) ^ (120:ℤ) = 2 ^ 120 by norm_num]
      generalize (2:ℝ) ^ ((44:ℤ) - 125) = q at h9 h81
      have : (1:ℝ) / 2 ^ 70 ≤ 1 := by norm_num
      linarith
    have e := hr.err hsb
    have hσL : |σ * L| ≤ σ * Dt := by rw [abs_mul, abs_of_pos hσ0]; exact mul_le_mul_of_nonneg_left hLD hσ0.le
    have tri1 := abs_sub_le (K.lin head (K.norm fnorm x) p t).val s (σ * L)
    have tri2 := abs_sub_le s S (σ * L)
    have hs3 := abs_le_of_close (le_refl |s - σ * L|)
    have hW1b : (2:ℝ) ^ (-100:ℤ) * W1 ≤ (2:ℝ) ^ (-100:ℤ) * 2 ^ 20 :=
      mul_le_mul_of_nonneg_left (hA.hsz t) (by positivity)
    have q100 : (2:ℝ) ^ (-100:ℤ) * 2 ^ 20 ≤ 1 / 2 ^ 70 := by
      rw [show (2:ℝ) ^ 20 = (2:ℝ) ^ (20:ℤ) by norm_num, ← zpow_add₀ two_ne']
      calc (2:ℝ) ^ ((-100:ℤ) + 20) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 ^ 70 := by norm_num [zpow_neg]
    have hW1c := hW1b.trans q100
    have q134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 70 := by
      calc (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 ^ 70 := by norm_num [zpow_neg]
    have q60 : (1:ℝ) / 2 ^ 70 * 8 ≤ (2:ℝ) ^ (-60:ℤ) := by
      rw [show (1:ℝ) / 2 ^ 70 = (2:ℝ) ^ (-70:ℤ) by norm_num [zpow_neg]]
      have : (2:ℝ) ^ (-70:ℤ) * 2 ^ 10 = (2:ℝ) ^ (-60:ℤ) := by
        rw [show (2:ℝ) ^ 10 = (2:ℝ) ^ (10:ℤ) by norm_num, ← zpow_add₀ two_ne']; norm_num
      have h0 : (0:ℝ) < (2:ℝ) ^ (-70:ℤ) := by positivity
      nlinarith
    have hsD : 0 ≤ σ * Dt := mul_nonneg hσ0.le hD0
    have hsk : 0 ≤ σ * κ * Ww := mul_nonneg (mul_nonneg hσ0.le hκ0) hWw0
    have ek : σ * (κ * Ww) = σ * κ * Ww := by ring
    rw [ek]
    clear_value σ κ
    clear hW1b q100
    have e5pos : (0:ℝ) ≤ 1 / 2 ^ 70 := by positivity
    generalize (2:ℝ) ^ (-100:ℤ) * W1 = e1 at h4 h5 hW1c
    generalize (2:ℝ) ^ ((44:ℤ) - 125) = e2 at hs h81
    generalize (2:ℝ) ^ (-134:ℤ) = e3 at e q134
    generalize (2:ℝ) ^ (-60:ℤ) = e4 at q60 ⊢
    generalize (1:ℝ) / 2 ^ 70 = e5 at h81 hW1c q134 q60 e5pos
    linarith
  exact key t

/-- **The verdict gap.**  If the stream holds `u * 2^eZ` at the mark (Held), sigma >= 1 / Qp by the size of `u`, and every other row
trails `v` by the per-row inequality, then the logit of `v` leads every other logit by at least `Gp`. -/
theorem final_gap2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz2 Ns d)
    (hhd : Sh2 Ws (Fin V) (Fin d)) {head : Fin V → Fin d → B16} {fnorm : Fin d → B16} {u : Fin d → ℤ} {eZ : ℤ}
    {X Y : ℝ} (hZ1 : 0 ≤ eZ) (hY0 : 0 ≤ Y) (hu : ∀ c, |u c| ≤ 256) (hYZ : Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : HeadOK2 head fnorm) (x : Fin T → Fin d → B16) (p : Fin T) (hH : Held x p u eZ X Y)
    (hX : X ≤ (2:ℝ) ^ (56:ℤ)) {v : Fin V} {κ Qp Gp : ℝ} (hκ : Y / (2:ℝ) ^ eZ ≤ κ) (hQp : 0 < Qp)
    (hQ : (∑ c, ((u c : ℤ) : ℝ) ^ 2) / (d : ℝ) + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2) (hG0 : 0 ≤ Gp)
    (hgap : ∀ t, t ≠ v → (Gp + (2:ℝ) ^ (-59:ℤ)) * Qp ≤
      (∑ c, (head v c).val * (fnorm c).val * u c) - (∑ c, (head t c).val * (fnorm c).val * u c) -
        ((∑ c, |(head v c).val * (fnorm c).val * u c|) + (∑ c, |(head t c).val * (fnorm c).val * u c|)) / 50 -
        103 / 100 * κ * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|)))
    (t : Fin V) (ht : t ≠ v) :
    Gp ≤ (K.lin head (K.norm fnorm x) p v).val - (K.lin head (K.norm fnorm x) p t).val := by
  obtain ⟨-, hv⟩ := logit_close2 hK heps heps1 hd hhd hZ1 hY0 hu hYZ hA x p hH hX v
  obtain ⟨-, htt⟩ := logit_close2 hK heps heps1 hd hhd hZ1 hY0 hu hYZ hA x p hH hX t
  have hg := hgap t ht
  set Z := (2:ℝ) ^ eZ with hZ
  have hZ0 : 0 < Z := by positivity
  set ρ := rho eps (x p) with hρ
  have hρ0 : 0 < ρ := rho_pos heps _
  set σ := Z / ρ with hσ
  have hσ0 : 0 < σ := by positivity
  -- rho <= Z Qp
  have hYk : Y ≤ κ * Z := by rw [div_le_iff₀ hZ0] at hκ; linarith
  have hκ0 : 0 ≤ κ := le_trans (div_nonneg hY0 hZ0.le) hκ
  have hsq : ∀ c, (x p c).val ^ 2 ≤ Z ^ 2 * ((u c : ℤ) : ℝ) ^ 2 + Y ^ 2 := by
    intro c
    by_cases h0 : u c = 0
    · have h1 := hH.off c h0
      have h2 : (x p c).val ^ 2 ≤ Y ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : 0 ≤ Z ^ 2 * ((u c : ℤ) : ℝ) ^ 2 := by positivity
      linarith
    · rw [hH.on c h0]
      have h3 : 0 ≤ Y ^ 2 := by positivity
      nlinarith
  have hsum : (∑ c, (x p c).val ^ 2) ≤ Z ^ 2 * (∑ c, ((u c : ℤ) : ℝ) ^ 2) + (d : ℝ) * Y ^ 2 := by
    calc (∑ c, (x p c).val ^ 2) ≤ ∑ c : Fin d, (Z ^ 2 * ((u c : ℤ) : ℝ) ^ 2 + Y ^ 2) := Finset.sum_le_sum fun c _ => hsq c
      _ = Z ^ 2 * (∑ c, ((u c : ℤ) : ℝ) ^ 2) + (d : ℝ) * Y ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hρ2 : ρ ^ 2 ≤ (Z * Qp) ^ 2 := by
    rw [hρ, rho_sq heps, Fintype.card_fin]
    have hdd : (0:ℝ) ≤ d := by positivity
    have h1 : (∑ c, (x p c).val ^ 2) / (d : ℝ) ≤ Z ^ 2 * ((∑ c, ((u c : ℤ) : ℝ) ^ 2) / (d : ℝ)) + Y ^ 2 := by
      rcases eq_or_lt_of_le hdd with h | h
      · rw [← h, div_zero, div_zero, mul_zero, zero_add]; positivity
      · rw [div_le_iff₀ h]
        have e : (Z ^ 2 * ((∑ c, ((u c : ℤ) : ℝ) ^ 2) / (d : ℝ)) + Y ^ 2) * (d : ℝ) =
            Z ^ 2 * (∑ c, ((u c : ℤ) : ℝ) ^ 2) + (d : ℝ) * Y ^ 2 := by field_simp
        rw [e]; exact hsum
    have h2 : Y ^ 2 ≤ κ ^ 2 * Z ^ 2 := by
      have := pow_le_pow_left₀ hY0 hYk 2
      nlinarith
    have h3 : eps ≤ Z ^ 2 * (1 / Z ^ 2) := by
      rw [mul_one_div_cancel (by positivity)]; exact heps1
    have h4 : Z ^ 2 * ((∑ c, ((u c : ℤ) : ℝ) ^ 2) / (d : ℝ) + κ ^ 2 + 1 / Z ^ 2) ≤ Z ^ 2 * Qp ^ 2 :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    nlinarith
  have hρQ : ρ ≤ Z * Qp := by
    exact (pow_le_pow_iff_left₀ hρ0.le (by positivity) (by norm_num)).mp hρ2
  have hσQ : 1 ≤ σ * Qp := by
    rw [hσ, div_mul_eq_mul_div, le_div_iff₀ hρ0]; linarith
  -- the two bounds
  have hv' := (abs_le.mp hv).1
  have ht' := (abs_le.mp htt).2
  have hW0v : 0 ≤ ∑ c, |(head v c).val * (fnorm c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW0t : 0 ≤ ∑ c, |(head t c).val * (fnorm c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk' : Y / Z * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|)) ≤
      κ * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|)) :=
    mul_le_mul_of_nonneg_right hκ (by linarith)
  have hG' : 0 ≤ Gp + (2:ℝ) ^ (-59:ℤ) := by positivity
  have hmain : σ * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) ≤ σ * ((∑ c, (head v c).val * (fnorm c).val * u c) -
      (∑ c, (head t c).val * (fnorm c).val * u c) -
      ((∑ c, |(head v c).val * (fnorm c).val * u c|) + (∑ c, |(head t c).val * (fnorm c).val * u c|)) / 50 -
      103 / 100 * κ * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|))) :=
    mul_le_mul_of_nonneg_left hg hσ0.le
  have hσG : Gp + (2:ℝ) ^ (-59:ℤ) ≤ σ * ((Gp + (2:ℝ) ^ (-59:ℤ)) * Qp) := by nlinarith
  have e59 : (2:ℝ) ^ (-60:ℤ) + (2:ℝ) ^ (-60:ℤ) = (2:ℝ) ^ (-59:ℤ) := by
    rw [← two_mul, show (-59:ℤ) = 1 + (-60) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
  have hσk : σ * (Y / Z * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|))) ≤
      σ * (κ * ((∑ c, |(head v c).val * (fnorm c).val|) + (∑ c, |(head t c).val * (fnorm c).val|))) :=
    mul_le_mul_of_nonneg_left hk' hσ0.le
  nlinarith [hv', ht', hmain, hσG, e59, hσk]

/-- **Every logit is small**: with sigma <= 1 (the stored u has sum u^2 >= d) and every row size at most Wr, every logit is finite and
at most (256 * 51/50 + 103/100 kappa) Wr + 2^-60 in size. -/
theorem logit_small (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz2 Ns d)
    (hhd : Sh2 Ws (Fin V) (Fin d)) {head : Fin V → Fin d → B16} {fnorm : Fin d → B16} {u : Fin d → ℤ} {eZ : ℤ}
    {X Y : ℝ} (hZ1 : 0 ≤ eZ) (hY0 : 0 ≤ Y) (hu : ∀ c, |u c| ≤ 256) (hYZ : Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : HeadOK2 head fnorm) (x : Fin T → Fin d → B16) (p : Fin T) (hH : Held x p u eZ X Y)
    (hX : X ≤ (2:ℝ) ^ (56:ℤ)) {κ Wr : ℝ} (hκ : Y / (2:ℝ) ^ eZ ≤ κ) (hd0 : 0 < d)
    (hus : (d : ℝ) ≤ ∑ c, ((u c : ℤ) : ℝ) ^ 2) (hWr : ∀ t, ∑ c, |(head t c).val * (fnorm c).val| ≤ Wr) (t : Fin V) :
    (K.lin head (K.norm fnorm x) p t).fin ∧
      |(K.lin head (K.norm fnorm x) p t).val| ≤ (256 * 51 / 50 + 103 / 100 * κ) * Wr + (2:ℝ) ^ (-60:ℤ) := by
  obtain ⟨hfin, hb⟩ := logit_close2 hK heps heps1 hd hhd hZ1 hY0 hu hYZ hA x p hH hX t
  refine ⟨hfin, ?_⟩
  set Z := (2:ℝ) ^ eZ with hZ
  have hZ0 : 0 < Z := by positivity
  set ρ := rho eps (x p) with hρ
  have hρ0 : 0 < ρ := rho_pos heps _
  set σ := Z / ρ with hσ
  have hσ0 : 0 < σ := by positivity
  -- sigma <= 1
  have hsq : ∀ c, Z ^ 2 * ((u c : ℤ) : ℝ) ^ 2 ≤ (x p c).val ^ 2 := by
    intro c
    by_cases h0 : u c = 0
    · rw [h0]; simp only [Int.cast_zero]; nlinarith [sq_nonneg (x p c).val]
    · rw [hH.on c h0]; nlinarith
  have hsum : Z ^ 2 * (∑ c, ((u c : ℤ) : ℝ) ^ 2) ≤ ∑ c, (x p c).val ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hsq c
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hρZ : Z ^ 2 ≤ ρ ^ 2 := by
    rw [hρ, rho_sq heps, Fintype.card_fin]
    have h1 : Z ^ 2 ≤ (∑ c, (x p c).val ^ 2) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]
      have := mul_le_mul_of_nonneg_left hus (by positivity : (0:ℝ) ≤ Z ^ 2)
      linarith
    linarith
  have hρZ' : Z ≤ ρ := (pow_le_pow_iff_left₀ hZ0.le hρ0.le (by norm_num)).mp hρZ
  have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one hρ0]; exact hρZ'
  -- the sizes
  have hD : ∑ c, |(head t c).val * (fnorm c).val * u c| ≤ 256 * ∑ c, |(head t c).val * (fnorm c).val| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul]
    have h1 : |((u c : ℤ) : ℝ)| ≤ 256 := by exact_mod_cast hu c
    nlinarith [abs_nonneg ((head t c).val * (fnorm c).val)]
  have hL : |∑ c, (head t c).val * (fnorm c).val * u c| ≤ ∑ c, |(head t c).val * (fnorm c).val * u c| :=
    Finset.abs_sum_le_sum_abs _ _
  have hW0 : 0 ≤ ∑ c, |(head t c).val * (fnorm c).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk0 : 0 ≤ Y / Z := div_nonneg hY0 hZ0.le
  have hκ0 : 0 ≤ κ := le_trans hk0 hκ
  have hWt := hWr t
  have habs : |(K.lin head (K.norm fnorm x) p t).val| ≤ σ * |∑ c, (head t c).val * (fnorm c).val * u c| +
      (σ * (∑ c, |(head t c).val * (fnorm c).val * u c|) / 50 +
        103 / 100 * (σ * (Y / Z * ∑ c, |(head t c).val * (fnorm c).val|)) + (2:ℝ) ^ (-60:ℤ)) := by
    have h1 := abs_sub_abs_le_abs_sub (K.lin head (K.norm fnorm x) p t).val (σ * ∑ c, (head t c).val * (fnorm c).val * u c)
    rw [abs_mul, abs_of_pos hσ0] at h1
    linarith
  set Dt := ∑ c, |(head t c).val * (fnorm c).val * u c| with hDt
  set Wt := ∑ c, |(head t c).val * (fnorm c).val| with hWt'
  set Lt := |∑ c, (head t c).val * (fnorm c).val * u c| with hLt
  have hD0 : 0 ≤ Dt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : σ * Lt ≤ Dt := le_trans (mul_le_of_le_one_left (abs_nonneg _) hσ1) hL
  have h2 : σ * Dt / 50 ≤ Dt / 50 := by
    have := mul_le_of_le_one_left hD0 hσ1
    linarith
  have h3 : σ * (Y / Z * Wt) ≤ κ * Wt := by
    have e1 : σ * (Y / Z * Wt) ≤ Y / Z * Wt := mul_le_of_le_one_left (mul_nonneg hk0 hW0) hσ1
    have e2 : Y / Z * Wt ≤ κ * Wt := mul_le_mul_of_nonneg_right hκ hW0
    linarith
  have h5 : κ * Wt ≤ κ * Wr := mul_le_mul_of_nonneg_left hWt hκ0
  have e : (256 * 51 / 50 + 103 / 100 * κ) * Wr + (2:ℝ) ^ (-60:ℤ) = 256 * 51 / 50 * Wr + 103 / 100 * (κ * Wr) + (2:ℝ) ^ (-60:ℤ) := by ring
  rw [e]
  linarith

/-- **Every logit is small after the 36 original layers** (the bookkeeping of `survive_gap4`). -/
theorem survive_small4 {K : Kernel} {eps : ℝ} {m Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G F : ℕ}
    (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net V d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (hhd : Sh2 Ws (Fin V) (Fin d))
    {Bd Bmax : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ Bmax) (hLs : ∀ L ∈ N.layers, LayerCertW N.grp L Bd) (hlen : N.layers.length = 36)
    {u : Fin d → ℤ} (hu : ∀ c, |u c| ≤ 256) {eZ : ℤ} {umax Ymax : ℝ} (h0u : 0 ≤ umax)
    (n0 : 0 ≤ eZ) (n1 : Bmax ≤ 2 ^ 90) (n2 : Bmax * 1024 ≤ (2:ℝ) ^ eZ)
    (n3 : 4 / 3 * (umax * (2:ℝ) ^ eZ + 2 ^ 20 + 72 * (Bmax + 1)) ≤ 2 ^ 56)
    (n4 : 4 / 3 * (Ymax + 72 * (Bmax + 1)) ≤ 256 * (2:ℝ) ^ eZ)
    (hA : HeadOK2 N.head N.fnorm) {κ Wr : ℝ} (hκ : 4 / 3 * (Ymax + 72 * (Bmax + 1)) / (2:ℝ) ^ eZ ≤ κ) (hd0 : 0 < d)
    (hus : (d : ℝ) ≤ ∑ c, ((u c : ℤ) : ℝ) ^ 2) (hWr : ∀ t, ∑ c, |(N.head t c).val * (N.fnorm c).val| ≤ Wr)
    {T : ℕ} (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ Tmax) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax)
    (hH : Held x p u eZ (umax * (2:ℝ) ^ eZ + 2 ^ 20) Y) (t : Fin V) :
    (K.tail N x p t).fin ∧ |(K.tail N x p t).val| ≤ (256 * 51 / 50 + 103 / 100 * κ) * Wr + (2:ℝ) ^ (-60:ℤ) := by
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have hX0 : (0:ℝ) ≤ umax * (2:ℝ) ^ eZ + 2 ^ 20 := by positivity
  have gX := CertL4B.grow36 hB0 hX0
  have gY := CertL4B.grow36 hB0 hY0
  have e56 : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
  have hab : Bd ≤ (2:ℝ) ^ eZ / 1024 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hBd : Bd ≤ 2 ^ 90 := hB.trans n1
  have hXc : grow Bd 36 (umax * (2:ℝ) ^ eZ + 2 ^ 20) ≤ (2:ℝ) ^ (56:ℤ) := by
    rw [e56]; refine gX.trans (le_trans ?_ n3); linarith
  have hkb : 4 / 3 * (Y + 72 * (Bd + 1)) ≤ 4 / 3 * (Ymax + 72 * (Bmax + 1)) := by linarith
  have hYc : grow Bd 36 Y ≤ 256 * (2:ℝ) ^ eZ := (gY.trans hkb).trans n4
  have hY'0 : 0 ≤ grow Bd 36 Y := hY0.trans (le_grow hB0 36 hY0)
  have hk1 : grow Bd 36 Y / (2:ℝ) ^ eZ ≤ κ :=
    le_trans (div_le_div_of_nonneg_right (gY.trans hkb) hZ0.le) hκ
  have hLs2 : ∀ L ∈ N.layers, LayerBd2 K N.grp L Bd Tmax :=
    fun L hL => layerBd_of_certW hK heps N.grp L hd hm hm2 hsq hsk hso hsg hsd (hLs L hL)
  rw [← hlen] at hXc hYc hY'0 hk1
  have hfin := held_layers2 hK hB0 hBd p hT u eZ hab N.layers x hLs2 hX0 hH hXc
  exact logit_small hK heps heps1 hd hhd n0 hY'0 hu hYc hA _ p hfin hXc hk1 hd0 hus hWr t

/-- **The verdict gap after the 36 original layers** (Qwen3-4B; `CertL4B.survive_range4` with one eZ and the gap). -/
theorem survive_gap4 {K : Kernel} {eps : ℝ} {m Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G F : ℕ}
    (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net V d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (hhd : Sh2 Ws (Fin V) (Fin d))
    {Bd Bmax : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ Bmax) (hLs : ∀ L ∈ N.layers, LayerCertW N.grp L Bd) (hlen : N.layers.length = 36)
    {u : Fin d → ℤ} (hu : ∀ c, |u c| ≤ 256) {eZ : ℤ} {umax Ymax : ℝ} (h0u : 0 ≤ umax)
    (n0 : 0 ≤ eZ) (n1 : Bmax ≤ 2 ^ 90) (n2 : Bmax * 1024 ≤ (2:ℝ) ^ eZ)
    (n3 : 4 / 3 * (umax * (2:ℝ) ^ eZ + 2 ^ 20 + 72 * (Bmax + 1)) ≤ 2 ^ 56)
    (n4 : 4 / 3 * (Ymax + 72 * (Bmax + 1)) ≤ 256 * (2:ℝ) ^ eZ)
    (hA : HeadOK2 N.head N.fnorm) {v : Fin V} {κ Qp Gp : ℝ}
    (hκ : 4 / 3 * (Ymax + 72 * (Bmax + 1)) / (2:ℝ) ^ eZ ≤ κ) (hQp : 0 < Qp)
    (hQ : (∑ c, ((u c : ℤ) : ℝ) ^ 2) / (d : ℝ) + κ ^ 2 + 1 / ((2:ℝ) ^ eZ) ^ 2 ≤ Qp ^ 2) (hG0 : 0 ≤ Gp)
    (hgap : ∀ t, t ≠ v → (Gp + (2:ℝ) ^ (-59:ℤ)) * Qp ≤
      (∑ c, (N.head v c).val * (N.fnorm c).val * u c) - (∑ c, (N.head t c).val * (N.fnorm c).val * u c) -
        ((∑ c, |(N.head v c).val * (N.fnorm c).val * u c|) + (∑ c, |(N.head t c).val * (N.fnorm c).val * u c|)) / 50 -
        103 / 100 * κ * ((∑ c, |(N.head v c).val * (N.fnorm c).val|) + (∑ c, |(N.head t c).val * (N.fnorm c).val|)))
    {T : ℕ} (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ Tmax) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ Ymax)
    (hH : Held x p u eZ (umax * (2:ℝ) ^ eZ + 2 ^ 20) Y) (t : Fin V) (ht : t ≠ v) :
    Gp ≤ (K.tail N x p v).val - (K.tail N x p t).val := by
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  have hX0 : (0:ℝ) ≤ umax * (2:ℝ) ^ eZ + 2 ^ 20 := by positivity
  have gX := CertL4B.grow36 hB0 hX0
  have gY := CertL4B.grow36 hB0 hY0
  have e56 : (2:ℝ) ^ (56:ℤ) = 2 ^ 56 := by norm_num
  have hab : Bd ≤ (2:ℝ) ^ eZ / 1024 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hBd : Bd ≤ 2 ^ 90 := hB.trans n1
  have hXc : grow Bd 36 (umax * (2:ℝ) ^ eZ + 2 ^ 20) ≤ (2:ℝ) ^ (56:ℤ) := by
    rw [e56]; refine gX.trans (le_trans ?_ n3); linarith
  have hkb : 4 / 3 * (Y + 72 * (Bd + 1)) ≤ 4 / 3 * (Ymax + 72 * (Bmax + 1)) := by linarith
  have hYc : grow Bd 36 Y ≤ 256 * (2:ℝ) ^ eZ := (gY.trans hkb).trans n4
  have hY'0 : 0 ≤ grow Bd 36 Y := hY0.trans (le_grow hB0 36 hY0)
  have hk1 : grow Bd 36 Y / (2:ℝ) ^ eZ ≤ κ :=
    le_trans (div_le_div_of_nonneg_right (gY.trans hkb) hZ0.le) hκ
  have hLs2 : ∀ L ∈ N.layers, LayerBd2 K N.grp L Bd Tmax :=
    fun L hL => layerBd_of_certW hK heps N.grp L hd hm hm2 hsq hsk hso hsg hsd (hLs L hL)
  rw [← hlen] at hXc hYc hY'0 hk1
  have hfin := held_layers2 hK hB0 hBd p hT u eZ hab N.layers x hLs2 hX0 hH hXc
  exact final_gap2 hK heps heps1 hd hhd n0 hY'0 hu hYc hA _ p hfin hXc hk1 hQp hQ hG0 hgap t ht

end NetSem2
