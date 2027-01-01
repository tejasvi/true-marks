/-
NetSem2.Answer2: under contract v2 the final norm and the output head rank the written answer first, and the chain: after all original
layers of a real Qwen3 model (`held_layers2` with `layerBd_of_rows`) the right token has the strictly largest logit.
The head is any `V x d` matrix (`V` up to 2^18 or more, `d` up to 65536); the margin condition `AnsSpec2.win` is checked per token row
with whole numbers (the stored numbers times the whole numbers `u`).
-/
import NetSem2.Orig2

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T : ℕ}

/-- The answer vector `u` wins for token `r` under contract v2, with margin `μ`.  With the exact scores `L_t = Σ_c W_t[c] w_c u_c`
(head row `W_t`, final norm weight `w`) and their sizes `D_t = Σ_c |W_t[c] w_c u_c|`, every other token `t` trails by
`(D_r + D_t)/32 + μ`; the noise `κ` (the bound on the other entries of the stream, in units of `2^eZ`) times the size `Σ_c |W_t[c] w_c|`
of every head row is at most `μ / 8`.  (`μ = 1` is stage one's form; `μ` may be as small as 2^-40.) -/
structure AnsSpec2 (head : Fin V → Fin d → B16) (fnorm : Fin d → B16) (u : Fin d → ℤ) (r : Fin V) (κ μ : ℝ) : Prop where
  hf : ∀ t c, (head t c).fin
  hsz : ∀ t, ∑ c, |(head t c).val| ≤ 2 ^ 20
  nf : ∀ c, (fnorm c).fin ∧ |(fnorm c).val| ≤ 2 ^ 10
  mu : 1 / 2 ^ 40 ≤ μ
  off : ∀ t, κ * ∑ c, |(head t c).val * (fnorm c).val| ≤ μ / 8
  win : ∀ t, t ≠ r → (∑ c, |(head r c).val * (fnorm c).val * u c| + ∑ c, |(head t c).val * (fnorm c).val * u c|) / 32 + μ ≤
    ∑ c, (head r c).val * (fnorm c).val * u c - ∑ c, (head t c).val * (fnorm c).val * u c

/-- the last norm and the head applied to a stream that holds `u * 2^eZ` at the answer position (contract v2) -/
theorem final_logits2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz2 Ns d)
    (hhd : Sh2 Ws (Fin V) (Fin d)) {head : Fin V → Fin d → B16} {fnorm : Fin d → B16} {u : Fin d → ℤ} {r : Fin V} {eZ : ℤ}
    {X Y μ : ℝ} (hZ1 : 0 ≤ eZ) (hY0 : 0 ≤ Y) (hu : ∀ c, |u c| ≤ 256) (hYZ : Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : AnsSpec2 head fnorm u r (Y / (2:ℝ) ^ eZ) μ) (x : Fin T → Fin d → B16) (p : Fin T) (hH : Held x p u eZ X Y)
    (hX : X ≤ (2:ℝ) ^ (56:ℤ)) (t : Fin V) (ht : t ≠ r) :
    (K.lin head (K.norm fnorm x) p t).fin ∧ (K.lin head (K.norm fnorm x) p r).fin ∧
      (K.lin head (K.norm fnorm x) p t).val < (K.lin head (K.norm fnorm x) p r).val := by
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
  -- compare the two logits
  obtain ⟨hr, -⟩ := abs_le.mp (key r).2
  obtain ⟨-, ht'⟩ := abs_le.mp (key t).2
  have hw := hA.win t ht
  have o1 := hA.off r
  have o2 := hA.off t
  set Lr := ∑ c, (head r c).val * (fnorm c).val * u c with hLr
  set Lt := ∑ c, (head t c).val * (fnorm c).val * u c with hLt
  set Dr := ∑ c, |(head r c).val * (fnorm c).val * u c| with hDr
  set Dt := ∑ c, |(head t c).val * (fnorm c).val * u c| with hDt
  set Wr := ∑ c, |(head r c).val * (fnorm c).val| with hWr
  set Wt := ∑ c, |(head t c).val * (fnorm c).val| with hWt
  have hDr0 : 0 ≤ Dr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDt0 : 0 ≤ Dt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w1 := mul_le_mul_of_nonneg_left hw hσ0.le
  have o1' := mul_le_mul_of_nonneg_left o1 hσ0.le
  have o2' := mul_le_mul_of_nonneg_left o2 hσ0.le
  have hsr : 0 ≤ σ * Dr := mul_nonneg hσ0.le hDr0
  have hst : 0 ≤ σ * Dt := mul_nonneg hσ0.le hDt0
  have hσμ : 1 / 512 * (1 / 2 ^ 40) ≤ σ * μ := mul_le_mul hσ1 hA.mu (by positivity) hσ0.le
  have q60 : (2:ℝ) ^ (-60:ℤ) ≤ 1 / 2 ^ 55 := by
    calc (2:ℝ) ^ (-60:ℤ) ≤ (2:ℝ) ^ (-55:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 55 := by norm_num [zpow_neg]
  refine ⟨(key t).1, (key r).1, ?_⟩
  clear_value σ κ Lr Lt Dr Dt Wr Wt
  generalize (2:ℝ) ^ (-60:ℤ) = e4 at hr ht' q60
  linarith

/-- **The written answer survives the original layers.**  The stream after the added block holds `u * 2^eZ` exactly on the support of
`u` at the answer position and at most `Y` elsewhere (`Held`).  If every original layer of `N` has the bound `Bd <= 2^eZ / 1024` (for
example from `layerBd_of_rows`), then at the answer position the logits of the rest of the network (all original layers, the final norm and
the head: `Kernel.tail`) are finite and the right token `r` has the strictly largest one, on every machine that meets contract v2. -/
theorem answer_survives (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net V d H G m F)
    (hd : Sz2 Ns d) (hhd : Sh2 Ws (Fin V) (Fin d)) {Bd : ℝ} {Tl : ℕ} (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90)
    (hLs : ∀ L ∈ N.layers, LayerBd2 K N.grp L Bd Tl) {u : Fin d → ℤ} {r : Fin V} {eZ : ℤ} (hZ1 : 0 ≤ eZ)
    (hu : ∀ c, |u c| ≤ 256) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ Tl) {X Y μ : ℝ}
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hH : Held x p u eZ X Y) (hX : grow Bd N.layers.length X ≤ (2:ℝ) ^ (56:ℤ))
    (hY : grow Bd N.layers.length Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : AnsSpec2 N.head N.fnorm u r (grow Bd N.layers.length Y / (2:ℝ) ^ eZ) μ) (t : Fin V) (ht : t ≠ r) :
    (K.tail N x p t).fin ∧ (K.tail N x p r).fin ∧ (K.tail N x p t).val < (K.tail N x p r).val := by
  have hfin := held_layers2 hK hB0 hBd p hT u eZ hab N.layers x hLs hX0 hH hX
  have hY0' : 0 ≤ grow Bd N.layers.length Y := hY0.trans (le_grow hB0 _ hY0)
  exact final_logits2 hK heps heps1 hd hhd hZ1 hY0' hu hY hA _ p hfin hX t ht

/-- The same, with every original layer bounded by its certificate numbers (`LayerCert`: `RowBd` and `RowAr`, through
`layerBd_of_rows`), for sequences of at most `Tmax` tokens. -/
theorem answer_survives_rows (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net V d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (hhd : Sh2 Ws (Fin V) (Fin d))
    {Bd : ℝ} (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90) (hLs : ∀ L ∈ N.layers, LayerCert d L Bd) {u : Fin d → ℤ} {r : Fin V} {eZ : ℤ}
    (hZ1 : 0 ≤ eZ) (hu : ∀ c, |u c| ≤ 256) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (x : Fin T → Fin d → B16) (p : Fin T) (hT : T ≤ Tmax)
    {X Y μ : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hH : Held x p u eZ X Y) (hX : grow Bd N.layers.length X ≤ (2:ℝ) ^ (56:ℤ))
    (hY : grow Bd N.layers.length Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : AnsSpec2 N.head N.fnorm u r (grow Bd N.layers.length Y / (2:ℝ) ^ eZ) μ) (t : Fin V) (ht : t ≠ r) :
    (K.tail N x p t).fin ∧ (K.tail N x p r).fin ∧ (K.tail N x p t).val < (K.tail N x p r).val :=
  answer_survives hK heps heps1 N hd hhd hB0 hBd
    (fun L hL => layerBd_of_cert hK heps N.grp L hd hm hm2 hsq hsk hso hsg hsd (hLs L hL)) hZ1 hu hab x p hT hX0 hY0 hH hX hY hA t ht

/-- The same, with every original layer bounded row by row (`LayerCertW`: `RowBdW` and `RowArW`, through `layerBd_of_rowsW`). -/
theorem answer_survives_rowsW (hK : K.Ok2 eps m Tmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (N : Net V d H G m F)
    (hd : Sz2 Ns d) (hm : Sz2 Ns (2 * m)) (hm2 : 2 * m ≤ 1024)
    (hsq : Sh2 Ws (Fin H × HD m) (Fin d)) (hsk : Sh2 Ws (Fin G × HD m) (Fin d)) (hso : Sh2 Ws (Fin d) (Fin H × HD m))
    (hsg : Sh2 Ws (Fin F) (Fin d)) (hsd : Sh2 Ws (Fin d) (Fin F)) (hhd : Sh2 Ws (Fin V) (Fin d))
    {Bd : ℝ} (hB0 : 0 ≤ Bd) (hBd : Bd ≤ 2 ^ 90) (hLs : ∀ L ∈ N.layers, LayerCertW N.grp L Bd) {u : Fin d → ℤ} {r : Fin V}
    {eZ : ℤ} (hZ1 : 0 ≤ eZ) (hu : ∀ c, |u c| ≤ 256) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (x : Fin T → Fin d → B16) (p : Fin T)
    (hT : T ≤ Tmax) {X Y μ : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hH : Held x p u eZ X Y)
    (hX : grow Bd N.layers.length X ≤ (2:ℝ) ^ (56:ℤ)) (hY : grow Bd N.layers.length Y ≤ 256 * (2:ℝ) ^ eZ)
    (hA : AnsSpec2 N.head N.fnorm u r (grow Bd N.layers.length Y / (2:ℝ) ^ eZ) μ) (t : Fin V) (ht : t ≠ r) :
    (K.tail N x p t).fin ∧ (K.tail N x p r).fin ∧ (K.tail N x p t).val < (K.tail N x p r).val :=
  answer_survives hK heps heps1 N hd hhd hB0 hBd
    (fun L hL => layerBd_of_certW hK heps N.grp L hd hm hm2 hsq hsk hso hsg hsd (hLs L hL)) hZ1 hu hab x p hT hX0 hY0 hH hX hY hA t ht

end NetSem2
