/-
NetSem.Answer: guarantee (a).  On every input of the stated domain the right token has the strictly largest logit.
-/
import NetSem.Orig

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {V d H G m F T N : ℕ}

/-- The answer vector `u` wins for token `r`: exact scores `Σ W_t w u` lead by a margin that covers every rounding error. -/
structure AnsSpec (head : Fin V → Fin d → B16) (fnorm : Fin d → B16) (u : Fin d → ℤ) (r : Fin V) (κ : ℝ) : Prop where
  hf : ∀ t c, (head t c).fin
  hsz : ∀ t, ∑ c, |(head t c).val| ≤ 2 ^ 20
  nf : ∀ c, (fnorm c).fin ∧ |(fnorm c).val| ≤ 2 ^ 10
  off : ∀ t, κ * ∑ c, |(head t c).val * (fnorm c).val| ≤ 1 / 8
  win : ∀ t, t ≠ r → (∑ c, |(head r c).val * (fnorm c).val * u c| + ∑ c, |(head t c).val * (fnorm c).val * u c|) / 64 + 1 ≤
    ∑ c, (head r c).val * (fnorm c).val * u c - ∑ c, (head t c).val * (fnorm c).val * u c

/-- the last norm and the head applied to a stream that holds `u * 2^eZ` -/
theorem final_logits (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps1 : eps ≤ 1) (hd : Sz Ns d) (hhd : Sh Ws (Fin V) (Fin d)) {head : Fin V → Fin d → B16} {fnorm : Fin d → B16}
    {u : Fin d → ℤ} {r : Fin V} {eZ : ℤ} {X Y : ℝ} (hZ1 : 0 ≤ eZ) (hY0 : 0 ≤ Y) (hu : ∀ c, |u c| ≤ 256)
    (hYZ : Y ≤ 256 * (2:ℝ) ^ eZ) (hA : AnsSpec head fnorm u r (Y / (2:ℝ) ^ eZ)) (x : Fin T → Fin d → B16) (p : Fin T)
    (hH : Held x p u eZ X Y) (hX : X ≤ (2:ℝ) ^ (56:ℤ)) (t : Fin V) (ht : t ≠ r) :
    (K.lin head (K.norm fnorm x) p t).fin ∧ (K.lin head (K.norm fnorm x) p r).fin ∧
      (K.lin head (K.norm fnorm x) p t).val < (K.lin head (K.norm fnorm x) p r).val := by
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hd.1
  have hdpos : (0:ℝ) ≤ d := by positivity
  set Z := (2:ℝ) ^ eZ with hZ
  have hZ0 : 0 < Z := by positivity
  have hZ1' : 1 ≤ Z := one_le_zpow₀ (by norm_num) hZ1
  set ρ := rho eps (x p) with hρ
  have hρ0 : 0 < ρ := rho_pos heps _
  set σ := Z / ρ with hσ
  have hσ0 : 0 < σ := by positivity
  set κ := Y / Z with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hxf : ∀ c, (x p c).fin := fun c => (hH.all p c).1
  have hxb : ∀ c, |(x p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hH.all p c).2.trans hX
  -- the scale is not too large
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
  -- normalised entries
  have hq0 : (0:ℝ) < (2:ℝ) ^ (-110:ℤ) := by positivity
  have hn : ∀ c, (K.norm fnorm x p c).fin ∧ |(K.norm fnorm x p c).val - σ * ((fnorm c).val * u c)| ≤
      σ * |(fnorm c).val * u c| / 125 + σ * (κ * |(fnorm c).val|) * (126 / 125) + (2:ℝ) ^ (-110:ℤ) := by
    intro c
    obtain ⟨h1, h2⟩ := norm_spec hK heps fnorm x p c (hA.nf c).1 ((hA.nf c).2.trans (by norm_num)) hxf hxb (by rw [Fintype.card_fin]; exact hd)
    refine ⟨h1, ?_⟩
    by_cases h0 : u c = 0
    · have h3 : |(fnorm c).val * ((x p c).val / ρ)| ≤ σ * (κ * |(fnorm c).val|) := by
        rw [abs_mul, abs_div, abs_of_pos hρ0]
        have e : σ * (κ * |(fnorm c).val|) = |(fnorm c).val| * (Y / ρ) := by rw [hσ, hκ]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hH.off c h0) hρ0.le) (abs_nonneg _)
      have h4 := abs_le_of_close h2
      rw [h0]; simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero, zero_div, zero_add]
      linarith
    · have e : (fnorm c).val * ((x p c).val / ρ) = σ * ((fnorm c).val * u c) := by rw [hH.on c h0, hσ]; ring
      rw [e, abs_mul σ, abs_of_pos hσ0] at h2
      have : 0 ≤ σ * (κ * |(fnorm c).val|) * (126 / 125) := by positivity
      linarith
  -- each logit against its exact value
  have key : ∀ t : Fin V, (K.lin head (K.norm fnorm x) p t).fin ∧ |(K.lin head (K.norm fnorm x) p t).val - σ * ∑ c, (head t c).val * (fnorm c).val * u c| ≤
      σ * ((∑ c, |(head t c).val * (fnorm c).val * u c|) / 80 + 1 / 7) + 1 / 2 ^ 60 := by
    intro t
    set L := ∑ c, (head t c).val * (fnorm c).val * u c with hL
    set D := ∑ c, |(head t c).val * (fnorm c).val * u c| with hD
    set Ww := ∑ c, |(head t c).val * (fnorm c).val| with hWw
    set W1 := ∑ c, |(head t c).val| with hW1
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hWw0 : 0 ≤ Ww := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hW10 : 0 ≤ W1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hLD : |L| ≤ D := Finset.abs_sum_le_sum_abs _ _
    have hqs : W1 * (2:ℝ) ^ (-110:ℤ) ≤ 1 / 2 ^ 70 := by
      have : (2:ℝ) ^ (-110:ℤ) ≤ 1 / 2 ^ 90 := by
        calc (2:ℝ) ^ (-110:ℤ) ≤ (2:ℝ) ^ (-90:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1 / 2 ^ 90 := by norm_num [zpow_neg]
      calc W1 * (2:ℝ) ^ (-110:ℤ) ≤ 2 ^ 20 * (1 / 2 ^ 90) := mul_le_mul (hA.hsz t) this hq0.le (by positivity)
        _ = 1 / 2 ^ 70 := by norm_num
    have hoff := hA.off t
    rw [← hWw] at hoff
    have h3 : ∀ c, |(head t c).val * (K.norm fnorm x p c).val - σ * ((head t c).val * (fnorm c).val * u c)| ≤
        σ * |(head t c).val * (fnorm c).val * u c| / 125 + σ * (κ * |(head t c).val * (fnorm c).val|) * (126 / 125) + |(head t c).val| * (2:ℝ) ^ (-110:ℤ) := by
      intro c
      have e : (head t c).val * (K.norm fnorm x p c).val - σ * ((head t c).val * (fnorm c).val * u c) =
          (head t c).val * ((K.norm fnorm x p c).val - σ * ((fnorm c).val * u c)) := by ring
      rw [e, abs_mul]
      refine (mul_le_mul_of_nonneg_left (hn c).2 (abs_nonneg _)).trans (le_of_eq ?_)
      rw [mul_assoc (head t c).val, abs_mul (head t c).val ((fnorm c).val * u c), abs_mul (head t c).val (fnorm c).val]; ring
    set S := ∑ c, (head t c).val * (K.norm fnorm x p c).val with hS
    have h4 : |S - σ * L| ≤ σ * D / 125 + σ * (κ * Ww) * (126 / 125) + 1 / 2 ^ 70 := by
      rw [hS, hL, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => h3 c).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      exact add_le_add le_rfl hqs
    have h5 : ∑ c, |(head t c).val * (K.norm fnorm x p c).val| ≤ σ * D * (126 / 125) + σ * (κ * Ww) * (126 / 125) + 1 / 2 ^ 70 := by
      have h6 : ∀ c, |(head t c).val * (K.norm fnorm x p c).val| ≤ σ * |(head t c).val * (fnorm c).val * u c| * (126 / 125) +
          σ * (κ * |(head t c).val * (fnorm c).val|) * (126 / 125) + |(head t c).val| * (2:ℝ) ^ (-110:ℤ) := by
        intro c
        have := abs_le_of_close (h3 c)
        rw [abs_mul σ, abs_of_pos hσ0] at this
        linarith
      refine (Finset.sum_le_sum fun c _ => h6 c).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      exact add_le_add le_rfl hqs
    -- crude size, needed only for the range of the contract
    have hnb : ∀ c, |(K.norm fnorm x p c).val| ≤ 2 ^ 21 := by
      intro c
      have := (norm_bd hK heps fnorm x p c (W := 2 ^ 10) (by norm_num) (by norm_num) (hA.nf c).1 (hA.nf c).2 hxf hxb (by rw [Fintype.card_fin]; exact hd)).2
      rw [Fintype.card_fin] at this
      exact this.trans (by norm_num; linarith)
    have hsz : ∑ c, |(head t c).val * (K.norm fnorm x p c).val| ≤ 2 ^ 20 * 2 ^ 21 :=
      (sum_abs_mul_le (fun c => (head t c).val) (fun c => (K.norm fnorm x p c).val) hnb).trans (mul_le_mul_of_nonneg_right (hA.hsz t) (by positivity))
    set Q := ∑ c, |(head t c).val * (K.norm fnorm x p c).val| with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcl' := lin_close hK head (K.norm fnorm x) p t (hA.hf t) (fun c => (hn c).1) (S := S) (A := Q / 8192) rfl
      (by rw [Fintype.card_fin]
          have : (d:ℝ) / 8388608 ≤ 1 / 8192 := by linarith
          have := mul_le_mul_of_nonneg_right this hQ0
          linarith) (hsz.trans (by norm_num)) hhd (by norm_num at hsz ⊢; linarith) (s := 34) (by norm_num) (by norm_num)
      (size_le (head t) (K.norm fnorm x p) (by rw [Fintype.card_fin]; exact hd.1) (hA.hsz t) hnb (by norm_num) (by norm_num))
    refine ⟨hcl'.1, ?_⟩
    have hcl := hcl'.2
    have hSb := abs_le_of_close h4
    rw [abs_mul σ, abs_of_pos hσ0] at hSb
    have h7 := abs_sub_le (K.lin head (K.norm fnorm x) p t).val S (σ * L)
    have b1 : σ * |L| ≤ σ * D := mul_le_mul_of_nonneg_left hLD hσ0.le
    have b2 : σ * (κ * Ww) ≤ σ * (1 / 8) := mul_le_mul_of_nonneg_left hoff hσ0.le
    have b3 : 0 ≤ σ * D := by positivity
    have b4 : (2:ℝ) ^ (34 - 124 : ℤ) ≤ 1 / 2 ^ 70 := by
      calc (2:ℝ) ^ (34 - 124 : ℤ) ≤ (2:ℝ) ^ (-70:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 ^ 70 := by norm_num [zpow_neg]
    have b5 : (1:ℝ) / 2 ^ 60 = 1024 * (1 / 2 ^ 70) := by norm_num
    have b6 : (0:ℝ) < 1 / 2 ^ 70 := by positivity
    have e : σ * (D / 80 + 1 / 7) = σ * D / 80 + σ / 7 := by ring
    rw [e, b5]
    generalize (1:ℝ) / 2 ^ 70 = q at *
    generalize (2:ℝ) ^ (34 - 124 : ℤ) = q' at *
    generalize σ * D = sD at *
    generalize σ * (κ * Ww) = sk at *
    generalize σ * |L| = sL at *
    linarith
  -- compare the two logits
  have hr := abs_le.mp (key r).2
  have ht' := abs_le.mp (key t).2
  have hw := hA.win t ht
  set Lr := ∑ c, (head r c).val * (fnorm c).val * u c with hLr
  set Lt := ∑ c, (head t c).val * (fnorm c).val * u c with hLt
  set Dr := ∑ c, |(head r c).val * (fnorm c).val * u c| with hDr
  set Dt := ∑ c, |(head t c).val * (fnorm c).val * u c| with hDt
  have hDr0 : 0 ≤ Dr := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDt0 : 0 ≤ Dt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : σ * (5 / 7) ≤ σ * (Lr - Lt - (Dr / 80 + 1 / 7) - (Dt / 80 + 1 / 7)) := by
    apply mul_le_mul_of_nonneg_left _ hσ0.le; linarith
  have e1 : σ * (Lr - Lt - (Dr / 80 + 1 / 7) - (Dt / 80 + 1 / 7)) = σ * Lr - σ * Lt - σ * (Dr / 80 + 1 / 7) - σ * (Dt / 80 + 1 / 7) := by ring
  rw [e1] at h1
  have e2 : (1:ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
  exact ⟨(key t).1, (key r).1, by linarith [hr.1, ht'.2]⟩

/-- **Guarantee (a).**   Take any network `N0` of this type whose layers never return more than `Bd` in an entry, add the layer `A` in front
and give the marker its row.  Then on every token sequence that is ordinary before the marker and ends in `N` table tokens and the marker,
the right token `ans s` has the strictly largest logit at the marker, and all logits there are finite numbers, on every machine that
meets the contract. -/
theorem answer_right (hK : K.Ok eps base m Pmax Ws Ns) (heps : 0 < eps) (heps2 : eps ≤ 1 / 10 ^ 5) (N0 : Net V d H G m F) {A : Layer d H G m F}
    {M : Fin V} {blank : Fin d → B16} {β : ℝ} (hQ : Quiet Ws Ns N0.grp A N0.emb M eps β) (hhd : Sh Ws (Fin V) (Fin d)) {c0 c1 : Fin d} {gn μ : ℝ} {nf Tmax : ℕ} {w : Fin d → ℝ}
    (hS : KeySpec A N0.emb M c0 eps gn μ nf w) {k eτ eR eU eZ : ℤ} {rd : Fin N → Fin H} {sl : Fin N → HD m} {act : Fin F → Prop}
    [DecidablePred act] {θ : Fin F → ℤ} {dz : Fin d → Fin F → ℤ} {U : ℤ → Fin d → ℤ} {lo hi : ℤ}
    (hC : CalcSpec A c0 c1 k eτ eR eU eZ rd sl act θ dz U lo hi)
    (hR : ∀ j : Fin N, ∃ slo shi, ReadSpec A c0 ((2:ℝ) ^ k) base gn μ nf Tmax (rd j) (j.val + 1) slo shi)
    {dom : Fin V → Prop} {fv : Fin N → Fin V → ℤ} {bh : Fin V → Fin d → B16} {sup : Fin d → Prop}
    (hV : ValSpec N0.grp A N0.emb eps eτ rd sl dom fv bh sup)
    (hbf : ∀ c, (blank c).fin) (hb0 : (blank c0).val = 8 * (2:ℝ) ^ k) (hbz : ∀ c, c ≠ c0 → (blank c).val = 0)
    {Bd : ℝ} (hB0 : 0 ≤ Bd) (hab : Bd ≤ (2:ℝ) ^ eZ / 1024) (hLs : ∀ L ∈ N0.layers, LayerBd K N0.grp L Bd)
    (hX : grow Bd N0.layers.length (256 * (2:ℝ) ^ eZ + 2 ^ 20) ≤ (2:ℝ) ^ (56:ℤ)) (ans : ℤ → Fin V)
    (hY : grow Bd N0.layers.length (2 ^ 14) ≤ 256 * (2:ℝ) ^ eZ)
    (hA : ∀ s, lo ≤ s → s ≤ hi → AnsSpec N0.head N0.fnorm (U s) (ans s) (grow Bd N0.layers.length (2 ^ 14) / (2:ℝ) ^ eZ))
    (ts : Fin T → Fin V) (p : Fin T) (hlast : ∀ j : Fin T, j ≤ p) (hT : p.val < Tmax) (hTm : Tmax ≤ Pmax) (hTm2 : Tmax ≤ 262144) (hM : ts p = M) (hord : ∀ j < p, ts j ≠ M)
    (js : Fin N → Fin T) (hjs : ∀ j, (js j).val + (j.val + 1) = p.val) (hdom : ∀ j, dom (ts (js j)))
    (hs1 : lo ≤ ∑ j, fv j (ts (js j))) (hs2 : ∑ j, fv j (ts (js j)) ≤ hi) (t : Fin V) (ht : t ≠ ans (∑ j, fv j (ts (js j)))) :
    (K.logits (N0.edit A M blank) ts p t).fin ∧ (K.logits (N0.edit A M blank) ts p (ans (∑ j, fv j (ts (js j))))).fin ∧
    (K.logits (N0.edit A M blank) ts p t).val < (K.logits (N0.edit A M blank) ts p (ans (∑ j, fv j (ts (js j))))).val := by
  set s := ∑ j, fv j (ts (js j)) with hs
  set x0 : Fin T → Fin d → B16 := fun q => (N0.edit A M blank).emb (ts q) with hx0
  have hxord : ∀ j < p, x0 j = N0.emb (ts j) := fun j hj => by rw [hx0]; simp [Net.edit, hord j hj]
  have hxp : x0 p = blank := by rw [hx0]; simp [Net.edit, hM]
  have dR : (d:ℝ) ≤ 1024 := by exact_mod_cast hQ.dsz.1
  have hk1 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_zpow₀ (by norm_num) hC.k0
  have hkd : (2:ℝ) ^ k ≤ 1024 := by have := hC.dk; nlinarith
  have hZ1 : (1:ℝ) ≤ (2:ℝ) ^ eZ := one_le_zpow₀ (by norm_num) hC.eZ1
  have hZ0 : (0:ℝ) < (2:ℝ) ^ eZ := by positivity
  -- the added layer
  have hw := fun c => marker_write hK heps heps2 hQ hS hC hR hV x0 ts p hlast hT hTm hTm2 (fun j hj => ⟨hxord j hj, hord j hj⟩)
    (fun c => by rw [hxp]; exact hbf c) (by rw [hxp]; exact hb0) (fun c hc => by rw [hxp]; exact hbz c hc) js hjs hdom hs1 hs2 c
  have hsb : |(s:ℝ)| ≤ 256 := by
    have h1 := hC.lo0; have h2 := hC.hi0
    exact_mod_cast (abs_le.mpr ⟨by omega, by omega⟩ : |s| ≤ 256)
  have hτ : (2:ℝ) ^ eτ ≤ 1 := by
    calc (2:ℝ) ^ eτ ≤ (2:ℝ) ^ (0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by have := hC.eτ2; omega)
      _ = 1 := by norm_num
  have hsτ : |(s:ℝ) * (2:ℝ) ^ eτ| ≤ 256 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < (2:ℝ) ^ eτ by positivity)]
    calc |(s:ℝ)| * (2:ℝ) ^ eτ ≤ 256 * 1 := mul_le_mul hsb hτ (by positivity) (by norm_num)
      _ = 256 := by norm_num
  have hTT : T ≤ 262144 := (last_card hlast).trans (by omega)
  have hall : ∀ j c, (x0 j c).fin ∧ |(x0 j c).val| ≤ 2 ^ 20 := by
    intro j c
    rcases lt_or_eq_of_le (hlast j) with h1 | h1
    · rw [hxord j h1]; have h3 := hQ.emb _ (hord j h1) c; exact ⟨h3.1, h3.2.2⟩
    · rw [h1, hxp]
      refine ⟨hbf c, ?_⟩
      by_cases hc : c = c0
      · rw [hc, hb0, abs_of_pos (by positivity)]; norm_num; linarith
      · rw [hbz c hc, abs_zero]; positivity
  have hheld : Held (K.layer N0.grp A x0) p (U s) eZ (256 * (2:ℝ) ^ eZ + 2 ^ 20) (2 ^ 14) := by
    constructor
    · intro j c
      rcases lt_or_eq_of_le (hlast j) with h1 | h1
      · have h2 := layer_quiet hK heps hQ x0 ts j hTT hall (fun i hi => ⟨hxord i (lt_of_le_of_lt hi h1), hord i (lt_of_le_of_lt hi h1)⟩)
        rw [h2, hxord j h1]
        have h3 := hQ.emb _ (hord j h1) c
        exact ⟨h3.1, h3.2.2.trans (by linarith)⟩
      · rw [h1]
        refine ⟨(hw c).1, ?_⟩
        rw [(hw c).2]
        split_ifs
        · rw [abs_of_pos (by positivity)]; norm_num; linarith
        · exact hsτ.trans (by norm_num; linarith)
        · rw [abs_mul, abs_of_pos hZ0]
          have : |(U s c : ℝ)| ≤ 256 := by exact_mod_cast hC.U_bd s hs1 hs2 c
          have := mul_le_mul_of_nonneg_right this hZ0.le
          linarith [show (0:ℝ) ≤ 2 ^ 20 by norm_num]
    · intro c hu
      have h0 : c ≠ c0 := fun h => hu (by rw [h]; exact hC.U0 s hs1 hs2)
      have h1 : c ≠ c1 := fun h => hu (by rw [h]; exact hC.U1 s hs1 hs2)
      rw [(hw c).2, if_neg h0, if_neg h1]
    · intro c hu
      rw [(hw c).2]
      split_ifs
      · rw [abs_of_pos (by positivity)]; norm_num; linarith
      · exact hsτ.trans (by norm_num)
      · rw [hu]; norm_num
  -- the original layers
  have hBd90 : Bd ≤ 2 ^ 90 := by
    refine hab.trans ?_
    have : (2:ℝ) ^ eZ ≤ (2:ℝ) ^ (80:ℤ) := zpow_le_zpow_right₀ (by norm_num) hC.eZ2
    norm_num at this ⊢; linarith
  have hfin := held_layers hK hB0 hBd90 p hTT (U s) eZ hab N0.layers (K.layer N0.grp A x0) hLs (by positivity) hheld hX
  -- the last norm and the head
  have hY0 : (0:ℝ) ≤ grow Bd N0.layers.length (2 ^ 14) := le_trans (by norm_num) (le_grow hB0 _ (by norm_num))
  exact final_logits hK heps (heps2.trans (by norm_num)) hQ.dsz hhd hC.eZ1 hY0 (hC.U_bd s hs1 hs2) hY (hA s hs1 hs2) _ p hfin hX t ht

end NetSem
