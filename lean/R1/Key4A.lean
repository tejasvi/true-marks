/-
R1.Key4A: the keys of a design-(A) reading head of the public Qwen3-4B (d 2560, 32 query heads in 8 groups,
head size 128), on paper 1's M6att.Gen (raw_key_ord, rms_const, norm_one_exact, key_ord).
Design (A): every key row of the reading layer is one vector kr with kr_c = s v_c + w [c = ca] (the table certificate's veto v times
s = 2^kexp, plus one weight w at one anchor column ca); the marker row holds 1 at its anchors and +0 elsewhere.
* `raw_key_ord4`: at an ordinary row (the veto condition of the table certificate, margin Kv with s Kv >= 2 + 53 |w|) the raw key is
  at most -1;
* `raw_key_mark4`: at a row whose normalised entries vanish off the anchors and whose key products vanish at every anchor but ca
  (v = 0 on the anchors), the raw key is the one product kr_ca a_ca, exactly (lin_single);
* `key_eq4`: with every key row equal (EqRowsW), the 128 raw key entries of a position are equal, and if that common value is finite,
  at most -1 and at most 2^56 in size, every key entry after QK-norm with weights 1 is exactly -1 (rms_const, norm_one_exact).
-/
import M6att.Gen
import M3.MlpCore

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace R1

open NetSem NetSem2 NetSem2.M3 Cert M6att

variable {K : Kernel} {eps base : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem abs_div_rho_le51 (heps : 0 < eps) (x : Fin 2560 → B16) (c : Fin 2560) : |(x c).val / rho eps x| ≤ 51 := by
  have hr := rho_pos heps x
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 := Finset.single_le_sum (fun c' _ => sq_nonneg ((x c').val)) (Finset.mem_univ c)
  have h2 := rho_sq heps x
  rw [Fintype.card_fin] at h2
  have h3 : (x c).val ^ 2 ≤ (51 * rho eps x) ^ 2 := by
    have : (∑ c', (x c').val ^ 2) ≤ 2560 * rho eps x ^ 2 := by
      rw [h2]; have : (2560:ℝ) * eps ≥ 0 := by positivity
      push_cast; linarith
    nlinarith
  exact (abs_le_of_sq_le_sq' h3 (by positivity)).2 |> fun h => abs_le.mpr ⟨(abs_le_of_sq_le_sq' h3 (by positivity)).1, h⟩

set_option maxHeartbeats 4000000 in
/-- **the raw key of an ordinary row is at most -1** (paper 1's raw_key_ord for 2560 columns and the design-(A) key row
s v + w [c = ca]) -/
theorem raw_key_ord4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (hd : Sz2 Ns 2560)
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (A : Layer 2560 32 8 64 9728) (hn1 : ∀ c, A.n1 c = bv 16256) {vq : Nat}
    (i : Fin 8 × HD 64) {s w : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hw1 : |w| ≤ 1) (ca : Fin 2560)
    (hkv : ∀ c, (A.k i c).fin ∧ (A.k i c).val = s * vecV vq 2560 c + (if c = ca then w else 0))
    (hV0 : ∑ c : Fin 2560, |vecV vq 2560 c| ≤ 2 ^ 24) (x : Fin T → Fin 2560 → B16) (j : Fin T)
    (hxf : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20) {Kv : ℝ} (hKv : 2 + 53 * |w| ≤ s * Kv)
    (hveto : ∑ c, vecV vq 2560 c * (x j c).val + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100 ≤ -Kv * rho eps (x j)) :
    (K.lin A.k (K.norm A.n1 x) j i).fin ∧ (K.lin A.k (K.norm A.n1 x) j i).val ≤ -1 ∧
      |(K.lin A.k (K.norm A.n1 x) j i).val| ≤ 2 ^ 31 := by
  set a := K.norm A.n1 x with ha_def
  have hw : ∀ c, (A.n1 c).fin ∧ (A.n1 c).val = 1 := fun c => by rw [hn1]; exact bv_one
  have hx56 : ∀ c, |(x j c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxf c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  have hone := fun c => norm_one2 hK.toOk2 heps0 A.n1 x j c (hw c) (fun c => (hxf c).1) hx56 hcard
  set ρ := rho eps (x j) with hρ_def
  have hρ : 0 < ρ := rho_pos heps0 (x j)
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 100 := by norm_num [zpow_neg]
  have h134p : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
  have haerr : ∀ c, |(a j c).val - (x j c).val / ρ| ≤ |(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ) := fun c => (hone c).2.2
  have h51 : ∀ c, |(x j c).val / ρ| ≤ 51 := fun c => abs_div_rho_le51 heps0 (x j) c
  have haf : ∀ c, (a j c).fin := fun c => (hone c).1
  have hab : ∀ c, |(a j c).val| ≤ 52 := by
    intro c
    have := abs_le_of_close (haerr c)
    have := h51 c
    have := abs_nonneg ((x j c).val / ρ)
    linarith
  have hkabs : ∀ c, |(A.k i c).val| ≤ s * |vecV vq 2560 c| + (if c = ca then |w| else 0) := by
    intro c
    rw [(hkv c).2]
    split_ifs with hc
    · calc |s * vecV vq 2560 c + w| ≤ |s * vecV vq 2560 c| + |w| := abs_add_le _ _
        _ = s * |vecV vq 2560 c| + |w| := by rw [abs_mul, abs_of_pos hs0]
    · rw [add_zero, add_zero, abs_mul, abs_of_pos hs0]
  have hsVa : ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ 2 ^ 24 * 52 := by
    calc ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ ∑ c, |vecV vq 2560 c| * 52 :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hab c) (abs_nonneg _)
      _ = (∑ c, |vecV vq 2560 c|) * 52 := by rw [Finset.sum_mul]
      _ ≤ 2 ^ 24 * 52 := mul_le_mul_of_nonneg_right hV0 (by norm_num)
  have habs_le : ∑ c, |(A.k i c).val * (a j c).val| ≤ s * ∑ c, |vecV vq 2560 c| * |(a j c).val| + |w| * |(a j ca).val| := by
    have : ∀ c, |(A.k i c).val * (a j c).val| ≤
        s * (|vecV vq 2560 c| * |(a j c).val|) + (if c = ca then |w| * |(a j c).val| else 0) := by
      intro c
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (hkabs c) (abs_nonneg ((a j c).val))
      split_ifs at h ⊢ with hc
      · calc |(A.k i c).val| * |(a j c).val| ≤ (s * |vecV vq 2560 c| + |w|) * |(a j c).val| := h
          _ = s * (|vecV vq 2560 c| * |(a j c).val|) + |w| * |(a j c).val| := by ring
      · calc |(A.k i c).val| * |(a j c).val| ≤ (s * |vecV vq 2560 c| + 0) * |(a j c).val| := h
          _ = s * (|vecV vq 2560 c| * |(a j c).val|) + 0 := by ring
    calc ∑ c, |(A.k i c).val * (a j c).val| ≤
        ∑ c, (s * (|vecV vq 2560 c| * |(a j c).val|) + (if c = ca then |w| * |(a j c).val| else 0)) :=
          Finset.sum_le_sum fun c _ => this c
      _ = s * ∑ c, |vecV vq 2560 c| * |(a j c).val| + |w| * |(a j ca).val| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
          simp
  have hwa : |w| * |(a j ca).val| ≤ |w| * 52 := mul_le_mul_of_nonneg_left (hab ca) (abs_nonneg w)
  have hsum_abs : ∑ c, |(A.k i c).val * (a j c).val| ≤ 2 ^ 24 * 52 + 52 := by
    have h1 : s * ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ 2 ^ 24 * 52 := by
      have h0 : 0 ≤ ∑ c, |vecV vq 2560 c| * |(a j c).val| :=
        Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      calc s * ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ 1 * ∑ c, |vecV vq 2560 c| * |(a j c).val| :=
            mul_le_mul_of_nonneg_right hs1 h0
        _ ≤ 2 ^ 24 * 52 := by rw [one_mul]; exact hsVa
    have h2 : |w| * 52 ≤ 52 := by linarith
    linarith
  obtain ⟨t, ht, hrt⟩ := hK.lin_ok A.k a j i hsk (fun c => (hkv c).1) haf (hsum_abs.trans (by norm_num))
  have hveto' : ∑ c, vecV vq 2560 c * ((x j c).val / ρ) + (∑ c, |vecV vq 2560 c| * |(x j c).val / ρ|) / 100 ≤ -Kv := by
    have e1 : ∑ c, vecV vq 2560 c * ((x j c).val / ρ) = (∑ c, vecV vq 2560 c * (x j c).val) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, |vecV vq 2560 c| * |(x j c).val / ρ| = (∑ c, |vecV vq 2560 c * (x j c).val|) / ρ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [abs_div, abs_of_pos hρ, abs_mul]; ring
    rw [e1, e2]
    have e3 : (∑ c, vecV vq 2560 c * (x j c).val) / ρ + (∑ c, |vecV vq 2560 c * (x j c).val|) / ρ / 100 =
        ((∑ c, vecV vq 2560 c * (x j c).val) + (∑ c, |vecV vq 2560 c * (x j c).val|) / 100) / ρ := by ring
    rw [e3, div_le_iff₀ hρ]
    linarith
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = ∑ c, |vecV vq 2560 c| * |(x j c).val / ρ| := ⟨_, rfl⟩
  rw [← hV1] at hveto'
  have hV1n : 0 ≤ V1 := by rw [hV1]; exact Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS1 : ∑ c, vecV vq 2560 c * (a j c).val ≤ -Kv - V1 / 200 + (2:ℝ) ^ (-134:ℤ) * 2 ^ 24 := by
    have : ∀ c, vecV vq 2560 c * (a j c).val ≤ vecV vq 2560 c * ((x j c).val / ρ) +
        |vecV vq 2560 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
      intro c
      have e : vecV vq 2560 c * (a j c).val = vecV vq 2560 c * ((x j c).val / ρ) +
          vecV vq 2560 c * ((a j c).val - (x j c).val / ρ) := by ring
      rw [e]
      have : vecV vq 2560 c * ((a j c).val - (x j c).val / ρ) ≤
          |vecV vq 2560 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
        calc _ ≤ |vecV vq 2560 c * ((a j c).val - (x j c).val / ρ)| := le_abs_self _
          _ = |vecV vq 2560 c| * |(a j c).val - (x j c).val / ρ| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (haerr c) (abs_nonneg _)
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib] at hs
    have e3 : ∑ c, |vecV vq 2560 c| * (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ)) =
        V1 / 200 + (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 2560 c| := by
      rw [hV1, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [e3] at hs
    have : (2:ℝ) ^ (-134:ℤ) * ∑ c, |vecV vq 2560 c| ≤ (2:ℝ) ^ (-134:ℤ) * 2 ^ 24 := mul_le_mul_of_nonneg_left hV0 h134p.le
    linarith
  have hS2 : ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ V1 * (201 / 200) + (2:ℝ) ^ (-134:ℤ) * 2 ^ 24 := by
    have : ∀ c, |vecV vq 2560 c| * |(a j c).val| ≤ |vecV vq 2560 c| * |(x j c).val / ρ| * (201 / 200) +
        |vecV vq 2560 c| * (2:ℝ) ^ (-134:ℤ) := by
      intro c
      have h1 := abs_le_of_close (haerr c)
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (vecV vq 2560 c))
      have e : |vecV vq 2560 c| * (|(x j c).val / ρ| + (|(x j c).val / ρ| / 200 + (2:ℝ) ^ (-134:ℤ))) =
          |vecV vq 2560 c| * |(x j c).val / ρ| * (201 / 200) + |vecV vq 2560 c| * (2:ℝ) ^ (-134:ℤ) := by ring
      linarith
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => this c
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    have : (∑ c, |vecV vq 2560 c|) * (2:ℝ) ^ (-134:ℤ) ≤ 2 ^ 24 * (2:ℝ) ^ (-134:ℤ) :=
      mul_le_mul_of_nonneg_right hV0 h134p.le
    rw [← hV1] at hs
    linarith
  have hsumK : ∑ c, |(A.k i c).val| ≤ 2 ^ 24 + 1 := by
    have : ∀ c, |(A.k i c).val| ≤ s * |vecV vq 2560 c| + (if c = ca then |w| else 0) := hkabs
    calc ∑ c, |(A.k i c).val| ≤ ∑ c, (s * |vecV vq 2560 c| + (if c = ca then |w| else 0)) := Finset.sum_le_sum fun c _ => this c
      _ = s * ∑ c, |vecV vq 2560 c| + |w| := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp
      _ ≤ 2 ^ 24 + 1 := by
          have h0 : 0 ≤ ∑ c, |vecV vq 2560 c| := Finset.sum_nonneg fun c _ => abs_nonneg _
          have : s * ∑ c, |vecV vq 2560 c| ≤ 1 * 2 ^ 24 := mul_le_mul hs1 hV0 h0 (by norm_num)
          linarith
  have hsumW : ∑ c, (|(A.k i c).val| + |(a j c).val|) ≤ 2 ^ 24 + 1 + 2560 * 52 := by
    rw [Finset.sum_add_distrib]
    have h2 : ∑ c : Fin 2560, |(a j c).val| ≤ ∑ _c : Fin 2560, (52:ℝ) := Finset.sum_le_sum fun c _ => hab c
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hprod_eq : ∑ c, (A.k i c).val * (a j c).val = s * ∑ c, vecV vq 2560 c * (a j c).val + w * (a j ca).val := by
    have : ∀ c, (A.k i c).val * (a j c).val = s * (vecV vq 2560 c * (a j c).val) + (if c = ca then w * (a j c).val else 0) := by
      intro c; rw [(hkv c).2]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp
  -- products with s, written out
  have hS1s : s * ∑ c, vecV vq 2560 c * (a j c).val ≤ -(s * Kv) - (s * V1) / 200 + s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := by
    have h := mul_le_mul_of_nonneg_left hS1 hs0.le
    calc s * ∑ c, vecV vq 2560 c * (a j c).val ≤ s * (-Kv - V1 / 200 + (2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := h
      _ = -(s * Kv) - (s * V1) / 200 + s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := by ring
  have hS2s : s * ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ (s * V1) * (201 / 200) + s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := by
    have h := mul_le_mul_of_nonneg_left hS2 hs0.le
    calc s * ∑ c, |vecV vq 2560 c| * |(a j c).val| ≤ s * (V1 * (201 / 200) + (2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := h
      _ = (s * V1) * (201 / 200) + s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := by ring
  have hsV1 : 0 ≤ s * V1 := mul_nonneg hs0.le hV1n
  have hseps : s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) ≤ 1 / 2 ^ 70 := by
    have h0 : (0:ℝ) ≤ (2:ℝ) ^ (-134:ℤ) * 2 ^ 24 := by positivity
    have h1 : (2:ℝ) ^ (-134:ℤ) * 2 ^ 24 ≤ 1 / 2 ^ 70 := by norm_num [zpow_neg]
    calc s * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) ≤ 1 * ((2:ℝ) ^ (-134:ℤ) * 2 ^ 24) := mul_le_mul_of_nonneg_right hs1 h0
      _ ≤ 1 / 2 ^ 70 := by rw [one_mul]; exact h1
  have hwa2 : w * (a j ca).val ≤ |w| * |(a j ca).val| := by rw [← abs_mul]; exact le_abs_self _
  have hterr := ht.err
  rw [hprod_eq] at hterr
  have h126p : (0:ℝ) < (2:ℝ) ^ (-126:ℤ) := by positivity
  have hW126 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(A.k i c).val| + |(a j c).val|) ≤ 1 / 2 ^ 80 := by
    have b0 := mul_le_mul_of_nonneg_left hsumW h126p.le
    have b00 : (2:ℝ) ^ (-126:ℤ) * (2 ^ 24 + 1 + 2560 * 52) ≤ 1 / 2 ^ 80 := by norm_num [zpow_neg]
    linarith
  have h8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  have ht_le : t ≤ -(19 / 10) := by
    have a1 := (abs_le.mp hterr).2
    rw [h8] at a1
    have b1 : (1:ℝ) / 256 * ∑ c, |(A.k i c).val * (a j c).val| ≤
        1 / 256 * (s * ∑ c, |vecV vq 2560 c| * |(a j c).val| + |w| * |(a j ca).val|) :=
      mul_le_mul_of_nonneg_left habs_le (by norm_num)
    nlinarith [hS1s, hS2s, hsV1, hseps, hwa, hwa2, hKv, hW126, b1, abs_nonneg w]
  have htabs : |t| ≤ 2 ^ 30 := by
    have a1 := abs_le_of_close hterr
    rw [h8] at a1
    have e1 : |s * ∑ c, vecV vq 2560 c * (a j c).val + w * (a j ca).val| ≤ 2 ^ 24 * 52 + 52 := by
      calc |s * ∑ c, vecV vq 2560 c * (a j c).val + w * (a j ca).val| = |∑ c, (A.k i c).val * (a j c).val| := by rw [hprod_eq]
        _ ≤ ∑ c, |(A.k i c).val * (a j c).val| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ 2 ^ 24 * 52 + 52 := hsum_abs
    have b2 : (1:ℝ) / 256 * ∑ c, |(A.k i c).val * (a j c).val| ≤ 1 / 256 * (2 ^ 24 * 52 + 52) :=
      mul_le_mul_of_nonneg_left hsum_abs (by norm_num)
    linarith
  have hraw := hrt.err (htabs.trans (by norm_num))
  have ha := abs_le.mp hraw
  have htn : t < 0 := by linarith
  rw [abs_of_neg htn] at ha
  have h134' : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 100 := h134
  refine ⟨hrt.fin, ?_, ?_⟩
  · nlinarith [ha.2, ht_le, h134']
  · have := abs_le_of_close hraw
    have h31 : (2:ℝ) ^ 31 = 2147483648 := by norm_num
    rw [h31]
    have : |t| ≤ 2 ^ 30 := htabs
    have h30 : (2:ℝ) ^ 30 = 1073741824 := by norm_num
    rw [h30] at this
    linarith

/-- **the raw key at a row with one nonzero key product** is that product, exactly (lin_single) -/
theorem raw_key_one4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ}
    (A : Layer 2560 32 8 64 9728) (a : Fin T → Fin 2560 → B16) (j : Fin T) (i : Fin 8 × HD 64) (hkf : ∀ c, (A.k i c).fin)
    (haf : ∀ c, (a j c).fin) (ca : Fin 2560) (hz : ∀ c, c ≠ ca → (A.k i c).val * (a j c).val = 0) {b : B16} (hb : b.fin)
    (hb8 : 8 ≤ b.ex) (hb200 : b.ex ≤ 200) (hprod : (A.k i ca).val * (a j ca).val = b.val) (hnrm : Nrm (A.k i ca) ∧ Nrm (a j ca)) :
    (K.lin A.k a j i).fin ∧ (K.lin A.k a j i).val = b.val :=
  M3.lin_single hK A.k a j i hsk hkf haf ca hz hb hb8 hb200 hprod hnrm

/-- **every key entry is exactly -1** at a position whose raw keys (all equal, EqRowsW) are finite, at most -1 and at most 2^56 -/
theorem key_eq4 (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 10 ^ 5) (hE : K.EqRowsW Ws Tmax)
    (hm : Sz2 Ns 128) (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) {T : ℕ} (hT : T ≤ Tmax)
    (A : Layer 2560 32 8 64 9728) (hkn : ∀ f, A.kn f = bv 16256) (g : Fin 8)
    (hkeq : ∀ f c, A.k (g, f) c = A.k (0, (0, 0)) c) (a : Fin T → Fin 2560 → B16) (j : Fin T)
    (r1 : (K.lin A.k a j (0, (0, 0))).fin) (r2 : (K.lin A.k a j (0, (0, 0))).val ≤ -1)
    (r3 : |(K.lin A.k a j (0, (0, 0))).val| ≤ 2 ^ 56) (f : HD 64) :
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).fin ∧
    (K.norm A.kn (fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f)) (g, j) f).val = -1 := by
  set Y : Fin 8 × Fin T → HD 64 → B16 := fun (i : Fin 8 × Fin T) f => K.lin A.k a i.2 (i.1, f) with hY
  have heq : ∀ f', Y (g, j) f' = K.lin A.k a j (0, (0, 0)) := by
    intro f'
    exact hE A.k a j (g, f') (0, (0, 0)) hsk hT (funext fun c => hkeq f' c)
  have hcard128 : Sz2 Ns (Fintype.card (HD 64)) := by
    have : Fintype.card (HD 64) = 128 := by simp [HD]
    rw [this]; exact hm
  have hc : ∀ f', Y (g, j) f' = Y (g, j) (0, 0) := fun f' => by rw [heq f', heq (0, 0)]
  have hY0 : Y (g, j) (0, 0) = K.lin A.k a j (0, (0, 0)) := heq (0, 0)
  have hrms := rms_const hK heps0 heps1 hcard128 (by simp [HD]) Y (g, j) (0, 0) hc (by rw [hY0]; exact r1)
    (by rw [hY0]; exact r2) (by rw [hY0]; exact r3) f
  obtain ⟨hbf, hbv, -, -⟩ := bv_m1
  have hw : (A.kn f).fin ∧ (A.kn f).val = 1 := by rw [hkn]; exact bv_one
  have := norm_one_exact hK A.kn Y (g, j) f hw hbf (by rw [hbv]; exact hrms) (by rw [hbv]; norm_num)
  rw [hbv] at this
  exact this

end R1
