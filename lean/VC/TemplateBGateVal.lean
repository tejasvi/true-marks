/-
VC.TemplateBGateVal: from the gate check (VC.TemplateBGate.gate_ok) to the stored value of a class gate at a mark (the gate part of
lemma R1 for the 4B reading).
* `norm_ones_err`: a norm with weight one returns every entry within 2^-7 of the exact quotient E[c] / ρ (plus 2^-134), from rms_ok
  (2^-10) and the rounding (2^-8).
* `gate_neg`, `gate_neg_round`: a gate row whose products at the mark are the anchor part A0 (size A1) plus Σ Lam_x hb_x, with every
  hb_x within 2^-7 of q_x, Σ Lam q + κ Σ |Lam q| <= Bs / 2^40 (the gate check) and A0 + A1 / 256 + Bs / 2^40 <= -128 - 2^-40 (the
  class data), has its exact sum below -128 by LinVal8, so the stored gate is at most -128.
-/
import VC.TemplateBGate
import Cert.BlockChk

open scoped BigOperators
open B16 NetSem NetSem2

namespace VC.TB

/-! ## The normalised entries of an ordinary row -/

theorem q_le (eps : ℝ) (he : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) (c : κ) :
    |(x c).val / rho eps x| ≤ (Fintype.card κ : ℝ) + 1 := by
  have hpos : 0 < (∑ c', (x c').val ^ 2) / (Fintype.card κ : ℝ) + eps :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun c' _ => sq_nonneg _) (Nat.cast_nonneg _)) he
  have hρ : 0 < rho eps x := by unfold rho; exact Real.sqrt_pos.mpr hpos
  have hcard : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c⟩
  have h1 : (x c).val ^ 2 ≤ ∑ c', (x c').val ^ 2 := Finset.single_le_sum (fun c' _ => sq_nonneg ((x c').val)) (Finset.mem_univ c)
  have h2 : rho eps x ^ 2 = (∑ c', (x c').val ^ 2) / Fintype.card κ + eps := by unfold rho; rw [Real.sq_sqrt hpos.le]
  have h3 : ((x c).val / rho eps x) ^ 2 ≤ Fintype.card κ := by
    rw [div_pow, div_le_iff₀ (by positivity), h2, mul_add, mul_div_cancel₀ _ hcard.ne']
    nlinarith
  have h4 : |(x c).val / rho eps x| ≤ ((x c).val / rho eps x) ^ 2 + 1 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|(x c).val / rho eps x| - 1)]
  linarith

/-- **a norm with weight one** returns every entry within 2^-7 of the exact quotient (relative), plus 2^-134 -/
theorem norm_ones_err {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}
    (hK : K.Ok2 eps m0 Tmax Ws Ns) (he : 0 < eps) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I)
    (hsz : Sz2 Ns (Fintype.card κ)) (hfin : ∀ c, (x i c).fin) (hbig : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (c : κ) :
    (K.norm (fun _ => Cert.bv 16256) x i c).fin ∧
    |(K.norm (fun _ => Cert.bv 16256) x i c).val - (x i c).val / rho eps (x i)| ≤
      (2:ℝ) ^ (-7:ℤ) * |(x i c).val / rho eps (x i)| + (2:ℝ) ^ (-134:ℤ) := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hsz hfin hbig c
  set q := (x i c).val / rho eps (x i) with hq
  have hqb := q_le eps he (x i) c
  have hcard : (Fintype.card κ : ℝ) ≤ 65536 := by exact_mod_cast hsz.1
  have e10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
  have e7 : (2:ℝ) ^ (-7:ℤ) = 1 / 128 := by norm_num [zpow_neg]
  rw [e10] at ht
  have hta : |t| ≤ 2 * |q| := by
    have := abs_sub_abs_le_abs_sub t q
    have := abs_nonneg q
    linarith
  have ht120 : |t| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : (2:ℝ) * (65536 + 1) ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    linarith
  have herr := hr.err ht120
  have hrf : (K.rms x i c).fin := hr.fin
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by
    rw [show (-134:ℤ) = -((134:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrv : |(K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have h1 : |(K.rms x i c).val| ≤ |t| + |t| / 256 + (2:ℝ) ^ (-134:ℤ) := by
      have := abs_sub_abs_le_abs_sub (K.rms x i c).val t
      linarith
    have h2 : (2:ℝ) * (65536 + 1) * (1 + 1 / 256) + 1 ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
    nlinarith [abs_nonneg t]
  obtain ⟨h1f, h1v⟩ := Cert.bv_one
  have hm := hK.mul_ok (fun _ : I × κ => Cert.bv 16256) (fun ic => K.rms x ic.1 ic.2) (i, c) h1f hrf
    (by simp only [h1v, one_mul]; exact hrv)
  have hmv : (K.norm (fun _ => Cert.bv 16256) x i c).val = (K.rms x i c).val :=
    hm.exact hrf (by simp only [h1v, one_mul])
  refine ⟨hm.fin, ?_⟩
  rw [hmv, e7]
  have h3 : |(K.rms x i c).val - q| ≤ |(K.rms x i c).val - t| + |t - q| := abs_sub_le _ _ _
  have h4 : |t| ≤ |q| + |q| / 1024 := by
    have := abs_sub_abs_le_abs_sub t q
    linarith
  nlinarith [abs_nonneg q]

/-! ## The gate below -128 -/

theorem term_err (tw0 hb q : ℝ) (h : |hb - q| ≤ (2:ℝ) ^ (-7:ℤ) * |q| + (2:ℝ) ^ (-134:ℤ)) :
    tw0 * hb + |tw0 * hb| / 256 ≤ tw0 * q + 385 / 32768 * |tw0 * q| + 257 / 256 * (2:ℝ) ^ (-134:ℤ) * |tw0| := by
  have e7 : (2:ℝ) ^ (-7:ℤ) = 1 / 128 := by norm_num [zpow_neg]
  rw [e7] at h
  set η := (2:ℝ) ^ (-134:ℤ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hsplit : tw0 * hb = tw0 * q + tw0 * (hb - q) := by ring
  have h1 : tw0 * (hb - q) ≤ |tw0| * |hb - q| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |tw0 * hb| ≤ |tw0 * q| + |tw0| * |hb - q| := by
    rw [hsplit]
    calc |tw0 * q + tw0 * (hb - q)| ≤ |tw0 * q| + |tw0 * (hb - q)| := abs_add_le _ _
      _ = |tw0 * q| + |tw0| * |hb - q| := by rw [abs_mul tw0 (hb - q)]
  have h3 : |tw0| * |hb - q| ≤ 1 / 128 * (|tw0| * |q|) + |tw0| * η := by
    calc |tw0| * |hb - q| ≤ |tw0| * (1 / 128 * |q| + η) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = 1 / 128 * (|tw0| * |q|) + |tw0| * η := by ring
  have h4 : |tw0 * q| = |tw0| * |q| := abs_mul _ _
  have h5 : tw0 * hb ≤ tw0 * q + |tw0| * |hb - q| := by rw [hsplit]; linarith
  nlinarith [abs_nonneg tw0, abs_nonneg q, abs_nonneg (hb - q)]

theorem list_err (terms : List GTerm) (hb q : GTerm → ℝ)
    (h : ∀ x ∈ terms, |hb x - q x| ≤ (2:ℝ) ^ (-7:ℤ) * |q x| + (2:ℝ) ^ (-134:ℤ)) :
    (terms.map fun x => (tw x : ℝ) * hb x).sum + (terms.map fun x => |(tw x : ℝ) * hb x|).sum / 256 ≤
      (terms.map fun x => (tw x : ℝ) * q x).sum + 385 / 32768 * (terms.map fun x => |(tw x : ℝ) * q x|).sum +
        257 / 256 * (2:ℝ) ^ (-134:ℤ) * (terms.map fun x => |(tw x : ℝ)|).sum := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := term_err (tw x) (hb x) (q x) (h x (by simp))
    have h2 := ih (fun y hy => h y (by simp [hy]))
    linarith

/-- **the exact gate sum at a mark is below -128** -/
theorem gate_neg {d : ℕ} (w z : Fin d → B16) (t : ℝ) (hL : LinVal8 w z t)
    (terms : List GTerm) (hb q : GTerm → ℝ) (A0 A1 : ℝ) (Bs : ℕ)
    (hsum : ∑ c, (w c).val * (z c).val = A0 + (terms.map fun x => (tw x : ℝ) * hb x).sum)
    (habs : ∑ c, |(w c).val * (z c).val| = A1 + (terms.map fun x => |(tw x : ℝ) * hb x|).sum)
    (hwz : ∑ c, (|(w c).val| + |(z c).val|) ≤ (2:ℝ) ^ (84:ℤ))
    (hq : ∀ x ∈ terms, |hb x - q x| ≤ (2:ℝ) ^ (-7:ℤ) * |q x| + (2:ℝ) ^ (-134:ℤ))
    (hrow : (terms.map fun x => (tw x : ℝ) * q x).sum + 385 / 32768 * (terms.map fun x => |(tw x : ℝ) * q x|).sum ≤
      (Bs : ℝ) / 2 ^ 40)
    (htw : (terms.map fun x => |(tw x : ℝ)|).sum ≤ 2 ^ 30)
    (hdata : A0 + A1 / 256 + (Bs : ℝ) / 2 ^ 40 ≤ -128 - 1 / 2 ^ 40) :
    t ≤ -128 := by
  have herr := hL.err
  have hle := (abs_le.mp herr).2
  rw [hsum, habs] at hle
  have hl := list_err terms hb q hq
  have e8 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  rw [e8] at hle
  have a1 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(w c).val| + |(z c).val|) ≤ 1 / 2 ^ 42 := by
    calc (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(w c).val| + |(z c).val|) ≤ (2:ℝ) ^ (-126:ℤ) * (2:ℝ) ^ (84:ℤ) :=
          mul_le_mul_of_nonneg_left hwz (by positivity)
      _ = 1 / 2 ^ 42 := by rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num [zpow_neg]
  have a2 : (2:ℝ) ^ (-126:ℤ) ≤ 1 / 2 ^ 46 := by
    rw [show (-126:ℤ) = -((126:ℕ):ℤ) by norm_num, zpow_neg, zpow_natCast]
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have a3 : 257 / 256 * (2:ℝ) ^ (-134:ℤ) * (terms.map fun x => |(tw x : ℝ)|).sum ≤ 1 / 2 ^ 46 := by
    have h0 : (0:ℝ) ≤ 257 / 256 * (2:ℝ) ^ (-134:ℤ) := by positivity
    calc 257 / 256 * (2:ℝ) ^ (-134:ℤ) * (terms.map fun x => |(tw x : ℝ)|).sum ≤ 257 / 256 * (2:ℝ) ^ (-134:ℤ) * 2 ^ 30 :=
          mul_le_mul_of_nonneg_left htw h0
      _ ≤ 1 / 2 ^ 46 := by norm_num [zpow_neg]
  have a4 : (1:ℝ) / 2 ^ 42 + 2 / 2 ^ 46 < 1 / 2 ^ 40 := by norm_num
  nlinarith

theorem bv_m128 : (Cert.bv 49920).fin ∧ (Cert.bv 49920).val = -128 := by
  refine ⟨by decide, ?_⟩
  unfold Cert.bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat, zpow_neg]

/-- **the stored gate is at most -128** -/
theorem gate_neg_round {t : ℝ} {r : B16} (h : IsRound t r) (ht : t ≤ -128) : r.val ≤ -128 := by
  obtain ⟨hf, hv⟩ := bv_m128
  have := h.le hf (by rw [hv]; exact ht)
  rwa [hv] at this

end VC.TB
