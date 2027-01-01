/-
NetSem2.Bounds2: consequences of contract v2 used by the proof that the block is silent.
-/
import NetSem2.Net2
import NetSem.Ident

open scoped BigOperators
open B16 NetSem

namespace NetSem2

variable {K : Kernel} {eps : ℝ} {m0 Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem Sz2.real {n : ℕ} (h : Sz2 Ns n) : (n : ℝ) ≤ 2 ^ 16 := by
  have : (n : ℝ) ≤ 65536 := by exact_mod_cast h.1
  linarith

theorem two_ne' : (2:ℝ) ≠ 0 := by norm_num

/-- the plain norm `x / rho`, rounded once: relative error 1/200 -/
theorem rms_spec2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (x : I → κ → B16) (i : I) (c : κ)
    (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.rms x i c).fin ∧ |(K.rms x i c).val - (x i c).val / rho eps (x i)| ≤ |(x i c).val / rho eps (x i)| / 200 + (2:ℝ) ^ (-134:ℤ) := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hn hx hxb c
  set X := (x i c).val / rho eps (x i) with hX
  have hXb : |X| ≤ 2 ^ 16 := (div_rho_le heps (x i) c).trans hn.real
  have h10 : (2:ℝ) ^ (-10:ℤ) = 1 / 1024 := by norm_num [zpow_neg]
  rw [h10] at ht
  have htb : |t| ≤ |X| * (1 + 1 / 1024) := by have := abs_le_of_close ht; linarith
  have hX0 := abs_nonneg X
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have e1 := hr.err (by rw [h120]; nlinarith)
  refine ⟨hr.fin, ?_⟩
  have h3 : |(K.rms x i c).val - X| ≤ |(K.rms x i c).val - t| + |t - X| := abs_sub_le _ t X
  have h4 : |t - X| ≤ 1 / 1024 * |X| := ht
  linarith

/-- the norm with a weight that is exactly 1: the product with the weight is exact, relative error 1/200 -/
theorem norm_one2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin ∧ (w c).val = 1) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ (K.norm w x i c).val = (K.rms x i c).val ∧
      |(K.norm w x i c).val - (x i c).val / rho eps (x i)| ≤ |(x i c).val / rho eps (x i)| / 200 + (2:ℝ) ^ (-134:ℤ) := by
  obtain ⟨h1, h2⟩ := rms_spec2 hK heps x i c hx hxb hn
  have hXb : |(x i c).val / rho eps (x i)| ≤ 2 ^ 16 := (div_rho_le heps (x i) c).trans hn.real
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hrb : |(K.rms x i c).val| ≤ 2 ^ 17 := by
    have := abs_le_of_close h2; have := abs_nonneg ((x i c).val / rho eps (x i)); linarith
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw.1 h1 (by
    show |(w c).val * (K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [hw.2, one_mul, h120]; linarith)
  have hm' : IsRound ((w c).val * (K.rms x i c).val) (K.norm w x i c) := hm
  have hex : (K.norm w x i c).val = (K.rms x i c).val := hm'.exact h1 (by rw [hw.2, one_mul])
  exact ⟨hm'.fin, hex, by rw [hex]; exact h2⟩

/-- the norm with any moderate weight: finite and at most 2 W n in size -/
theorem norm_bd2 (hK : K.Ok2 eps m0 Tmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    {W : ℝ} (hW1 : 1 ≤ W) (hW2 : W ≤ 2 ^ 20) (hw : (w c).fin) (hwb : |(w c).val| ≤ W) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz2 Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ |(K.norm w x i c).val| ≤ 2 * W * Fintype.card κ := by
  obtain ⟨h1, h2⟩ := rms_spec2 hK heps x i c hx hxb hn
  have hX := div_rho_le heps (x i) c
  have hXb : |(x i c).val / rho eps (x i)| ≤ 2 ^ 16 := hX.trans hn.real
  have hcard : (1:ℝ) ≤ Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast this
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 1024 := by
    calc (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-10:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 1024 := by norm_num [zpow_neg]
  have hr : |(K.rms x i c).val| ≤ Fintype.card κ * (201 / 200) + 1 / 1024 := by
    have := abs_le_of_close h2; have := abs_nonneg ((x i c).val / rho eps (x i)); nlinarith
  have hr2 : |(K.rms x i c).val| ≤ 2 ^ 18 := by
    have : (Fintype.card κ : ℝ) ≤ 2 ^ 16 := hn.real
    linarith
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have hprod : |(w c).val * (K.rms x i c).val| ≤ W * (Fintype.card κ * (201 / 200) + 1 / 1024) := by
    rw [abs_mul]; exact mul_le_mul hwb hr (abs_nonneg _) (by linarith)
  have hp2 : |(w c).val * (K.rms x i c).val| ≤ 2 ^ 40 := by
    rw [abs_mul]
    calc |(w c).val| * |(K.rms x i c).val| ≤ 2 ^ 20 * 2 ^ 18 := mul_le_mul (hwb.trans hW2) hr2 (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 40 := by norm_num
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw h1 (by
    show |(w c).val * (K.rms x i c).val| ≤ (2:ℝ) ^ (120:ℤ)
    rw [h120]; linarith)
  have hm' : IsRound ((w c).val * (K.rms x i c).val) (K.norm w x i c) := hm
  refine ⟨hm'.fin, ?_⟩
  have e := hm'.err (by rw [h120]; linarith)
  have h3 := abs_le_of_close e
  have h4 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 1024 := h134
  have hWc : W * (Fintype.card κ * (201 / 200) + 1 / 1024) * (1 + 1 / 256) + 1 / 1024 ≤ 2 * W * Fintype.card κ := by nlinarith
  nlinarith [abs_nonneg ((w c).val * (K.rms x i c).val)]

/-- error of one entry of a matrix product before its final rounding -/
theorem lin_err2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hn : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin)
    (hA2 : ∑ j, |(w i j).val * (x p j).val| ≤ 2 ^ 100) {s : ℤ} (hs : 0 ≤ s) (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    ∃ t, IsRound t (K.lin w x p i) ∧
      |t - ∑ j, (w i j).val * (x p j).val| ≤ (2:ℝ) ^ (-8:ℤ) * ∑ j, |(w i j).val * (x p j).val| + (2:ℝ) ^ (s - 125) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hn hw hx (by rw [h120]; linarith)
  refine ⟨t, hr, ht.err.trans ?_⟩
  have h1 : (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ (s - 126) := by
    calc _ ≤ (2:ℝ) ^ (-126:ℤ) * (2:ℝ) ^ s := mul_le_mul_of_nonneg_left hsz (by positivity)
      _ = _ := by rw [← zpow_add₀ two_ne']; congr 1; ring
  have h2 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ (s - 126) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e : (2:ℝ) ^ (s - 125) = (2:ℝ) ^ (s - 126) + (2:ℝ) ^ (s - 126) := by
    rw [show s - 125 = (s - 126) + 1 by ring, zpow_add₀ two_ne']; ring
  rw [e]; linarith

/-- size of one entry of a matrix product -/
theorem lin_bd2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hn : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) {A : ℝ}
    (hA : ∑ j, |(w i j).val * (x p j).val| ≤ A) (hA2 : A ≤ 2 ^ 100) {s : ℤ} (hs : 0 ≤ s) (hs2 : s ≤ 124)
    (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    (K.lin w x p i).fin ∧ |(K.lin w x p i).val| ≤ 2 * A + (2:ℝ) ^ (s - 124) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  obtain ⟨t, hr, ht⟩ := lin_err2 hK w x p i hn hw hx (hA.trans hA2) hs hsz
  refine ⟨hr.fin, ?_⟩
  have h3 : |∑ j, (w i j).val * (x p j).val| ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.abs_sum_le_sum_abs _ _
  have hS : 0 ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h64 : (2:ℝ) ^ (-8:ℤ) = 1 / 256 := by norm_num [zpow_neg]
  rw [h64] at ht
  have hq0 : (0:ℝ) < (2:ℝ) ^ (s - 125) := by positivity
  have hq1 : (2:ℝ) ^ (s - 125) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have e1 : (2:ℝ) ^ (s - 124) = 2 * (2:ℝ) ^ (s - 125) := by
    rw [show s - 124 = 1 + (s - 125) by ring, zpow_add₀ two_ne']; norm_num
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 125) / 4 := by
    have : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2:ℝ) ^ (s - 125) = 4 * (2:ℝ) ^ (s - 127) := by
      rw [show s - 125 = 2 + (s - 127) by ring, zpow_add₀ two_ne']; norm_num
    rw [e, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]; exact this
  have hA0 : 0 ≤ A := hS.trans hA
  have h4 : |t| ≤ A * (1 + 1 / 256) + (2:ℝ) ^ (s - 125) := by
    have := abs_le_of_close ht; nlinarith
  have h5 := hr.err (by rw [h120]; nlinarith)
  have h6 := abs_le_of_close h5
  rw [e1]
  clear ht h5 e1 h120 h64
  generalize (2:ℝ) ^ (s - 125) = q at *
  generalize (2:ℝ) ^ (-134:ℤ) = q' at *
  nlinarith

/-- a sum of zeros is zero -/
theorem lin_zero2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16)
    (p : Fin T) (i : ι) (hn : Sh2 Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) (h0 : ∀ j, (w i j).val * (x p j).val = 0) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = 0 := by
  have hs : ∑ j, |(w i j).val * (x p j).val| = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j, abs_zero]
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hn hw hx (by rw [hs]; positivity)
  refine ⟨hr.fin, ?_⟩
  rw [ht.zero h0] at hr
  exact hr.zero

/-- the rotation keeps moderate rows moderate -/
theorem rope_bd2 (hK : K.Ok2 eps m0 Tmax Ws Ns) {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 38) (hx : ∀ f, (x a p f).fin) (hxb : ∀ f, |(x a p f).val| ≤ B) (f : HD m) :
    (K.rope x a p f).fin ∧ |(K.rope x a p f).val| ≤ 3 * B := by
  have h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
  obtain ⟨h1, h2⟩ := hK.rope_bd x a p hx (fun f => (hxb f).trans (by rw [h40]; linarith)) f
  refine ⟨h1, ?_⟩
  have h5 := hxb (0, f.2); have h6 := hxb (1, f.2)
  have h7 : (2:ℝ) ^ (-130:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  linarith

/-- total size of the factors of one entry -/
theorem size_le2 {κ : Type} [Fintype κ] (w x : κ → B16) {W X : ℝ} (hW : ∑ j, |(w j).val| ≤ W) (hX : ∀ j, |(x j).val| ≤ X) :
    ∑ j, (|(w j).val| + |(x j).val|) ≤ W + Fintype.card κ * X := by
  rw [Finset.sum_add_distrib]
  refine add_le_add hW ?_
  calc ∑ j, |(x j).val| ≤ ∑ _j : κ, X := Finset.sum_le_sum fun j _ => hX j
    _ = Fintype.card κ * X := by simp [Finset.sum_const, Finset.card_univ]

end NetSem2
