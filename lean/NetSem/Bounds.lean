/-
NetSem.Bounds: consequences of the hardware contract that both theorems use.
-/
import NetSem.Kernel

open scoped BigOperators
open B16

namespace NetSem

variable {K : Kernel} {eps base : ℝ} {m0 Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

theorem two_zpow_small {e : ℤ} (he : e ≤ -1) : (2:ℝ) ^ e ≤ 1 / 2 := by
  calc (2:ℝ) ^ e ≤ (2:ℝ) ^ (-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 / 2 := by norm_num

theorem rho_pos (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) : 0 < rho eps x := by
  unfold rho
  apply Real.sqrt_pos.mpr
  have : 0 ≤ (∑ c, (x c).val ^ 2) / (Fintype.card κ : ℝ) := by positivity
  linarith

theorem rho_sq (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) :
    rho eps x ^ 2 = (∑ c, (x c).val ^ 2) / Fintype.card κ + eps := by
  unfold rho
  apply Real.sq_sqrt
  have : 0 ≤ (∑ c, (x c).val ^ 2) / (Fintype.card κ : ℝ) := by positivity
  linarith

/-- a normalised entry is at most the number of entries (in fact its square root) -/
theorem div_rho_le (heps : 0 < eps) {κ : Type} [Fintype κ] (x : κ → B16) (c : κ) :
    |(x c).val / rho eps x| ≤ Fintype.card κ := by
  have hr := rho_pos heps x
  have hn : (1:ℝ) ≤ Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast this
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h1 : (x c).val ^ 2 ≤ ∑ c, (x c).val ^ 2 :=
    Finset.single_le_sum (f := fun c => (x c).val ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ c)
  have h2 := rho_sq heps x
  have h3 : ∑ c, (x c).val ^ 2 ≤ Fintype.card κ * rho eps x ^ 2 := by
    rw [h2, mul_add, mul_div_cancel₀ _ (by positivity)]
    nlinarith
  have h4 : (Fintype.card κ : ℝ) * rho eps x ^ 2 ≤ (Fintype.card κ * rho eps x) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (rho eps x)]
  linarith

theorem Sz.real {Ns : Finset ℕ} {n : ℕ} (h : Sz Ns n) : (n : ℝ) ≤ 2 ^ 13 := by
  have : (n : ℝ) ≤ 1024 := by exact_mod_cast h.1
  linarith

theorem abs_le_of_close {a b δ : ℝ} (h : |a - b| ≤ δ) : |a| ≤ |b| + δ := by
  have := abs_sub_abs_le_abs_sub a b; linarith

/-- the weighted norm: relative error 1/125 -/
theorem norm_spec (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    (hw : (w c).fin) (hwb : |(w c).val| ≤ 2 ^ 20) (hx : ∀ c, (x i c).fin) (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ))
    (hn : Sz Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ |(K.norm w x i c).val - (w c).val * ((x i c).val / rho eps (x i))| ≤
      |(w c).val * ((x i c).val / rho eps (x i))| / 125 + (2:ℝ) ^ (-110:ℤ) := by
  obtain ⟨t, ht, hr⟩ := hK.rms_ok x i hn hx hxb c
  set X := (x i c).val / rho eps (x i) with hX
  have hXb : |X| ≤ 2 ^ 13 := (div_rho_le heps (x i) c).trans hn.real
  have h14 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num [zpow_neg]
  rw [h14] at ht
  have htb : |t| ≤ |X| * (1 + 1 / 16384) := by have := abs_le_of_close ht; linarith
  have hX0 := abs_nonneg X
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have e1 := hr.err (by rw [h120]; nlinarith)
  have hs : (0:ℝ) < (2:ℝ) ^ (-134:ℤ) := by positivity
  have hs1 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 ^ 130 := by
    rw [zpow_neg]; rw [one_div]; apply inv_anti₀ (by positivity); norm_num
  set r := (K.rms x i c).val with hrdef
  have e2 : |r - X| ≤ |X| / 250 + (2:ℝ) ^ (-134:ℤ) := by
    have : |r - X| ≤ |r - t| + |t - X| := by
      have := abs_sub_le r t X; exact this
    linarith
  have hrb : |r| ≤ |X| * (1 + 1 / 250) + (2:ℝ) ^ (-134:ℤ) := by have := abs_le_of_close e2; linarith
  have hw0 := abs_nonneg (w c).val
  have hprod : |(w c).val * r| ≤ |(w c).val * X| * (1 + 1 / 250) + 2 ^ 20 * (2:ℝ) ^ (-134:ℤ) := by
    rw [abs_mul, abs_mul]
    calc |(w c).val| * |r| ≤ |(w c).val| * (|X| * (1 + 1 / 250) + (2:ℝ) ^ (-134:ℤ)) := by
          exact mul_le_mul_of_nonneg_left hrb hw0
      _ = |(w c).val| * |X| * (1 + 1 / 250) + |(w c).val| * (2:ℝ) ^ (-134:ℤ) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hwb hs.le
          linarith
  have hwX : |(w c).val * X| ≤ 2 ^ 33 := by
    rw [abs_mul]
    calc |(w c).val| * |X| ≤ 2 ^ 20 * 2 ^ 13 := mul_le_mul hwb hXb hX0 (by positivity)
      _ = 2 ^ 33 := by norm_num
  have hm := hK.mul_ok (fun ic : I × κ => w ic.2) (fun ic => K.rms x ic.1 ic.2) (i, c) hw hr.fin (by
    rw [h120]
    have : |(w c).val * r| ≤ 2 ^ 120 := by
      refine hprod.trans ?_
      have h1 : (2:ℝ) ^ 20 * (2:ℝ) ^ (-134:ℤ) ≤ 1 := by
        calc (2:ℝ) ^ 20 * (2:ℝ) ^ (-134:ℤ) ≤ 2 ^ 20 * (1 / 2 ^ 130) := mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ ≤ 1 := by norm_num
      linarith
    exact this)
  have hm' : IsRound ((w c).val * r) (K.norm w x i c) := hm
  refine ⟨hm'.fin, ?_⟩
  have e3 := hm'.err (by
    rw [h120]; refine hprod.trans ?_
    have h1 : (2:ℝ) ^ 20 * (2:ℝ) ^ (-134:ℤ) ≤ 1 := by
      calc (2:ℝ) ^ 20 * (2:ℝ) ^ (-134:ℤ) ≤ 2 ^ 20 * (1 / 2 ^ 130) := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ ≤ 1 := by norm_num
    linarith)
  have e4 : |(w c).val * r - (w c).val * X| ≤ |(w c).val * X| / 250 + 2 ^ 20 * (2:ℝ) ^ (-134:ℤ) := by
    rw [← mul_sub, abs_mul]
    calc |(w c).val| * |r - X| ≤ |(w c).val| * (|X| / 250 + (2:ℝ) ^ (-134:ℤ)) := mul_le_mul_of_nonneg_left e2 hw0
      _ = |(w c).val| * |X| / 250 + |(w c).val| * (2:ℝ) ^ (-134:ℤ) := by ring
      _ ≤ _ := by rw [abs_mul]; have := mul_le_mul_of_nonneg_right hwb hs.le; linarith
  have e5 : |(K.norm w x i c).val - (w c).val * X| ≤ |(K.norm w x i c).val - (w c).val * r| + |(w c).val * r - (w c).val * X| :=
    abs_sub_le _ _ _
  have e6 : (2:ℝ) ^ (-110:ℤ) = 2 ^ 24 * (2:ℝ) ^ (-134:ℤ) := by
    rw [show (-110:ℤ) = 24 + (-134) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  rw [e6]
  have h7 := abs_nonneg ((w c).val * X)
  nlinarith

theorem norm_bd (hK : K.Ok eps base m0 Pmax Ws Ns) (heps : 0 < eps) {I κ : Type} [Fintype κ] (w : κ → B16) (x : I → κ → B16) (i : I) (c : κ)
    {W : ℝ} (hW1 : 1 ≤ W) (hW2 : W ≤ 2 ^ 20) (hw : (w c).fin) (hwb : |(w c).val| ≤ W) (hx : ∀ c, (x i c).fin)
    (hxb : ∀ c, |(x i c).val| ≤ (2:ℝ) ^ (56:ℤ)) (hn : Sz Ns (Fintype.card κ)) :
    (K.norm w x i c).fin ∧ |(K.norm w x i c).val| ≤ 2 * W * Fintype.card κ := by
  obtain ⟨h1, h2⟩ := norm_spec hK heps w x i c hw (hwb.trans hW2) hx hxb hn
  refine ⟨h1, ?_⟩
  have h3 := abs_le_of_close h2
  have hcard : (1:ℝ) ≤ Fintype.card κ := by
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨c⟩
    exact_mod_cast this
  have h4 : |(w c).val * ((x i c).val / rho eps (x i))| ≤ W * Fintype.card κ := by
    rw [abs_mul]; exact mul_le_mul hwb (div_rho_le heps (x i) c) (abs_nonneg _) (by linarith)
  have h5 : (2:ℝ) ^ (-110:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  nlinarith

theorem nnz_le {κ : Type} [Fintype κ] (f : κ → ℝ) : (nnz f : ℝ) ≤ Fintype.card κ := by
  classical
  unfold nnz
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- a whole multiple of a power of two that is not too small is not subnormal -/
theorem nrm_int {a : B16} (z e : ℤ) (he : -126 ≤ e) (h : a.val = z * (2:ℝ) ^ e) : Nrm a := by
  by_cases hz : z = 0
  · left; rw [h, hz]; simp
  · right
    have hp : (0:ℝ) < (2:ℝ) ^ e := by positivity
    rw [h, abs_mul, abs_of_pos hp]
    have h1 : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have h2 : (2:ℝ) ^ (-126:ℤ) ≤ (2:ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
    nlinarith

/-- general error bound of a linear layer entry, before the final rounding; `2^s` bounds the total size of the factors -/
theorem LinVal.close {κ : Type} [Fintype κ] {w x : κ → B16} {t : ℝ} (h : LinVal w x t) (hn : Fintype.card κ ≤ 1024) {s : ℤ} (hs : 16 ≤ s)
    (hsz : ∑ j, (|(w j).val| + |(x j).val|) ≤ (2:ℝ) ^ s) :
    |t - ∑ j, (w j).val * (x j).val| ≤ (Fintype.card κ : ℝ) / 8388608 * (∑ j, |(w j).val * (x j).val|) + (2:ℝ) ^ (s - 125) := by
  refine h.err.trans ?_
  have h0 : (0:ℝ) ≤ nnz fun j => (w j).val * (x j).val := by positivity
  have hnz := nnz_le fun j => (w j).val * (x j).val
  have h1 : (Fintype.card κ : ℝ) ≤ 1024 := by exact_mod_cast hn
  have h2 : 0 ≤ ∑ j, |(w j).val * (x j).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e1 : (2:ℝ) ^ (-23:ℤ) = 1 / 8388608 := by norm_num [zpow_neg]
  have two : (2:ℝ) ≠ 0 := by norm_num
  have e2 : (2:ℝ) ^ (s - 125) = (2:ℝ) ^ (s - 126) + (2:ℝ) ^ (s - 126) := by
    rw [show s - 125 = (s - 126) + 1 by ring, zpow_add₀ two]; ring
  have h3 : (2:ℝ) ^ (-126:ℤ) * ∑ j, (|(w j).val| + |(x j).val|) ≤ (2:ℝ) ^ (s - 126) := by
    calc _ ≤ (2:ℝ) ^ (-126:ℤ) * (2:ℝ) ^ s := mul_le_mul_of_nonneg_left hsz (by positivity)
      _ = _ := by rw [← zpow_add₀ two]; congr 1; ring
  have h4 : (nnz (fun j => (w j).val * (x j).val) : ℝ) * (2:ℝ) ^ (-123:ℤ) ≤ (2:ℝ) ^ (s - 126) := by
    calc _ ≤ (1024:ℝ) * (2:ℝ) ^ (-123:ℤ) := mul_le_mul_of_nonneg_right (hnz.trans h1) (by positivity)
      _ = (2:ℝ) ^ (-113:ℤ) := by rw [show (1024:ℝ) = (2:ℝ) ^ (10:ℤ) by norm_num, ← zpow_add₀ two]; norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h5 : (nnz (fun j => (w j).val * (x j).val) : ℝ) * ((2:ℝ) ^ (-23:ℤ) * ∑ j, |(w j).val * (x j).val|) ≤
      (Fintype.card κ : ℝ) / 8388608 * ∑ j, |(w j).val * (x j).val| := by
    rw [e1]; have := mul_le_mul_of_nonneg_right hnz h2; linarith
  rw [e2, mul_add]
  calc _ ≤ (Fintype.card κ : ℝ) / 8388608 * (∑ j, |(w j).val * (x j).val|) + (2:ℝ) ^ (s - 126) + (2:ℝ) ^ (s - 126) := add_le_add (add_le_add h5 h4) h3
    _ = _ := by ring

theorem lin_bd (hK : K.Ok eps base m0 Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι)
    (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) {A : ℝ} (hA : ∑ j, |(w i j).val * (x p j).val| ≤ A) (hA2 : A ≤ 2 ^ 100)
    (hn : Sh Ws ι κ) {s : ℤ} (hs : 16 ≤ s) (hs2 : s ≤ 124) (hsz : ∑ j, (|(w i j).val| + |(x p j).val|) ≤ (2:ℝ) ^ s) :
    (K.lin w x p i).fin ∧ |(K.lin w x p i).val| ≤ 2 * A + (2:ℝ) ^ (s - 124) := by
  have h120 : (2:ℝ) ^ (120:ℤ) = 2 ^ 120 := by norm_num
  have two : (2:ℝ) ≠ 0 := by norm_num
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hn hw hx (by rw [h120]; linarith)
  refine ⟨hr.fin, ?_⟩
  have h1 := ht.close hn.1 hs hsz
  have h2 := abs_le_of_close h1
  have h3 : |∑ j, (w i j).val * (x p j).val| ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.abs_sum_le_sum_abs _ _
  have hS : 0 ≤ ∑ j, |(w i j).val * (x p j).val| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc : (Fintype.card κ : ℝ) / 8388608 ≤ 1 / 1024 := by
    have : (Fintype.card κ : ℝ) ≤ 1024 := by exact_mod_cast hn.1
    linarith
  have hc' := mul_le_mul_of_nonneg_right hc hS
  have hA0 : 0 ≤ A := hS.trans hA
  have hq0 : (0:ℝ) < (2:ℝ) ^ (s - 125) := by positivity
  have hq1 : (2:ℝ) ^ (s - 125) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have e1 : (2:ℝ) ^ (s - 124) = 2 * (2:ℝ) ^ (s - 125) := by
    rw [show s - 124 = 1 + (s - 125) by ring, zpow_add₀ two]; norm_num
  have h134 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 125) / 4 := by
    have : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (s - 127) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2:ℝ) ^ (s - 125) = 4 * (2:ℝ) ^ (s - 127) := by
      rw [show s - 125 = 2 + (s - 127) by ring, zpow_add₀ two]; norm_num
    rw [e, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]; exact this
  have h4 : |t| ≤ A * (1 + 1 / 1024) + (2:ℝ) ^ (s - 125) := by linarith
  have h5 := hr.err (by rw [h120]; linarith)
  have h6 := abs_le_of_close h5
  rw [e1]
  clear h1 h2 h5 e1 h120
  generalize (2:ℝ) ^ (s - 125) = q at *
  generalize (2:ℝ) ^ (-134:ℤ) = q' at *
  linarith

/-- a sum of zeros is zero -/
theorem lin_zero (hK : K.Ok eps base m0 Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι)
    (hn : Sh Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) (h0 : ∀ j, (w i j).val * (x p j).val = 0) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = 0 := by
  have hs : ∑ j, |(w i j).val * (x p j).val| = 0 := Finset.sum_eq_zero fun j _ => by rw [h0 j, abs_zero]
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hn hw hx (by rw [hs]; positivity)
  refine ⟨hr.fin, ?_⟩
  rw [ht.zero h0] at hr
  exact hr.zero

/-- whole multiples of one unit that fit are added exactly, in every order -/
theorem lin_int (hK : K.Ok eps base m0 Pmax Ws Ns) {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i : ι)
    (hn : Sh Ws ι κ) (hw : ∀ j, (w i j).fin) (hx : ∀ j, (x p j).fin) (e : ℤ) (he : -126 ≤ e) (he' : e ≤ 90) (z : κ → ℤ)
    (hnr : ∀ j, (w i j).val * (x p j).val = 0 ∨ (Nrm (w i j) ∧ Nrm (x p j)))
    (hz : ∀ j, (w i j).val * (x p j).val = z j * (2:ℝ) ^ e) (hs : ∑ j, |z j| ≤ 2 ^ 24) (hb : |∑ j, z j| ≤ 256) :
    (K.lin w x p i).fin ∧ (K.lin w x p i).val = ((∑ j, z j : ℤ) : ℝ) * (2:ℝ) ^ e := by
  have hp : (0:ℝ) < (2:ℝ) ^ e := by positivity
  have h1 : ∑ j, |(w i j).val * (x p j).val| = ((∑ j, |z j| : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j, abs_mul, abs_of_pos hp]
  have h2 : ((∑ j, |z j| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hs
  have h3 : ∑ j, |(w i j).val * (x p j).val| ≤ (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e := by
    rw [h1]; have := mul_le_mul_of_nonneg_right h2 hp.le; norm_num at this ⊢; linarith
  have h4 : (2:ℝ) ^ (24:ℤ) * (2:ℝ) ^ e ≤ (2:ℝ) ^ (120:ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨t, ht, hr⟩ := hK.lin_ok w x p i hn hw hx (h3.trans h4)
  refine ⟨hr.fin, ?_⟩
  have h5 := ht.exact e he hnr (fun j => ⟨z j, hz j⟩) h3
  have h6 : ∑ j, (w i j).val * (x p j).val = ((∑ j, z j : ℤ) : ℝ) * (2:ℝ) ^ e := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => hz j
  exact hr.of_int _ e hb (by omega) (by omega) (h5.trans h6)

/-- size of all factors of one entry, from bounds on the two rows -/
theorem size_le {κ : Type} [Fintype κ] (w x : κ → B16) (hn : Fintype.card κ ≤ 1024) {W X : ℝ} (hW : ∑ j, |(w j).val| ≤ W) (hX : ∀ j, |(x j).val| ≤ X)
    {s : ℤ} (h : W + 1024 * X ≤ (2:ℝ) ^ s) (hX0 : 0 ≤ X) : ∑ j, (|(w j).val| + |(x j).val|) ≤ (2:ℝ) ^ s := by
  rw [Finset.sum_add_distrib]
  refine le_trans (add_le_add hW ?_) h
  calc ∑ j, |(x j).val| ≤ ∑ _j : κ, X := Finset.sum_le_sum fun j _ => hX j
    _ = Fintype.card κ * X := by simp [Finset.sum_const, Finset.card_univ]
    _ ≤ 1024 * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hX0

theorem ropeR_bd {m : ℕ} (x : HD m → ℝ) (p : ℕ) (f : HD m) : |ropeR base x p f| ≤ |x (0, f.2)| + |x (1, f.2)| := by
  unfold ropeR
  have hc := Real.abs_cos_le_one (p * theta base m f.2)
  have hs := Real.abs_sin_le_one (p * theta base m f.2)
  have h0 := abs_nonneg (x (0, f.2)); have h1 := abs_nonneg (x (1, f.2))
  split_ifs
  · calc _ ≤ |x (0, f.2) * Real.cos (p * theta base m f.2)| + |x (1, f.2) * Real.sin (p * theta base m f.2)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; nlinarith
  · calc _ ≤ |x (1, f.2) * Real.cos (p * theta base m f.2)| + |x (0, f.2) * Real.sin (p * theta base m f.2)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; nlinarith

theorem rope_bd (hK : K.Ok eps base m0 Pmax Ws Ns) {T H m : ℕ} (x : Fin H → Fin T → HD m → B16) (a : Fin H) (p : Fin T) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ 38) (hx : ∀ f, (x a p f).fin) (hxb : ∀ f, |(x a p f).val| ≤ B) (f : HD m) :
    (K.rope x a p f).fin ∧ |(K.rope x a p f).val| ≤ 3 * B := by
  have h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
  obtain ⟨h1, h2⟩ := hK.rope_bd x a p hx (fun f => (hxb f).trans (by rw [h40]; linarith)) f
  refine ⟨h1, ?_⟩
  have h5 := hxb (0, f.2); have h6 := hxb (1, f.2)
  have h7 : (2:ℝ) ^ (-130:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
  linarith

end NetSem
