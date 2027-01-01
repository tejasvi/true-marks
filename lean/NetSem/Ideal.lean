/-
NetSem.Ideal: the contract is satisfiable.  The machine that computes every operation exactly and rounds once to a nearest bfloat16 meets
it; exponentials below e^-104 count as zero there, as in single precision.
-/
import NetSem.Bounds

open scoped BigOperators
open B16

namespace NetSem

theorem exists_round (t : ℝ) : ∃ r : B16, IsRound t r := by
  classical
  obtain ⟨r, hr1, hr2⟩ := Finset.exists_min_image (Finset.univ.filter fun b : B16 => b.fin) (fun b => |t - b.val|) ⟨0#16, by simp; decide⟩
  exact ⟨r, (Finset.mem_filter.mp hr1).2, fun b hb => hr2 b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩

/-- a nearest bfloat16 -/
noncomputable def rnd (t : ℝ) : B16 := (exists_round t).choose
theorem rnd_ok (t : ℝ) : IsRound t (rnd t) := (exists_round t).choose_spec

/-- the exact SiLU -/
noncomputable def siluR (x : ℝ) : ℝ := x / (1 + Real.exp (-x))

/-- exponential with results below e^-104 replaced by zero (single precision has no smaller positive numbers) -/
noncomputable def fexp (x : ℝ) : ℝ := if x < -104 then 0 else Real.exp x

/-- largest score among the positions up to `p` -/
noncomputable def top {T : ℕ} (s : Fin T → ℝ) (p : Fin T) : ℝ := (Finset.univ.filter fun j => j ≤ p).sup' ⟨p, by simp⟩ s

/-- softmax weight -/
noncomputable def wgt {T : ℕ} (s : Fin T → ℝ) (p j : Fin T) : ℝ :=
  if j ≤ p then fexp (s j - top s p) / ∑ i ∈ Finset.univ.filter (fun i => i ≤ p), fexp (s i - top s p) else 0

/-- the machine that rounds every exact result once -/
noncomputable def ideal (eps base : ℝ) : Kernel where
  lin := fun w x p i => rnd (∑ j, (w i j).val * (x p j).val)
  rms := fun x i c => rnd ((x i c).val / rho eps (x i))
  mul := fun x y i => rnd ((x i).val * (y i).val)
  add := fun x y i => rnd ((x i).val + (y i).val)
  silu := fun x i => rnd (siluR (x i).val)
  rope := fun x a p f => rnd (ropeR base (fun f => (x a p f).val) p f)
  attn := fun q k v a p f => rnd (∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val)

theorem exp_big {x : ℝ} (hx : 128 ≤ x) : (2:ℝ) ^ 150 * x ≤ Real.exp x := by
  have h1 : (2:ℝ) ^ 160 ≤ Real.exp 128 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 128 = Real.exp 1 ^ 128 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (2:ℝ) ^ 160 = (2 ^ 5) ^ 32 := by norm_num
      _ ≤ (2.7 ^ 4) ^ 32 := pow_le_pow_left₀ (by norm_num) (by norm_num) 32
      _ = 2.7 ^ 128 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 128
  have h2 : 1 + (x - 128) ≤ Real.exp (x - 128) := by have := Real.add_one_le_exp (x - 128); linarith
  have e : Real.exp x = Real.exp 128 * Real.exp (x - 128) := by rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h3 : (2:ℝ) ^ 160 * (1 + (x - 128)) ≤ Real.exp 128 * Real.exp (x - 128) := mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
  refine le_trans ?_ h3
  norm_num; nlinarith

theorem tiny_round {t : ℝ} (h : |t| ≤ 1 / 2 ^ 140) : (rnd t).val = 0 := by
  have h1 := rnd_ok t
  by_contra hne
  have h2 := h1.2 0#16 (by decide)
  have z0 : B16.val 0#16 = 0 := val_eq_zero.mpr (by decide)
  rw [z0, sub_zero] at h2
  have h3 : (2:ℝ) ^ (-133:ℤ) ≤ |(rnd t).val| := by
    unfold B16.val; rw [abs_mul, abs_of_pos unit_pos]
    have hi : (rnd t).ival ≠ 0 := fun hh => hne (val_eq_zero.mpr hh)
    have : (1:ℝ) ≤ |((rnd t).ival : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    nlinarith [unit_pos]
  have h4 : |(rnd t).val| ≤ |t| + |t - (rnd t).val| := by
    have := abs_sub_abs_le_abs_sub (rnd t).val t; rw [abs_sub_comm] at this; linarith
  have e : (2:ℝ) ^ (-133:ℤ) = 1 / 2 ^ 133 := by rw [zpow_neg]; norm_num
  rw [e] at h3
  have : (1:ℝ) / 2 ^ 133 = 128 * (1 / 2 ^ 140) := by norm_num
  have p0 : (0:ℝ) < 1 / 2 ^ 140 := by positivity
  linarith

theorem fexp_nonneg (x : ℝ) : 0 ≤ fexp x := by unfold fexp; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

theorem wgt_facts {T : ℕ} (s : Fin T → ℝ) (p : Fin T) : (∀ j, 0 ≤ wgt s p j) ∧ ∑ j, wgt s p j = 1 := by
  classical
  set S := ∑ i ∈ Finset.univ.filter (fun i => i ≤ p), fexp (s i - top s p) with hS
  have hpos : 0 < S := by
    obtain ⟨i, hi, hi2⟩ := Finset.exists_mem_eq_sup' (⟨p, by simp⟩ : (Finset.univ.filter fun j => j ≤ p).Nonempty) s
    have h1 : fexp (s i - top s p) = 1 := by unfold top; rw [hi2, sub_self]; unfold fexp; norm_num
    have : fexp (s i - top s p) ≤ S := Finset.single_le_sum (f := fun i => fexp (s i - top s p)) (fun i _ => fexp_nonneg _) hi
    rw [h1] at this; linarith
  constructor
  · intro j; unfold wgt; split_ifs
    · exact div_nonneg (fexp_nonneg _) hpos.le
    · exact le_rfl
  · unfold wgt
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self hpos.ne'

/-- **The contract is satisfiable.** -/
theorem ideal_ok {eps base : ℝ} {m0 Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} : (ideal eps base).Ok eps base m0 Pmax Ws Ns where
  add_ok := fun x y i _ _ _ => rnd_ok _
  mul_ok := fun x y i _ _ _ => rnd_ok _
  lin_ok := fun w x p i _ _ _ _ => ⟨_, ⟨by rw [sub_self, abs_zero]; positivity, fun h => Finset.sum_eq_zero fun j _ => h j, fun _ _ _ _ _ => rfl⟩, rnd_ok _⟩
  rms_ok := fun x i _ _ _ c => ⟨_, by rw [sub_self, abs_zero]; positivity, rnd_ok _⟩
  silu_neg := fun x i _ hx => by
    refine ⟨(rnd_ok _).fin, tiny_round ?_⟩
    have h1 := exp_big (x := -(x i).val) (by linarith)
    have h2 : (0:ℝ) < Real.exp (-(x i).val) := Real.exp_pos _
    unfold siluR
    rw [abs_div, abs_of_pos (show (0:ℝ) < 1 + Real.exp (-(x i).val) by linarith), abs_of_neg (show (x i).val < 0 by linarith), div_le_iff₀ (by linarith)]
    have e : (1:ℝ) / 2 ^ 140 * (1 + Real.exp (-(x i).val)) = (1 + Real.exp (-(x i).val)) / 2 ^ 140 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : -(x i).val * 2 ^ 140 ≤ 2 ^ 150 * -(x i).val := by nlinarith
    linarith
  silu_zero := fun x i _ hx => by
    refine ⟨(rnd_ok _).fin, tiny_round ?_⟩
    unfold siluR; rw [hx, zero_div, abs_zero]; positivity
  silu_pos := fun x i hf hx => by
    have h1 := exp_big hx
    have h2 : Real.exp (-(x i).val) * Real.exp (x i).val = 1 := by rw [← Real.exp_add]; simp
    have h3 : (0:ℝ) < Real.exp (-(x i).val) := Real.exp_pos _
    have hv : (0:ℝ) < (x i).val := by linarith
    have hsm : Real.exp (-(x i).val) ≤ 1 / 1024 := by
      by_contra hcon; rw [not_le] at hcon
      have : 1 / 1024 * (2 ^ 150 * (x i).val) < 1 := by
        calc 1 / 1024 * (2 ^ 150 * (x i).val) ≤ 1 / 1024 * Real.exp (x i).val := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ < Real.exp (-(x i).val) * Real.exp (x i).val := mul_lt_mul_of_pos_right hcon (Real.exp_pos _)
          _ = 1 := h2
      norm_num at this; nlinarith
    have hs : |siluR (x i).val - (x i).val| ≤ |(x i).val| / 1024 := by
      unfold siluR
      have e : (x i).val / (1 + Real.exp (-(x i).val)) - (x i).val = -((x i).val * Real.exp (-(x i).val) / (1 + Real.exp (-(x i).val))) := by field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hv, div_le_iff₀ (by linarith)]
      nlinarith
    have := (rnd_ok (siluR (x i).val)).snap hf hv.ne' hs
    show (rnd (siluR (x i).val)).fin ∧ (rnd (siluR (x i).val)).val = (x i).val
    rw [this]; exact ⟨hf, rfl⟩
  silu_bd := fun x i hf => by
    refine ⟨(rnd_ok _).fin, ?_⟩
    have h3 : (0:ℝ) < Real.exp (-(x i).val) := Real.exp_pos _
    have hs : |siluR (x i).val| ≤ |(x i).val| := by
      unfold siluR; rw [abs_div, abs_of_pos (show (0:ℝ) < 1 + Real.exp (-(x i).val) by linarith)]
      exact div_le_self (abs_nonneg _) (by linarith)
    by_cases hb : |(x i).val| ≤ 128
    · have h1 := (rnd_ok (siluR (x i).val)).err (hs.trans (hb.trans (by norm_num)))
      have h2 := abs_le_of_close h1
      have h4 : (2:ℝ) ^ (-134:ℤ) ≤ 1 / 2 := two_zpow_small (by norm_num)
      show |(rnd (siluR (x i).val)).val| ≤ _
      linarith
    · rw [not_le] at hb
      rcases lt_abs.mp hb with h | h
      · -- large positive: returned unchanged
        have h1 := exp_big h.le
        have h2 : Real.exp (-(x i).val) * Real.exp (x i).val = 1 := by rw [← Real.exp_add]; simp
        have hv : (0:ℝ) < (x i).val := by linarith
        have hsm : Real.exp (-(x i).val) ≤ 1 / 1024 := by
          by_contra hcon; rw [not_le] at hcon
          have : 1 / 1024 * (2 ^ 150 * (x i).val) < 1 := by
            calc 1 / 1024 * (2 ^ 150 * (x i).val) ≤ 1 / 1024 * Real.exp (x i).val := mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ < Real.exp (-(x i).val) * Real.exp (x i).val := mul_lt_mul_of_pos_right hcon (Real.exp_pos _)
              _ = 1 := h2
          norm_num at this; nlinarith
        have hs : |siluR (x i).val - (x i).val| ≤ |(x i).val| / 1024 := by
          unfold siluR
          have e : (x i).val / (1 + Real.exp (-(x i).val)) - (x i).val = -((x i).val * Real.exp (-(x i).val) / (1 + Real.exp (-(x i).val))) := by field_simp; ring
          rw [e, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hv, div_le_iff₀ (by linarith)]
          nlinarith
        have := (rnd_ok (siluR (x i).val)).snap hf hv.ne' hs
        show |(rnd (siluR (x i).val)).val| ≤ _
        rw [this]; linarith
      · have h1 := exp_big (x := -(x i).val) h.le
        have : (rnd (siluR (x i).val)).val = 0 := by
          apply tiny_round
          unfold siluR
          rw [abs_div, abs_of_pos (show (0:ℝ) < 1 + Real.exp (-(x i).val) by linarith), abs_of_neg (show (x i).val < 0 by linarith), div_le_iff₀ (by linarith)]
          have e : (1:ℝ) / 2 ^ 140 * (1 + Real.exp (-(x i).val)) = (1 + Real.exp (-(x i).val)) / 2 ^ 140 := by ring
          rw [e, le_div_iff₀ (by positivity)]
          have h3 : -(x i).val * 2 ^ 140 ≤ 2 ^ 150 * -(x i).val := by nlinarith
          linarith
        show |(rnd (siluR (x i).val)).val| ≤ _
        rw [this, abs_zero]; positivity
  rope_bd := fun x a p _ hb f => by
    refine ⟨(rnd_ok _).fin, ?_⟩
    have h1 : |ropeR base (fun f => (x a p f).val) p f| ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| := ropeR_bd (base := base) (fun f => (x a p f).val) p f
    have h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
    have b0 := hb (0, f.2); have b1 := hb (1, f.2)
    rw [h40] at b0 b1
    have h2 := abs_le_of_close ((rnd_ok (ropeR base (fun f => (x a p f).val) p f)).err (by
      rw [show (2:ℝ) ^ (120:ℤ) = 2 ^ 120 by norm_num]; refine h1.trans ?_; norm_num at b0 b1 ⊢; linarith))
    have h3 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-130:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c0 := abs_nonneg (x a p (0, f.2)).val
    have c1 := abs_nonneg (x a p (1, f.2)).val
    show |(rnd (ropeR base (fun f => (x a p f).val) p f)).val| ≤ _
    linarith
  rope_ok := fun x a p _ _ hb f => by
    have h1 : |ropeR base (fun f => (x a p f).val) p f| ≤ |(x a p (0, f.2)).val| + |(x a p (1, f.2)).val| := ropeR_bd (base := base) (fun f => (x a p f).val) p f
    have h40 : (2:ℝ) ^ (40:ℤ) = 2 ^ 40 := by norm_num
    have b0 := hb (0, f.2); have b1 := hb (1, f.2)
    rw [h40] at b0 b1
    have h2 := (rnd_ok (ropeR base (fun f => (x a p f).val) p f)).err (by
      rw [show (2:ℝ) ^ (120:ℤ) = 2 ^ 120 by norm_num]; refine h1.trans ?_; norm_num at b0 b1 ⊢; linarith)
    have h3 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-130:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have c0 := abs_nonneg (x a p (0, f.2)).val
    have c1 := abs_nonneg (x a p (1, f.2)).val
    show |(rnd (ropeR base (fun f => (x a p f).val) p f)).val - _| ≤ _
    linarith
  attn_bd := fun q k v _ _ _ _ _ hvf a p f B0 hv0 => by
    refine ⟨(rnd_ok _).fin, ?_⟩
    -- the bound may be replaced by one that is at most 2^100
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_left B0 ((2:ℝ) ^ (100:ℤ))) (by norm_num : (0:ℝ) ≤ 2))
    have hB : min B0 ((2:ℝ) ^ (100:ℤ)) ≤ (2:ℝ) ^ (100:ℤ) := min_le_right _ _
    have hv : ∀ j ≤ p, |(v a j f).val| ≤ min B0 ((2:ℝ) ^ (100:ℤ)) := fun j hj => le_min (hv0 j hj) (hvf a j f).2
    generalize min B0 ((2:ℝ) ^ (100:ℤ)) = B at hB hv ⊢
    obtain ⟨w1, w2⟩ := wgt_facts (fun j => score (q a p) (k a j)) p
    set t := ∑ j, wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val with ht
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hv p le_rfl)
    have h1 : |t| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |wgt (fun j => score (q a p) (k a j)) p j * (v a j f).val| ≤ ∑ j, wgt (fun j => score (q a p) (k a j)) p j * B := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (w1 j)]
            by_cases hj : j ≤ p
            · exact mul_le_mul_of_nonneg_left (hv j hj) (w1 j)
            · have : wgt (fun j => score (q a p) (k a j)) p j = 0 := by unfold wgt; rw [ite_eq_right hj]
              rw [this, zero_mul, zero_mul]
        _ = B := by rw [← Finset.sum_mul, w2, one_mul]
    show |(rnd t).val| ≤ 2 * B
    -- either every value is zero, or `B` is at least the smallest positive number
    by_cases hz : ∀ j ≤ p, (v a j f).val = 0
    · have : t = 0 := by
        rw [ht]; refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ≤ p
        · rw [hz j hj, mul_zero]
        · have : wgt (fun j => score (q a p) (k a j)) p j = 0 := by unfold wgt; rw [ite_eq_right hj]
          rw [this, zero_mul]
      rw [tiny_round (by rw [this, abs_zero]; positivity), abs_zero]; linarith
    · rw [not_forall] at hz; obtain ⟨j, hz⟩ := hz
      rw [Classical.not_imp] at hz; obtain ⟨hj, hne⟩ := hz
      have h2 : (2:ℝ) ^ (-133:ℤ) ≤ B := by
        refine le_trans ?_ (hv j hj)
        unfold B16.val; rw [abs_mul, abs_of_pos unit_pos]
        have hi : (v a j f).ival ≠ 0 := fun hh => hne (val_eq_zero.mpr hh)
        have : (1:ℝ) ≤ |((v a j f).ival : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        nlinarith [unit_pos]
      have h3 := abs_le_of_close ((rnd_ok t).err (h1.trans (hB.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))))
      have e : (2:ℝ) ^ (-133:ℤ) = 2 * (2:ℝ) ^ (-134:ℤ) := by
        rw [show (-133:ℤ) = 1 + (-134) by norm_num, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
      rw [e] at h2
      have fin' : ∀ r t' B' q : ℝ, r ≤ t' + (t' / 256 + q) → t' ≤ B' → 2 * q ≤ B' → 0 ≤ B' → r ≤ 2 * B' := by intro r t' B' q a1 a2 a3 a4; linarith
      exact fin' _ _ _ _ h3 h1 h2 hB0
  attn_pick := fun {T H κ} _ q k v _ _ _ _ _ hvf a p js hjs _ hlead f _ => by
    refine ⟨(rnd_ok _).fin, ?_⟩
    classical
    set s : Fin T → ℝ := fun j => score (q a p) (k a j) with hs
    have htop : top s p = s js := by
      unfold top; apply le_antisymm
      · refine Finset.sup'_le _ _ fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        by_cases h : j = js
        · rw [h]
        · have := hlead j hj' h; show s j ≤ s js; simp only [hs]; linarith
      · exact Finset.le_sup' s (show js ∈ Finset.univ.filter (fun j => j ≤ p) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩)
    have hf : ∀ j ≤ p, fexp (s j - top s p) = if j = js then 1 else 0 := by
      intro j hj
      rw [htop]
      by_cases h : j = js
      · rw [ite_eq_left h, h, sub_self]; unfold fexp; norm_num
      · rw [ite_eq_right h]; unfold fexp
        have := hlead j hj h
        rw [ite_eq_left (by simp only [hs]; linarith)]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i => i ≤ p), fexp (s i - top s p) = 1 := by
      rw [Finset.sum_congr rfl fun i hi => hf i (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_ite_eq', ite_eq_left (show js ∈ Finset.univ.filter (fun j => j ≤ p) from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩)]
    have hw : ∀ j, wgt s p j = if j = js then 1 else 0 := by
      intro j; unfold wgt; rw [hsum, div_one]
      by_cases hj : j ≤ p
      · rw [ite_eq_left hj, hf j hj]
      · rw [ite_eq_right hj, ite_eq_right (fun h : j = js => hj (by rw [h]; exact hjs))]
    have ht : ∑ j, wgt s p j * (v a j f).val = (v a js f).val := by
      rw [Finset.sum_congr rfl fun j _ => by rw [hw j]]; simp
    show (rnd (∑ j, wgt s p j * (v a j f).val)).val = _
    exact (rnd_ok _).exact (hvf a js f).1 ht

/-- some machine meets the contract, for every choice of the constants -/
theorem contract_satisfiable (eps base : ℝ) (m0 Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ) :
    ∃ K : Kernel, K.Ok eps base m0 Pmax Ws Ns := ⟨ideal eps base, ideal_ok⟩

end NetSem
