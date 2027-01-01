/-
TM.Look.P10Ye2: the MLP's norm at a YES or GIVEN row after layer 10's attention.
The row y is PYES outside the copy columns (in value) and holds copies of size at most 51 x 2^-47 in them (`YesIn`).  Its
scale keeps PYES's bracket R (`yes_rho`: the copies add at most 2560 (51 x 2^86)^2 to the sum of squares, within the kernel
check of TM.Look.P10Ye1.chk_yes).  So (`yes_norm`):
* outside the copy columns and the unsettled columns the normalised entries are PYES's (`pyesHat`): 9/8 at column 1, 197/64 at
  column 10, 0 at column 17 and on the support of v40;
* a copy 2^-43 normalises to 51 x 2^-43, a copy 2^-49 to 51 x 2^-49, a copy 0 to 0;
* every normalised entry is finite and within 1/200 of y / rho (plus 2^-134).
-/
import TM.Look.P10Ye1

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

attribute [local irreducible] TM.Look.Data.PY.pyesBits TM.Look.Data.PY.pyesHat TM.Look.Data.PY.pyesBad

/-- the row at a YES or GIVEN position after layer 10's attention -/
structure YesIn (y : Fin 2560 → B16) : Prop where
  fin : ∀ c, (y c).fin
  pyes : ∀ c : Fin 2560, c.val ∉ Q4.colCopy → (y c).val = (bv (pyesBits.getD c.val 0)).val
  copy : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(y c).val| ≤ 51 * (2:ℝ) ^ (-47:ℤ)

theorem pyes_fields : pyesBits.length = 2560 ∧ pyesBits.all (fun b => finB b && decide (|iv b| ≤ 2 ^ 153)) = true ∧
    brk pyesBits 2560 1 1000000 pyesR = true ∧ entsOK pyesR pyesBad 0 pyesBits pyesHat = true := by
  have h := pyes_chk
  unfold chkNormW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem yesIn_bd {y : Fin 2560 → B16} (hy : YesIn y) (c : Fin 2560) : |(y c).val| ≤ 2 ^ 20 := by
  by_cases hc : c.val ∈ Q4.colCopy
  · exact (hy.copy c hc).trans (by norm_num [zpow_neg])
  · rw [hy.pyes c hc]
    obtain ⟨hl, hall, -, -⟩ := pyes_fields
    have := List.all_eq_true.mp hall _ (getD_mem_of_lt (by rw [hl]; exact c.isLt))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have h2 := abs_val_le (a := bv (pyesBits.getD c.val 0)) (n := 153) this.2
    have e : (2:ℝ) ^ ((153:ℕ) - 133 : ℤ) = 2 ^ 20 := by norm_num
    rw [e] at h2; exact h2

/-- **the scale of the row**: PYES's bracket -/
theorem yes_rho {y : Fin 2560 → B16} (hy : YesIn y) :
    (pyesR : ℝ) / 2 ^ 40 ≤ rho ((1 : ℕ) / (1000000 : ℕ)) y ∧ rho ((1 : ℕ) / (1000000 : ℕ)) y ≤ (pyesR + 1 : ℝ) / 2 ^ 40 := by
  obtain ⟨hl, -, hbrk, -⟩ := pyes_fields
  obtain ⟨-, hup, -, -⟩ := chk_yes
  simp only [brk, Bool.and_eq_true, decide_eq_true_eq] at hbrk
  obtain ⟨⟨hR0, h1⟩, -⟩ := hbrk
  have hup' := of_decide_eq_true hup
  have hSPc : ∑ c : Fin 2560, iv (pyesBits.getD c.val 0) ^ 2 = (pyesBits.map fun b => iv b ^ 2).sum :=
    sum_getD2560 (fun b => iv b ^ 2) pyesBits hl
  have hpt : ∀ c : Fin 2560, iv (pyesBits.getD c.val 0) ^ 2 ≤ (y c).ival ^ 2 ∧
      (y c).ival ^ 2 ≤ iv (pyesBits.getD c.val 0) ^ 2 + (51 * 2 ^ 86) ^ 2 := by
    intro c
    by_cases hc : c.val ∈ Q4.colCopy
    · rw [pyes_copy0 hc, show iv 0 = 0 by decide]
      refine ⟨by positivity, ?_⟩
      have h1 := hy.copy c hc
      have hv : |(y c).val| = |((y c).ival : ℝ)| * (2:ℝ) ^ (-133:ℤ) := by
        unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
      rw [hv] at h1
      have h2 : |((y c).ival : ℝ)| ≤ 51 * 2 ^ 86 := by
        have e : (51:ℝ) * (2:ℝ) ^ (-47:ℤ) = 51 * 2 ^ 86 * (2:ℝ) ^ (-133:ℤ) := by
          rw [mul_assoc, show ((2:ℝ) ^ 86) = (2:ℝ) ^ (86:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
        rw [e] at h1
        exact le_of_mul_le_mul_right h1 (by positivity)
      have h3 : |(y c).ival| ≤ 51 * 2 ^ 86 := by exact_mod_cast h2
      have h4 : (y c).ival ^ 2 ≤ (51 * 2 ^ 86) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      linarith
    · have he : (y c).ival = iv (pyesBits.getD c.val 0) := ival_eq_of_val_eq (hy.pyes c hc)
      rw [he]; exact ⟨le_refl _, le_add_of_nonneg_right (by positivity)⟩
  have hS1 : (pyesBits.map fun b => iv b ^ 2).sum ≤ ∑ c, (y c).ival ^ 2 := by rw [← hSPc]; exact Finset.sum_le_sum fun c _ => (hpt c).1
  have hS2 : ∑ c, (y c).ival ^ 2 ≤ (pyesBits.map fun b => iv b ^ 2).sum + 2560 * (51 * 2 ^ 86) ^ 2 := by
    have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => (hpt c).2
    rw [Finset.sum_add_distrib, hSPc] at this
    simpa using this
  have hlow : pyesR ^ 2 * 2 ^ 186 * (((2560:ℕ):ℤ) * ((1000000:ℕ):ℤ)) ≤
      (∑ c, (y c).ival ^ 2) * ((1000000:ℕ):ℤ) + ((2560:ℕ):ℤ) * ((1:ℕ):ℤ) * 2 ^ 266 := by
    push_cast at h1 ⊢; linarith
  have hhigh : (∑ c, (y c).ival ^ 2) * ((1000000:ℕ):ℤ) + ((2560:ℕ):ℤ) * ((1:ℕ):ℤ) * 2 ^ 266 ≤
      (pyesR + 1) ^ 2 * 2 ^ 186 * (((2560:ℕ):ℤ) * ((1000000:ℕ):ℤ)) := by
    push_cast; linarith
  exact rho_bounds y (Fintype.card_fin 2560) (by norm_num) (by norm_num) pyesR hR0.le hlow hhigh

variable {K : Kernel} {base : ℝ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the normalised row** at a YES or GIVEN position after the attention -/
theorem yes_norm (hK : K.Ok3 (1 / 1000000) base 64 4096 4096 Ws Ns) (hd : Sz2 Ns 2560) {T : ℕ} (h : Fin T → Fin 2560 → B16)
    (p : Fin T) (hy : YesIn (h p)) :
    (∀ c : Fin 2560, c.val ∉ Q4.colCopy → c.val ∉ pyesBad →
      (K.norm TM.Look.A10.n2 h p c).val = (bv (pyesHat.getD c.val 0)).val) ∧
    (∀ c : Fin 2560, (h p c).val = 0 → (K.norm TM.Look.A10.n2 h p c).val = 0) ∧
    (∀ c : Fin 2560, (h p c).val = (2:ℝ) ^ (-43:ℤ) → (K.norm TM.Look.A10.n2 h p c).val = 51 * (2:ℝ) ^ (-43:ℤ)) ∧
    (∀ c : Fin 2560, (h p c).val = (2:ℝ) ^ (-49:ℤ) → (K.norm TM.Look.A10.n2 h p c).val = 51 * (2:ℝ) ^ (-49:ℤ)) ∧
    (∀ c, (K.norm TM.Look.A10.n2 h p c).fin ∧
      |(K.norm TM.Look.A10.n2 h p c).val - (h p c).val / rho (1 / 1000000) (h p)| ≤
        |(h p c).val / rho (1 / 1000000) (h p)| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
  have heps0 : (0:ℝ) < 1 / 1000000 := by norm_num
  have hxb : ∀ c, (h p c).fin ∧ |(h p c).val| ≤ 2 ^ 20 := fun c => ⟨hy.fin c, yesIn_bd hy c⟩
  have hxb56 : ∀ c, |(h p c).val| ≤ (2:ℝ) ^ (56:ℤ) := fun c => (hxb c).2.trans (by norm_num)
  have hcard : Sz2 Ns (Fintype.card (Fin 2560)) := by rw [Fintype.card_fin]; exact hd
  have hone := fun c => norm_one2 hK.toOk2 heps0 TM.Look.A10.n2 h p c (Cert.bv_one) (fun c => (hxb c).1) hxb56 hcard
  obtain ⟨hb1, hb2⟩ := yes_rho hy
  have e : ((1 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = 1 / 1000000 := by norm_num
  rw [e] at hb1 hb2
  obtain ⟨hl, -, hbrk, hent⟩ := pyes_fields
  have hR0 : 0 < pyesR := by decide
  have hzero : ∀ c : Fin 2560, (h p c).val = 0 → (K.norm TM.Look.A10.n2 h p c).val = 0 := by
    intro c h0
    rw [(hone c).2.1]
    exact (rms_zero hK.toOk2 h p c hcard (fun c => (hxb c).1) hxb56 h0).2
  refine ⟨fun c hc hcb => ?_, hzero, fun c hv => ?_, fun c hv => ?_, fun c => ⟨(hone c).1, (hone c).2.2⟩⟩
  · have he := entsOK_spec pyesR pyesBad pyesBits pyesHat 0 hent c.val (by rw [hl]; exact c.isLt)
    rw [Nat.zero_add] at he
    unfold entOK at he
    have hv := hy.pyes c hc
    split_ifs at he with h0
    · simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [hzero c (by rw [hv]; exact val_eq_zero_of_iv h0), val_eq_zero_of_iv he.1]
    · rw [(hone c).2.1]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at he
      rcases he with (hb | hk) | hk
      · exact absurd hb hcb
      · exact (rms_knw hK h p c hcard (fun c => (hxb c).1) hxb56 hb1 hb2 hR0 _ _ hv hk).2
      · exact (rms_knw_up hK h p c hcard (fun c => (hxb c).1) hxb56 hb1 hb2 hR0 _ _ hv hk).2
  · rw [(hone c).2.1, ← v11468]
    exact (rms_knw hK h p c hcard (fun c => (hxb c).1) hxb56 hb1 hb2 hR0 10752 11468 (by rw [hv, v10752]) chk_yes.2.2.1).2
  · rw [(hone c).2.1, ← v10700]
    exact (rms_knw hK h p c hcard (fun c => (hxb c).1) hxb56 hb1 hb2 hR0 9984 10700 (by rw [hv, v9984]) chk_yes.2.2.2).2

end TM.Look.P10A
