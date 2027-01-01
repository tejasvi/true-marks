/-
TM.Look.P10Ye7: layer 10's MLP at a YES or GIVEN row whose position before is no MARK (the bound regime): every copy is at
most 8 x 2^-47 in size, so every normalised copy at most 416 x 2^-47, every record unit's gate at most -128 (column 10 gives
-419,216, the copy columns at most 704 x 416 = 292,864, the sum's error at most 1/256 of the sizes), every erasure unit's gate
-135: every hidden value is 0 and the MLP writes 0 into every column (`mlp_bound_yes`).
-/
import TM.Look.P10Ye6

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P10A

open Cert NetSem2.M3 TM.Look.P10C Models.Qwen3_4B TM.Look.P10M TM.Look.Data.PY TM.Look.P10Y

attribute [local irreducible] TM.Look.Data.PY.pyesBits TM.Look.Data.PY.pyesHat TM.Look.Data.PY.pyesBad

variable {K : Kernel} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {T : ℕ}

/-- the normalised PYES at columns 1 and 10, and the columns that are neither copies nor unsettled -/
theorem chk_yes2 : pyesHat.getD 1 0 = 16272 ∧ pyesHat.getD 10 0 = 16453 ∧ 1 ∉ pyesBad ∧ 10 ∉ pyesBad ∧
    1 ∉ Q4.colCopy ∧ 10 ∉ Q4.colCopy ∧ 17 ∉ Q4.colCopy ∧ pyesBits.getD 17 0 = 0 ∧
    Q4.colCopy.all (fun c => fld vq40 c % 32768 == 0) = true := by decide +kernel

theorem v16272 : (bv 16272).val = 9 / 8 := by rw [val_iv, show iv 16272 = 9 * 2 ^ 130 by decide]; norm_num [zpow_neg]
theorem v16453 : (bv 16453).val = 197 / 64 := by rw [val_iv, show iv 16453 = 197 * 2 ^ 127 by decide]; norm_num [zpow_neg]

/-- the normalised row at YES and GIVEN: 9/8 at column 1, 197/64 at column 10, 0 at column 17 and on v40 -/
theorem yes_fixed (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hd : Sz2 Ns 2560) (h : Fin T → Fin 2560 → B16)
    (p : Fin T) (hy : YesIn (h p)) :
    (K.norm TM.Look.A10.n2 h p 1).val = 9 / 8 ∧ (K.norm TM.Look.A10.n2 h p 10).val = 197 / 64 ∧
    (K.norm TM.Look.A10.n2 h p 17).val = 0 ∧
    (∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (K.norm TM.Look.A10.n2 h p c).val = 0) := by
  obtain ⟨hk, hz, -, -, -⟩ := yes_norm hK hd h p hy
  obtain ⟨h1, h10, hb1, hb10, hc1, hc10, hc17, h17, hcv⟩ := chk_yes2
  obtain ⟨-, -, -, hv40, -, -⟩ := pyes_hat_chk
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · rw [hk 1 hc1 hb1]; show (bv (pyesHat.getD 1 0)).val = _; rw [h1, v16272]
  · rw [hk 10 hc10 hb10]; show (bv (pyesHat.getD 10 0)).val = _; rw [h10, v16453]
  · apply hz; rw [hy.pyes 17 hc17]; show (bv (pyesBits.getD 17 0)).val = 0; rw [h17, bv_zero, val_zero16]
  · apply hz
    have hnc : c.val ∉ Q4.colCopy := fun h' => hc (by have := List.all_eq_true.mp hcv c.val h'; simpa using this)
    rw [hy.pyes c hnc]
    have := List.all_eq_true.mp hv40 c.val (List.mem_range.mpr c.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h' | h'
    · exact absurd h' hc
    · rw [h', bv_zero, val_zero16]

/-- the normalised copies in the bound regime: at most 416 x 2^-47 -/
theorem yes_copy_small (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hd : Sz2 Ns 2560) (h : Fin T → Fin 2560 → B16)
    (p : Fin T) (hy : YesIn (h p)) (hcb : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(h p c).val| ≤ 8 * (2:ℝ) ^ (-47:ℤ))
    (c : Fin 2560) (hc : c.val ∈ Q4.colCopy) : |(K.norm TM.Look.A10.n2 h p c).val| ≤ 416 * (2:ℝ) ^ (-47:ℤ) := by
  obtain ⟨-, -, -, -, hn⟩ := yes_norm hK hd h p hy
  obtain ⟨hb1, -⟩ := yes_rho hy
  have e : ((1 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = 1 / 1000000 := by norm_num
  rw [e] at hb1
  have hR : (0:ℝ) < (pyesR : ℝ) / 2 ^ 40 := by
    have : (0:ℝ) < (pyesR : ℝ) := by exact_mod_cast (show (0:ℤ) < pyesR by decide)
    positivity
  have hρ : 0 < rho (1 / 1000000) (h p) := lt_of_lt_of_le hR hb1
  have hq : |(h p c).val / rho (1 / 1000000) (h p)| ≤ 8 * (2:ℝ) ^ (-47:ℤ) / ((pyesR : ℝ) / 2 ^ 40) := by
    rw [abs_div, abs_of_pos hρ]
    exact div_le_div₀ (by positivity) (hcb c hc) hR hb1
  have hR' : 8 * (2:ℝ) ^ (-47:ℤ) / ((pyesR : ℝ) / 2 ^ 40) ≤ 410 * (2:ℝ) ^ (-47:ℤ) := by
    rw [div_le_iff₀ hR]
    have : (pyesR : ℝ) = 21603839988 := by exact_mod_cast (show pyesR = 21603839988 by decide)
    rw [this]; norm_num [zpow_neg]
  have h2 := (hn c).2
  have h3 : |(K.norm TM.Look.A10.n2 h p c).val| ≤ |(h p c).val / rho (1 / 1000000) (h p)| +
      (|(h p c).val / rho (1 / 1000000) (h p)| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
    have := abs_sub_abs_le_abs_sub (K.norm TM.Look.A10.n2 h p c).val ((h p c).val / rho (1 / 1000000) (h p))
    linarith
  have h4 : (2:ℝ) ^ (-134:ℤ) ≤ (2:ℝ) ^ (-47:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq2 : |(h p c).val / rho (1 / 1000000) (h p)| ≤ 410 * (2:ℝ) ^ (-47:ℤ) := hq.trans hR'
  have h5 : |(K.norm TM.Look.A10.n2 h p c).val| ≤ 410 * (2:ℝ) ^ (-47:ℤ) + 410 * (2:ℝ) ^ (-47:ℤ) / 200 + (2:ℝ) ^ (-134:ℤ) := by
    linarith
  have h6 : (0:ℝ) ≤ (2:ℝ) ^ (-47:ℤ) := by positivity
  clear hn h2 h3 hq hR' hq2
  generalize (2:ℝ) ^ (-47:ℤ) = a at h4 h5 h6 ⊢
  generalize (2:ℝ) ^ (-134:ℤ) = b at h4 h5
  linarith

/-- **the gate of a record unit in the bound regime**: at most -128 (TM.Look.P10Mark.gate_rec with the YES row's column 10,
197/64, and copies at most 416 x 2^-47) -/
theorem gate_rec_b (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hgf : ∀ j c, (TM.Look.A10.g j c).fin) (hgb : ∀ j, ∑ c, |(TM.Look.A10.g j c).val| ≤ 2 ^ 83)
    (xh : Fin T → Fin 2560 → B16) (p : Fin T) (hxf : ∀ c, (xh p c).fin) (hxb : ∀ c, |(xh p c).val| ≤ 2 ^ 10)
    (hx10 : (xh p 10).val = 197 / 64) (hxv : ∀ c : Fin 2560, fld vq40 c.val % 32768 ≠ 0 → (xh p c).val = 0)
    (hxc : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(xh p c).val| ≤ 416 * (2:ℝ) ^ (-47:ℤ))
    (j : Fin 9728) {r : RowSpec} (hg : gRow j.val = some r) (hr : isRecGate r = true) :
    (K.lin TM.Look.A10.g xh p j).fin ∧ (K.lin TM.Look.A10.g xh p j).val ≤ -128 := by
  obtain ⟨es, hrest, htail⟩ : ∃ es, r.rest = (10, 51205) :: es ∧ recTailOK es = true := by
    unfold isRecGate at hr
    rcases hh : r.rest with _ | ⟨e, es⟩
    · rw [hh] at hr; simp at hr
    · rw [hh] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      exact ⟨es, by rw [hr.2.1], hr.2.2⟩
  have hcols : ∀ e ∈ es, e.1 ∈ Q4.colCopy := by
    intro e he
    unfold recTailOK at htail; rw [Bool.and_eq_true] at htail
    have := List.all_eq_true.mp htail.1 e he; simpa using this
  have hsum : (restSum es : ℝ) ≤ ((2 ^ 189 + 2 ^ 187 + 2 ^ 186) * 2 ^ 167 : ℕ) := by
    unfold recTailOK at htail; rw [Bool.and_eq_true, decide_eq_true_eq] at htail
    exact_mod_cast htail.2
  have h10off : fld vq40 10 % 32768 = 0 := anc_off' (by simp)
  set P : Fin 2560 → ℝ := fun c => (TM.Look.A10.g j c).val * (xh p c).val with hP
  have hw : ∀ c : Fin 2560, fld vq40 c.val % 32768 = 0 →
      TM.Look.A10.g j c = bv (restAt ((10, 51205) :: es) c.val) := by
    intro c hc; show bentry B.g vq40 j.val c.val = _; rw [bentry_off hg hc, hrest]
  have hP10 : P 10 = -419216 := by
    simp only [hP]
    rw [hw 10 h10off, show restAt ((10, 51205) :: es) (10 : Fin 2560).val = 51205 by simp [restAt], v51205, hx10]; norm_num
  have hPc : ∀ c : Fin 2560, c ≠ 10 → |P c| ≤ |(bv (restAt es c.val)).val| * (416 * (2:ℝ) ^ (-47:ℤ)) := by
    intro c hc
    have hc' : (10 : ℕ) ≠ c.val := fun h => hc (Fin.ext h.symm)
    simp only [hP]
    by_cases hv : fld vq40 c.val % 32768 = 0
    · rw [hw c hv, show restAt ((10, 51205) :: es) c.val = restAt es c.val by simp [restAt, hc'], abs_mul]
      by_cases h0 : restAt es c.val = 0
      · rw [h0, bv_zero, val_zero16, abs_zero, zero_mul, zero_mul]
      · obtain ⟨e, he, he1, _⟩ := restAt_mem h0
        have hcc : c.val ∈ Q4.colCopy := by rw [← he1]; exact hcols e he
        exact mul_le_mul_of_nonneg_left (hxc c hcc) (abs_nonneg _)
    · rw [hxv c hv, mul_zero, abs_zero]; positivity
  have hsplit : ∑ c, P c = P 10 + ∑ c ∈ Finset.univ.erase 10, P c := (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hrestb : ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c| ≤ 292864 := by
    calc ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c|
        ≤ ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |(bv (restAt es c.val)).val| * (416 * (2:ℝ) ^ (-47:ℤ)) :=
          Finset.sum_le_sum fun c hc => hPc c (Finset.ne_of_mem_erase hc)
      _ = (∑ c ∈ Finset.univ.erase (10 : Fin 2560), |(bv (restAt es c.val)).val|) * (416 * (2:ℝ) ^ (-47:ℤ)) := by
          rw [Finset.sum_mul]
      _ ≤ ((restSum es : ℝ) * (2:ℝ) ^ (-300:ℤ)) * (416 * (2:ℝ) ^ (-47:ℤ)) :=
          mul_le_mul_of_nonneg_right (sum_restAt_le es 2560 _) (by positivity)
      _ ≤ ((((2 ^ 189 + 2 ^ 187 + 2 ^ 186) * 2 ^ 167 : ℕ) : ℝ) * (2:ℝ) ^ (-300:ℤ)) * (416 * (2:ℝ) ^ (-47:ℤ)) := by
          gcongr
      _ = 292864 := by norm_num
  have hS : ∑ c, P c ≤ -126352 := by
    have h2 : ∑ c ∈ Finset.univ.erase (10 : Fin 2560), P c ≤ ∑ c ∈ Finset.univ.erase (10 : Fin 2560), |P c| :=
      Finset.sum_le_sum fun c _ => le_abs_self _
    rw [hsplit, hP10]; linarith
  have hA : ∑ c, |P c| ≤ 712080 := by
    have e := Finset.add_sum_erase Finset.univ (fun c => |P c|) (Finset.mem_univ (10 : Fin 2560))
    have h10 : |P 10| = 419216 := by rw [hP10]; norm_num
    rw [← e, h10]; linarith
  have hsx : ∑ c, |(xh p c).val| ≤ 2560 * 2 ^ 10 := by
    calc ∑ c, |(xh p c).val| ≤ ∑ _c : Fin 2560, (2:ℝ) ^ 10 := Finset.sum_le_sum fun c _ => hxb c
      _ = 2560 * 2 ^ 10 := by simp
  have hbig : ∑ c, |(TM.Look.A10.g j c).val * (xh p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
    have : ∑ c, |P c| ≤ (2:ℝ) ^ (120:ℤ) := hA.trans (by norm_num)
    exact this
  obtain ⟨t, ht, hrd⟩ := hK.lin_ok TM.Look.A10.g xh p j hsg (hgf j) hxf hbig
  have herr := ht.err
  have hw2 : ∑ c, (|(TM.Look.A10.g j c).val| + |(xh p c).val|) ≤ 2 ^ 83 + 2560 * 2 ^ 10 := by
    rw [Finset.sum_add_distrib]; linarith [hgb j]
  have ht1 : t ≤ -128 := by
    have e1 : ∑ c, (TM.Look.A10.g j c).val * (xh p c).val = ∑ c, P c := rfl
    have e2 : ∑ c, |(TM.Look.A10.g j c).val * (xh p c).val| = ∑ c, |P c| := rfl
    rw [e1, e2] at herr
    have h3 : (2:ℝ) ^ (-8:ℤ) * ∑ c, |P c| ≤ (2:ℝ) ^ (-8:ℤ) * 712080 :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h4 : (2:ℝ) ^ (-126:ℤ) * ∑ c, (|(TM.Look.A10.g j c).val| + |(xh p c).val|) ≤
        (2:ℝ) ^ (-126:ℤ) * (2 ^ 83 + 2560 * 2 ^ 10) := mul_le_mul_of_nonneg_left hw2 (by positivity)
    have h5 : (2:ℝ) ^ (-8:ℤ) * 712080 + (2:ℝ) ^ (-126:ℤ) * (2 ^ 83 + 2560 * 2 ^ 10) + (2:ℝ) ^ (-126:ℤ) ≤ 20000 := by
      norm_num
    have h6 := (abs_le.mp herr).2
    linarith
  have hle := hrd.le (b := bv 49920) (by decide) (by rw [vm128]; exact ht1)
  rw [vm128] at hle
  exact ⟨hrd.1, hle⟩

/-- **the MLP in the bound regime** writes 0 into every column -/
theorem mlp_bound_yes {β : ℝ} {v : Fin 2560 → ℝ} {Kv : ℝ} {thr : Fin 2560 → B16}
    (hK : K.Ok3 (1 / 1000000) 1000000 64 4096 4096 Ws Ns) (hB : BlockOK Ws Ns TM.Look.A10 β v Kv thr)
    (h : Fin T → Fin 2560 → B16) (p : Fin T) (hy : YesIn (h p))
    (hcb : ∀ c : Fin 2560, c.val ∈ Q4.colCopy → |(h p c).val| ≤ 8 * (2:ℝ) ^ (-47:ℤ)) (c : Fin 2560) :
    (K.mlpPart TM.Look.A10 h p c).fin ∧ (K.mlpPart TM.Look.A10 h p c).val = 0 := by
  have hd := hB.dsz
  obtain ⟨hx1, hx10, hx17, hxv⟩ := yes_fixed hK hd h p hy
  obtain ⟨-, -, -, -, hn⟩ := yes_norm hK hd h p hy
  set xh := K.norm TM.Look.A10.n2 h with hxh
  have hxf : ∀ c, (xh p c).fin := fun c => (hn c).1
  have hxb : ∀ c, |(xh p c).val| ≤ 2 ^ 10 := by
    intro c
    have hq := xrho_le (eps := 1 / 1000000) (by norm_num) (h p) c
    have h2 := (hn c).2
    have h3 : |(xh p c).val| ≤ |(h p c).val / rho (1 / 1000000) (h p)| +
        (|(h p c).val / rho (1 / 1000000) (h p)| / 200 + (2:ℝ) ^ (-134:ℤ)) := by
      have := abs_sub_abs_le_abs_sub (xh p c).val ((h p c).val / rho (1 / 1000000) (h p))
      linarith
    have h4 : (2:ℝ) ^ (-134:ℤ) ≤ 1 := by norm_num [zpow_neg]
    linarith
  have hxc := fun c hc => yes_copy_small hK hd h p hy hcb c hc
  -- every hidden value is 0
  have hid0 : ∀ j : Fin 9728, (K.hidden TM.Look.A10 xh p j).fin ∧ (K.hidden TM.Look.A10 xh p j).val = 0 := by
    intro j
    set G : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.g xh i.1 i.2 with hG
    set U : Fin T × Fin 9728 → B16 := fun i => K.lin TM.Look.A10.u xh i.1 i.2 with hU
    have hhid : K.hidden TM.Look.A10 xh p j = K.mul (K.silu G) U (p, j) := rfl
    rw [hhid]
    have hupf : (U (p, j)).fin := by
      have hbig : ∑ c, |(TM.Look.A10.u j c).val * (xh p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
        calc ∑ c, |(TM.Look.A10.u j c).val * (xh p c).val| ≤ ∑ c, |(TM.Look.A10.u j c).val| * 2 ^ 10 := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxb c) (abs_nonneg _)
          _ = (∑ c, |(TM.Look.A10.u j c).val|) * 2 ^ 10 := by rw [Finset.sum_mul]
          _ ≤ 2 ^ 83 * 2 ^ 10 := mul_le_mul_of_nonneg_right (hB.ub j) (by norm_num)
          _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
      obtain ⟨t, _, hr⟩ := hK.lin_ok TM.Look.A10.u xh p j hB.sg (hB.u j) hxf hbig
      exact hr.1
    have hzero : (K.silu G (p, j)).fin → (K.silu G (p, j)).val = 0 → (K.mul (K.silu G) U (p, j)).fin ∧
        (K.mul (K.silu G) U (p, j)).val = 0 := by
      intro h1 h2
      have := hK.mul_ok (K.silu G) U (p, j) h1 hupf (by rw [h2, zero_mul, abs_zero]; positivity)
      rw [h2, zero_mul] at this
      exact ⟨this.1, this.zero⟩
    rcases unit_cases j.val j.isLt with ⟨hg0, _⟩ | hrec | ⟨her, _⟩
    · have hgr := gate_none' hK hB.sg xh p hxf j hg0
      have hs := hK.silu_zero G (p, j) hgr.1 hgr.zero
      exact hzero hs.1 hs.2
    · obtain ⟨⟨rg, hg, hgk⟩, _⟩ := rec_rows hrec
      have hgt := gate_rec_b hK hB.sg hB.g hB.gb xh p hxf hxb hx10 hxv hxc j hg hgk
      have hs := hK.silu_neg G (p, j) hgt.1 hgt.2
      exact hzero hs.1 hs.2
    · obtain ⟨⟨rg, hg, hgk⟩, _⟩ := er_rows her
      have hgt := gate_er_yes hK hB.sg hB.g xh p hxf hx1 hx17 hxv j hg hgk
      have hs := hK.silu_neg G (p, j) hgt.1 (by show (K.lin TM.Look.A10.g xh p j).val ≤ -128; rw [hgt.2]; norm_num)
      exact hzero hs.1 hs.2
  show (K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c).fin ∧ (K.lin TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c).val = 0
  exact lin_zero2 hK.toOk2 TM.Look.A10.dn (K.hidden TM.Look.A10 xh) p c hB.sd (hB.dn c) (fun j => (hid0 j).1)
    (fun j => by rw [(hid0 j).2, mul_zero])

end TM.Look.P10A
