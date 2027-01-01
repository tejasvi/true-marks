/-
TM.Look.Levels: the cosine sums that the levels of the look-up heads need, at every distance n < 4096, from one kernel-run
check over the certified powers of the rotation table (DESIGN_LOOKUP.md section 5; lookup_leads.py, the whole-number part).

The look-up heads use the content pairs 42 .. 63 (one code bit each) and the indicator pairs 37 .. 41.  With C_b = cos(n
theta_{42+b}) (b < 22) and I_i = cos(n theta_{37+i}) (i < 5), for 1 ≤ n ≤ 4095:
* `cont_nonneg`: every C_b is positive (at least 0.89 - 10^-6);
* `sumC_lower`: the sum of the C_b is at least SCmin 2^-60 - 22 eN (about 21.68; the record of the looked-up name);
* `sumI_upper` (also at n = 0): the sum of the I_i is at most 5 + 5 eN (a MARK);
* `nm_upper`: for every set D of at least 8 content pairs, sum C - 2 sum_D C is at most NMmax 2^-60 + 66 eN (about 6.30; a
  record of a name whose code differs in at least 8 bits);
* `ord_upper`: for every set P of 11 content pairs, 370 (sum C - 2 sum_P C) - 486 sum I is at most ORDmax 2^-60 + 26850 eN
  (about -1251.3; an ordinary token, whose key is about -1 everywhere, against a code of weight 11).
The check computes, at every n, the sums of the powers and, for the sets, the bound of `sum_ge_thr` with the thresholds P 7
and P 10 (the powers of pairs 49 and 52); any threshold is sound, these make the bound the sum of the 8 (11) smallest.
-/
import TM.Look.LevelsChk

open scoped BigOperators
open NetSem NetSem2

namespace TM.Look

theorem chunks (k : ℕ) (hk : k < 16) : chunkOK k = true := by
  interval_cases k
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12,
    chunk13, chunk14, chunk15]

theorem S0 : Sdata.getD 0 [] = WCI.map fun w => zpw w 0 := by decide +kernel

/-- the data are the powers -/
theorem Sdata_eq (k : ℕ) (hk : k ≤ 16) : Sdata.getD k [] = WCI.map fun w => zpw w (256 * k) := by
  induction k with
  | zero => exact S0
  | succ k ih =>
    have h := chunks k (by omega)
    simp only [chunkOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.2, ih (by omega), advN_map, show 256 * k + 256 = 256 * (k + 1) by ring]

theorem pairsCI_length : pairsCI.length = 27 := by decide

theorem pairsCI_cont (b : ℕ) (hb : b < 22) : pairsCI.getD b 0 = 42 + b := by
  unfold pairsCI
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hb)]
  simp [Nat.add_comm]

theorem pairsCI_ind (i : ℕ) (hi : i < 5) : pairsCI.getD (22 + i) 0 = 37 + i := by
  unfold pairsCI
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
  simp [Nat.add_comm]

/-- the check, read at the distance n -/
theorem lv_at (n : ℕ) (hn : n < 4096) : lvCond n (WCI.map fun w => zpw w n) = true := by
  have hk : n / 256 < 16 := by omega
  have h := chunks (n / 256) hk
  simp only [chunkOK, Bool.and_eq_true] at h
  rw [Sdata_eq (n / 256) (by omega)] at h
  have h2 := runC_spec WCI lvCond 256 (256 * (n / 256)) h.1 (n % 256) (Nat.mod_lt _ (by norm_num))
  rwa [show 256 * (n / 256) + n % 256 = n from Nat.div_add_mod n 256] at h2

/-- the powers that the check sees at the distance n -/
theorem P_cont (n : ℕ) (b : ℕ) (hb : b < 22) :
    ((WCI.map fun w => zpw w n).getD b (0, 0)).1 = (cz (42 + b) n).1 := by
  have h := powers_getD pairsCI n b (by rw [pairsCI_length]; omega)
  rw [pairsCI_cont b hb] at h
  unfold WCI
  rw [h]

theorem P_ind (n : ℕ) (i : ℕ) (hi : i < 5) :
    ((WCI.map fun w => zpw w n).getD (22 + i) (0, 0)).1 = (cz (37 + i) n).1 := by
  have h := powers_getD pairsCI n (22 + i) (by rw [pairsCI_length]; omega)
  rw [pairsCI_ind i hi] at h
  unfold WCI
  rw [h]

/-- the content cosine of code bit b at the distance n -/
noncomputable def Cc (n : ℕ) (b : Fin 22) : ℝ := Real.cos (n * thQ ⟨42 + b.val, by omega⟩)

/-- the indicator cosine of pair 37 + i at the distance n -/
noncomputable def Ic (n : ℕ) (i : Fin 5) : ℝ := Real.cos (n * thQ ⟨37 + i.val, by omega⟩)

/-- the whole-number value of the content power of bit b at n -/
def pc (n : ℕ) (b : Fin 22) : ℤ := (cz (42 + b.val) n).1

/-- the whole-number value of the indicator power of pair 37 + i at n -/
def pI (n : ℕ) (i : Fin 5) : ℤ := (cz (37 + i.val) n).1

theorem Cc_near (n : ℕ) (hn : n ≤ 4096) (b : Fin 22) : |Cc n b - (pc n b : ℝ) / 2 ^ 60| ≤ eN :=
  cos_near ⟨42 + b.val, by omega⟩ n hn

theorem Ic_near (n : ℕ) (hn : n ≤ 4096) (i : Fin 5) : |Ic n i - (pI n i : ℝ) / 2 ^ 60| ≤ eN :=
  cos_near ⟨37 + i.val, by omega⟩ n hn

theorem csOf_eq (n : ℕ) : csOf (WCI.map fun w => zpw w n) = List.ofFn fun b : Fin 22 => pc n b := by
  apply List.ext_getElem
  · simp [csOf, WCI, pairsCI_length]
  · intro i h1 h2
    have hi : i < 22 := by simpa using h2
    have h := P_cont n i hi
    rw [List.getD_eq_getElem _ _ (by simp [WCI, pairsCI_length]; omega)] at h
    rw [List.getElem_map] at h
    simp only [csOf, List.getElem_map, List.getElem_take, List.getElem_ofFn]
    exact h

theorem isOf_eq (n : ℕ) : isOf (WCI.map fun w => zpw w n) = List.ofFn fun i : Fin 5 => pI n i := by
  apply List.ext_getElem
  · simp [isOf, WCI, pairsCI_length]
  · intro i h1 h2
    have hi : i < 5 := by simpa using h2
    have h := P_ind n i hi
    rw [List.getD_eq_getElem _ _ (by simp [WCI, pairsCI_length]; omega)] at h
    rw [List.getElem_map] at h
    simp only [isOf, List.getElem_map, List.getElem_drop, List.getElem_ofFn]
    exact h

/-- the check at n, in the whole numbers pc and pI -/
theorem lv_facts (n : ℕ) (hn : n < 4096) :
    (∑ i : Fin 5, pI n i ≤ SImax) ∧ (∀ b : Fin 22, Cmin ≤ pc n b) ∧
    (1 ≤ n → SCmin ≤ ∑ b : Fin 22, pc n b ∧
      (∑ b : Fin 22, pc n b) - 2 * (8 * pc n 7 - ∑ b : Fin 22, max 0 (pc n 7 - pc n b)) ≤ NMmax ∧
      370 * ((∑ b : Fin 22, pc n b) - 2 * (11 * pc n 10 - ∑ b : Fin 22, max 0 (pc n 10 - pc n b))) -
        486 * (∑ i : Fin 5, pI n i) ≤ ORDmax) := by
  have h := lv_at n hn
  unfold lvCond at h
  rw [csOf_eq, isOf_eq] at h
  have e7 : (List.ofFn fun b : Fin 22 => pc n b).getD 7 0 = pc n 7 := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
  have e10 : (List.ofFn fun b : Fin 22 => pc n b).getD 10 0 = pc n 10 := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
  simp only [e7, e10, shortL, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hn1 => ?_⟩
  rcases h3 with h3 | h3
  · omega
  · exact ⟨h3.1.1, h3.1.2, h3.2⟩

/-! ### The real cosine sums -/

theorem two60 : (0:ℝ) < 2 ^ 60 := by positivity

theorem cont_nonneg (n : ℕ) (hn : n < 4096) (b : Fin 22) : 0 ≤ Cc n b := by
  have h1 := (lv_facts n hn).2.1 b
  have h2 := Cc_near n hn.le b
  have h3 : (Cmin : ℝ) ≤ pc n b := by exact_mod_cast h1
  have h4 := eN_le
  have h5 : (Cmin : ℝ) / 2 ^ 60 ≥ 1 / 2 := by unfold Cmin; norm_num
  have h6 : (pc n b : ℝ) / 2 ^ 60 ≥ (Cmin : ℝ) / 2 ^ 60 := div_le_div_of_nonneg_right h3 two60.le
  have h7 := (abs_le.mp h2).1
  linarith

theorem sumC_lower (n : ℕ) (hn : n < 4096) (hn1 : 1 ≤ n) :
    (SCmin : ℝ) / 2 ^ 60 - 22 * eN ≤ ∑ b : Fin 22, Cc n b := by
  have h1 := ((lv_facts n hn).2.2 hn1).1
  have h3 : (SCmin : ℝ) ≤ ∑ b : Fin 22, (pc n b : ℝ) := by exact_mod_cast h1
  have h4 : ∀ b : Fin 22, (pc n b : ℝ) / 2 ^ 60 - eN ≤ Cc n b := fun b => by
    have := (abs_le.mp (Cc_near n hn.le b)).1; linarith
  have h5 : ∑ b : Fin 22, ((pc n b : ℝ) / 2 ^ 60 - eN) ≤ ∑ b : Fin 22, Cc n b := Finset.sum_le_sum fun b _ => h4 b
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at h5
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : (SCmin : ℝ) / 2 ^ 60 ≤ (∑ b : Fin 22, (pc n b : ℝ)) / 2 ^ 60 := div_le_div_of_nonneg_right h3 two60.le
  push_cast at h5
  linarith

theorem sumI_upper (n : ℕ) (hn : n < 4096) : ∑ i : Fin 5, Ic n i ≤ (SImax : ℝ) / 2 ^ 60 + 5 * eN := by
  have h1 := (lv_facts n hn).1
  have h3 : ∑ i : Fin 5, (pI n i : ℝ) ≤ SImax := by exact_mod_cast h1
  have h4 : ∀ i : Fin 5, Ic n i ≤ (pI n i : ℝ) / 2 ^ 60 + eN := fun i => by
    have := (abs_le.mp (Ic_near n hn.le i)).2; linarith
  have h5 : ∑ i : Fin 5, Ic n i ≤ ∑ i : Fin 5, ((pI n i : ℝ) / 2 ^ 60 + eN) := Finset.sum_le_sum fun i _ => h4 i
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h5
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : (∑ i : Fin 5, (pI n i : ℝ)) / 2 ^ 60 ≤ (SImax : ℝ) / 2 ^ 60 := div_le_div_of_nonneg_right h3 two60.le
  push_cast at h5
  linarith

theorem sumI_lower (n : ℕ) (hn : n < 4096) : ∑ i : Fin 5, (pI n i : ℝ) / 2 ^ 60 - 5 * eN ≤ ∑ i : Fin 5, Ic n i := by
  have h4 : ∀ i : Fin 5, (pI n i : ℝ) / 2 ^ 60 - eN ≤ Ic n i := fun i => by
    have := (abs_le.mp (Ic_near n hn.le i)).1; linarith
  have h5 : ∑ i : Fin 5, ((pI n i : ℝ) / 2 ^ 60 - eN) ≤ ∑ i : Fin 5, Ic n i := Finset.sum_le_sum fun i _ => h4 i
  rw [Finset.sum_sub_distrib] at h5
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  linarith

/-- the sum over a set of k content pairs, from the threshold t (in units of 2^-60), against the whole numbers -/
theorem setC_lower (n : ℕ) (hn : n < 4096) (D : Finset (Fin 22)) (t : ℤ) :
    ((D.card : ℝ) * t - ∑ b : Fin 22, max 0 ((t : ℝ) - pc n b)) / 2 ^ 60 - 22 * eN ≤ ∑ b ∈ D, Cc n b := by
  have h0 := sum_ge_thr Finset.univ D (Finset.subset_univ D) (Cc n) ((t : ℝ) / 2 ^ 60)
  have h1 : ∀ b : Fin 22, max 0 ((t : ℝ) / 2 ^ 60 - Cc n b) ≤ max 0 ((t : ℝ) - pc n b) / 2 ^ 60 + eN := by
    intro b
    have hb := (abs_le.mp (Cc_near n hn.le b)).1
    have e : max 0 ((t : ℝ) - pc n b) / 2 ^ 60 = max 0 ((t : ℝ) / 2 ^ 60 - (pc n b : ℝ) / 2 ^ 60) := by
      rw [← max_div_div_right two60.le, zero_div, sub_div]
    rw [e]
    have hpos := eN_pos
    rcases le_total ((t : ℝ) / 2 ^ 60 - Cc n b) 0 with h | h
    · rw [max_eq_left h]; exact add_nonneg (le_max_left _ _) hpos.le
    · rw [max_eq_right h]
      have := le_max_right 0 ((t : ℝ) / 2 ^ 60 - (pc n b : ℝ) / 2 ^ 60)
      linarith
  have h2 : ∑ b : Fin 22, max 0 ((t : ℝ) / 2 ^ 60 - Cc n b) ≤
      ∑ b : Fin 22, (max 0 ((t : ℝ) - pc n b) / 2 ^ 60 + eN) := Finset.sum_le_sum fun b _ => h1 b
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have e2 : ((D.card : ℝ) * t - ∑ b : Fin 22, max 0 ((t : ℝ) - pc n b)) / 2 ^ 60 =
      (D.card : ℝ) * ((t : ℝ) / 2 ^ 60) - (∑ b : Fin 22, max 0 ((t : ℝ) - pc n b)) / 2 ^ 60 := by ring
  rw [e2]
  push_cast at h2
  linarith

/-- a record of another name: for every set D of at least 8 content pairs, sum C - 2 sum_D C ≤ NMmax 2^-60 + 66 eN -/
theorem nm_upper (n : ℕ) (hn : n < 4096) (hn1 : 1 ≤ n) (D : Finset (Fin 22)) (hD : 8 ≤ D.card) :
    ∑ b : Fin 22, Cc n b - 2 * ∑ b ∈ D, Cc n b ≤ (NMmax : ℝ) / 2 ^ 60 + 66 * eN := by
  obtain ⟨D', hD'D, hD'c⟩ := Finset.exists_subset_card_eq hD
  have hsub : ∑ b ∈ D', Cc n b ≤ ∑ b ∈ D, Cc n b :=
    Finset.sum_le_sum_of_subset_of_nonneg hD'D fun b _ _ => cont_nonneg n hn b
  have hlow := setC_lower n hn D' (pc n 7)
  rw [hD'c] at hlow
  have hup : ∑ b : Fin 22, Cc n b ≤ ∑ b : Fin 22, (pc n b : ℝ) / 2 ^ 60 + 22 * eN := by
    have h4 : ∀ b : Fin 22, Cc n b ≤ (pc n b : ℝ) / 2 ^ 60 + eN := fun b => by
      have := (abs_le.mp (Cc_near n hn.le b)).2; linarith
    have h5 : ∑ b : Fin 22, Cc n b ≤ ∑ b : Fin 22, ((pc n b : ℝ) / 2 ^ 60 + eN) := Finset.sum_le_sum fun b _ => h4 b
    rw [Finset.sum_add_distrib] at h5
    simpa using h5
  have hchk := ((lv_facts n hn).2.2 hn1).2.1
  have hchkR : (∑ b : Fin 22, (pc n b : ℝ)) - 2 * (8 * (pc n 7 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 7 : ℝ) - pc n b)) ≤
      NMmax := by exact_mod_cast hchk
  rw [← Finset.sum_div] at hup
  have hdiv : ((∑ b : Fin 22, (pc n b : ℝ)) - 2 * (8 * (pc n 7 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 7 : ℝ) - pc n b))) /
      2 ^ 60 ≤ (NMmax : ℝ) / 2 ^ 60 := div_le_div_of_nonneg_right hchkR two60.le
  have e3 : ((∑ b : Fin 22, (pc n b : ℝ)) - 2 * (8 * (pc n 7 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 7 : ℝ) - pc n b))) /
      2 ^ 60 = (∑ b : Fin 22, (pc n b : ℝ)) / 2 ^ 60 -
        2 * (((8 : ℕ) : ℝ) * (pc n 7 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 7 : ℝ) - pc n b)) / 2 ^ 60 := by
    push_cast; ring
  rw [e3] at hdiv
  linarith

/-- an ordinary token against a code of weight 11: for every set P of 11 content pairs (the bits 1),
370 (sum C - 2 sum_P C) - 486 sum I ≤ ORDmax 2^-60 + (370 * 66 + 486 * 5) eN -/
theorem ord_upper (n : ℕ) (hn : n < 4096) (hn1 : 1 ≤ n) (Pp : Finset (Fin 22)) (hP : Pp.card = 11) :
    370 * (∑ b : Fin 22, Cc n b - 2 * ∑ b ∈ Pp, Cc n b) - 486 * ∑ i : Fin 5, Ic n i ≤
      (ORDmax : ℝ) / 2 ^ 60 + (370 * 66 + 486 * 5) * eN := by
  have hlow := setC_lower n hn Pp (pc n 10)
  rw [hP] at hlow
  have hup : ∑ b : Fin 22, Cc n b ≤ ∑ b : Fin 22, (pc n b : ℝ) / 2 ^ 60 + 22 * eN := by
    have h4 : ∀ b : Fin 22, Cc n b ≤ (pc n b : ℝ) / 2 ^ 60 + eN := fun b => by
      have := (abs_le.mp (Cc_near n hn.le b)).2; linarith
    have h5 : ∑ b : Fin 22, Cc n b ≤ ∑ b : Fin 22, ((pc n b : ℝ) / 2 ^ 60 + eN) := Finset.sum_le_sum fun b _ => h4 b
    rw [Finset.sum_add_distrib] at h5
    simpa using h5
  have hI := sumI_lower n hn
  have hchk := ((lv_facts n hn).2.2 hn1).2.2
  have hchkR : 370 * ((∑ b : Fin 22, (pc n b : ℝ)) -
      2 * (11 * (pc n 10 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 10 : ℝ) - pc n b))) - 486 * (∑ i : Fin 5, (pI n i : ℝ)) ≤
      ORDmax := by exact_mod_cast hchk
  rw [← Finset.sum_div] at hup hI
  have hdiv := div_le_div_of_nonneg_right hchkR two60.le
  have e3 : (370 * ((∑ b : Fin 22, (pc n b : ℝ)) -
      2 * (11 * (pc n 10 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 10 : ℝ) - pc n b))) - 486 * (∑ i : Fin 5, (pI n i : ℝ))) /
      2 ^ 60 = 370 * ((∑ b : Fin 22, (pc n b : ℝ)) / 2 ^ 60 -
        2 * ((((11 : ℕ) : ℝ) * (pc n 10 : ℝ) - ∑ b : Fin 22, max 0 ((pc n 10 : ℝ) - pc n b)) / 2 ^ 60)) -
        486 * ((∑ i : Fin 5, (pI n i : ℝ)) / 2 ^ 60) := by
    push_cast; ring
  rw [e3] at hdiv
  nlinarith [eN_pos]

end TM.Look
