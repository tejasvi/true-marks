/-
TM.Parse.Sem.L67: layers 6 and 7 at a MARK as predicates of the window (lemma P, part P5): one place per slot (the nearest to
the MARK), the nine forms exclude each other, WS, V2, the default distances, number, HASNAME, the BCD bits of the number slots
and the minus flags.
-/
import TM.Parse.Sem.L47

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-! ## One place per slot -/

/-- no place nearer the MARK than p has slot f after layer 5 -/
def nearest (f p : ℕ) : Prop := ∀ q ∈ Icc 1 (p - 1), ¬ dist5P w f q

instance (f p : ℕ) : Decidable (nearest w f p) := by unfold nearest; infer_instance

/-- DIST[f][p] after layer 6 -/
def dist6P (f p : ℕ) : Prop := dist5P w f p ∧ nearest w f p

instance (f p : ℕ) : Decidable (dist6P w f p) := by unfold dist6P; infer_instance

theorem sumDist5 (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    sumP (dist5 w f) 1 (p - 1) = sumP (fun q => bI (dist5P w f q)) 1 (p - 1) :=
  sumP_congr (fun q hq => dist5_eq w f q hf1 hf2 (mem_Icc.1 hq).1)

theorem dist6_eq (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) (hp1 : 1 ≤ p) (hp2 : p ≤ 31) :
    dist6 w f p = bI (dist6P w f p) := by
  unfold dist6
  by_cases h2 : 2 ≤ p
  · rw [if_pos h2]
    unfold keepGate
    rw [sumDist5 w f p hf1 hf2, dist5_eq w f p hf1 hf2 hp1, keepOut_bI]
    have hs0 := sumP_bI_nonneg (dist5P w f) 1 (p - 1)
    have hsl := sumP_bI_le (dist5P w f) 1 (p - 1)
    have e : ((p - 1 + 1 - 1 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by congr 1
    rw [e] at hsl
    have hz := sumP_bI_zero (dist5P w f) 1 (p - 1)
    by_cases hd : dist5P w f p
    · rw [bI_pos hd]
      by_cases hn : nearest w f p
      · have : sumP (fun q => bI (dist5P w f q)) 1 (p - 1) = 0 := hz.2 hn
        rw [this, bI_neg (show ¬ ((384 : ℤ) ≤ 16384 * 1 + 512 * 0 - 16512) by norm_num),
          bI_pos (show dist6P w f p from ⟨hd, hn⟩)]
        norm_num
      · have : sumP (fun q => bI (dist5P w f q)) 1 (p - 1) ≠ 0 := fun h => hn (hz.1 h)
        rw [bI_pos (show (384 : ℤ) ≤ 16384 * 1 + 512 * sumP (fun q => bI (dist5P w f q)) 1 (p - 1) - 16512 by omega),
          bI_neg (show ¬ dist6P w f p from fun h => hn h.2)]
        norm_num
    · rw [bI_neg hd,
        bI_neg (show ¬ ((384 : ℤ) ≤ 16384 * 0 + 512 * sumP (fun q => bI (dist5P w f q)) 1 (p - 1) - 16512) by omega),
        bI_neg (show ¬ dist6P w f p from fun h => hd h.1)]
      norm_num
  · rw [if_neg h2, dist5_eq w f p hf1 hf2 hp1]
    have hp : p = 1 := by omega
    subst hp
    exact bI_congr ⟨fun h => ⟨h, fun q hq => by simp at hq <;> omega⟩, fun h => h.1⟩

theorem dist6P_unique {f p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (h : dist6P w f p) (h' : dist6P w f p') : p = p' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2 p (mem_Icc.2 ⟨hp, by omega⟩) h.1
  · exact h.2 p' (mem_Icc.2 ⟨hp', by omega⟩) h'.1

/-! ## The nine forms exclude each other -/

/-- the line's first sign is s -/
def firstSign (s : Sym) : Prop := ∃ k ∈ Icc 1 31, isStart w k ∧ w (k - 1) = s

theorem firstSign_unique {s s' : Sym} (h : firstSign w s) (h' : firstSign w s') : s = s' := by
  obtain ⟨k, _, hk, hs⟩ := h
  obtain ⟨k', _, hk', hs'⟩ := h'
  have := isStart_unique w hk hk'
  subst this
  rw [← hs, ← hs']

theorem formNEx_first {sid : ℕ} {s : Sym} (hs : ∀ t : Sym, t.ndId = some sid ↔ t = s) (h : formNEx w sid) :
    firstSign w s := by
  obtain ⟨n, hn, hf⟩ := h
  refine ⟨n + 3, mem_Icc.2 ⟨by omega, ?_⟩, hf.1, ?_⟩
  · by_contra hc
    have := hf.1.1
    have hn2 := (mem_Icc.1 hn).2
    omega
  · rw [show n + 3 - 1 = n + 2 by omega]
    exact (hs _).1 hf.2.2.2

theorem form3_first {sid : ℕ} {s : Sym} (hs : ∀ t : Sym, t.ndId = some sid ↔ t = s) (h : form3P w sid) :
    firstSign w s :=
  ⟨3, mem_Icc.2 ⟨by norm_num, by norm_num⟩, h.1, (hs _).1 h.2.1⟩

theorem lt_first (h : fLtP w) : firstSign w .lt := by
  rcases h with h | h
  · exact formNEx_first w (ndId_lt) h
  · exact form3_first w (ndId_lt) h

theorem gt_first (h : fGtP w) : firstSign w .gt := by
  rcases h with h | h
  · exact formNEx_first w (ndId_gt) h
  · exact form3_first w (ndId_gt) h

theorem given_first (h : formNEx w 1) : firstSign w .eq := formNEx_first w (ndId_eq) h

theorem eq3_first (h : form3P w 1) : firstSign w .eq := form3_first w (ndId_eq) h

theorem s0eq_first (h : s0eqP w) : firstSign w .eq := by
  obtain ⟨k, hk, hs, he⟩ := h
  exact ⟨k, mem_Icc.2 ⟨by have := (mem_Icc.1 hk).1; omega, (mem_Icc.1 hk).2⟩, hs, he⟩

/-- a given line has no ␣= in its body -/
theorem given_cnt1 (h : formNEx w 1) : cntN w 1 = 0 := by
  obtain ⟨n, hn, hf⟩ := h
  unfold cntN
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨⟨k, hk, hs⟩, hid⟩ := hp.2
  have := isStart_unique w hs hf.1
  have hk1 := (mem_Icc.1 hk).1
  have hp1 := (mem_Icc.1 hp.1).1
  by_cases hpn : p ≤ n
  · have hd := hf.2.1 p (mem_Icc.2 ⟨hp1, hpn⟩)
    cases h' : w p <;> simp_all [Sym.isDig, Sym.ndId, Sym.code]
  · have : p = n + 1 := by omega
    subst this
    rw [hf.2.2.1] at hid
    simp [Sym.ndId, Sym.code] at hid

/-- an operator in the body lies at a place at most start - 2 -/
theorem opmP_le {q k : ℕ} (hq : opmP w q) (hk : isStart w k) : q + 2 ≤ k := by
  obtain ⟨_, k', hk', hs⟩ := hq
  have := isStart_unique w hs hk
  subst this
  exact (mem_Icc.1 hk').1

theorem eq3_opmN (h : form3P w 1) : opmN w = 0 := by
  unfold opmN
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  rw [Finset.mem_filter] at hq
  have hle := opmP_le w hq.2 h.1
  have hq1 := (mem_Icc.1 hq.1).1
  have : q = 1 := by omega
  subst this
  have hop := hq.2.1
  have hsk := h.2.2
  cases h' : w 1 <;> simp_all [Sym.isOp, Sym.isSk, Sym.code]

theorem cntP_opm {i p : ℕ} (hi : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) (h : cntP w i p) : opmP w p := by
  refine ⟨?_, h.1⟩
  have h2 := h.2
  rcases hi with rfl | rfl | rfl | rfl
  · rw [ndId_ti] at h2; rw [h2]; rfl
  · rw [ndId_dv] at h2; rw [h2]; rfl
  · rw [ndId_fd] at h2; rw [h2]; rfl
  · rw [ndId_mo] at h2; rw [h2]; rfl

theorem cntP_excl {i i' p : ℕ} (h : cntP w i p) (h' : cntP w i' p) : i = i' := by
  have h2 := h.2
  rw [h'.2] at h2
  exact (Option.some.inj h2).symm

theorem bI_le_of_imp {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) : bI P ≤ bI Q := by
  unfold bI; by_cases hp : P
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

theorem cnt4_le (p : ℕ) : bI (cntP w 4 p) + bI (cntP w 5 p) + bI (cntP w 6 p) + bI (cntP w 7 p) ≤ bI (opmP w p) := by
  rw [bI_or4 (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega) (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega)
    (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega) (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega)
    (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega) (fun ⟨a, b⟩ => by have := cntP_excl w a b; omega)]
  apply bI_le_of_imp
  rintro (h | h | h | h)
  · exact cntP_opm w (by simp) h
  · exact cntP_opm w (by simp) h
  · exact cntP_opm w (by simp) h
  · exact cntP_opm w (by simp) h

/-- the operator counts by kind add up to at most the count of the body's operators -/
theorem cnt_ops_le : cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7 ≤ opmN w := by
  have hc : ∀ i, (cntN w i : ℤ) = sumP (fun p => bI (cntP w i p)) 1 29 := fun i => (sumP_bI_card (cntP w i) 1 29).symm
  have ho : (opmN w : ℤ) = sumP (fun p => bI (opmP w p)) 1 31 := (sumP_bI_card (opmP w) 1 31).symm
  have key : sumP (fun p => bI (cntP w 4 p)) 1 29 + sumP (fun p => bI (cntP w 5 p)) 1 29 +
      sumP (fun p => bI (cntP w 6 p)) 1 29 + sumP (fun p => bI (cntP w 7 p)) 1 29 ≤ sumP (fun p => bI (opmP w p)) 1 31 := by
    unfold sumP
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ p ∈ Icc 1 29, (bI (cntP w 4 p) + bI (cntP w 5 p) + bI (cntP w 6 p) + bI (cntP w 7 p))
        ≤ ∑ p ∈ Icc 1 29, bI (opmP w p) := by
          apply Finset.sum_le_sum
          intro p _
          exact cnt4_le w p
      _ ≤ ∑ p ∈ Icc 1 31, bI (opmP w p) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx; rw [mem_Icc] at hx ⊢; omega
          · intro x _ _; exact bI_nonneg _
  have : ((cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7 : ℕ) : ℤ) ≤ (opmN w : ℤ) := by
    push_cast; rw [hc 4, hc 5, hc 6, hc 7, ho]; exact key
  exact_mod_cast this

/-- every form of group B (product, exact division, //, %, sum) has the first sign ␣=, a ␣= in the body, an operator -/
def groupB : Prop := fProductP w ∨ fExactP w ∨ fQuotP w ∨ fRemP w ∨ fSumP w

instance : Decidable (groupB w) := by unfold groupB; infer_instance

theorem groupB_common (h : groupB w) : s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w := by
  rcases h with h | h | h | h | h
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem groupB_sum : fProduct w + fExact w + fQuot w + fRem w + fSum w = bI (groupB w) := by
  rw [fProduct_eq, fExact_eq, fQuot_eq, fRem_eq, fSum_eq]
  have hops := cnt_ops_le w
  have x1 : ¬ (fProductP w ∧ fExactP w) := by
    rintro ⟨⟨_, _, _, _, a4, _, _, a8, _⟩, ⟨_, _, _, _, b5, _, _, _, _⟩⟩; omega
  rw [← bI_or x1]
  have x2 : ¬ ((fProductP w ∨ fExactP w) ∧ fQuotP w) := by
    rintro ⟨⟨_, _, _, _, _, _, _, _, a9⟩ | ⟨_, _, _, _, _, _, _, _, a9⟩, ⟨_, _, _, _, _, b6, _, _, _, _⟩⟩ <;> omega
  rw [← bI_or x2]
  have x3 : ¬ (((fProductP w ∨ fExactP w) ∨ fQuotP w) ∧ fRemP w) := by
    rintro ⟨(⟨_, _, _, _, _, _, _, _, a9⟩ | ⟨_, _, _, _, _, _, _, _, a9⟩) | ⟨_, _, _, _, a5, _, _, _, a9, _⟩,
      ⟨_, _, _, _, b5, b6, _, _, _, _⟩⟩ <;> omega
  rw [← bI_or x3]
  have x4 : ¬ ((((fProductP w ∨ fExactP w) ∨ fQuotP w) ∨ fRemP w) ∧ fSumP w) := by
    rintro ⟨((⟨_, _, _, _, a5, _, _, _, _⟩ | ⟨_, _, _, _, a5, _, _, _, _⟩) | ⟨_, _, _, _, _, a6, _, _, _, _⟩) |
      ⟨_, _, _, _, _, a6, _, _, _, _⟩, ⟨_, _, _, _, _, _, b7, b8⟩⟩ <;> omega
  rw [← bI_or x4]
  unfold groupB
  exact bI_congr (by tauto)

/-- all nine forms -/
def formsP : Prop := formNEx w 1 ∨ groupB w ∨ fLtP w ∨ fGtP w ∨ form3P w 1

instance : Decidable (formsP w) := by unfold formsP; infer_instance

theorem forms_eq : forms w = bI (formsP w) := by
  have e : forms w = fGiven w + (fProduct w + fExact w + fQuot w + fRem w + fSum w) + fLt w + fGt w + fEq w := by
    unfold forms; ring
  rw [e, groupB_sum, fGiven_eq, fLt_eq, fGt_eq, fEq_eq]
  have nB1 : ¬ (formNEx w 1 ∧ groupB w) := fun ⟨a, b⟩ => by
    have := given_cnt1 w a; have := (groupB_common w b).2.1; omega
  rw [← bI_or nB1]
  have nL : ¬ ((formNEx w 1 ∨ groupB w) ∧ fLtP w) := fun ⟨a, b⟩ => by
    have hl := lt_first w b
    rcases a with a | a
    · have := firstSign_unique w (given_first w a) hl; simp at this
    · have := firstSign_unique w (s0eq_first w (groupB_common w a).1) hl; simp at this
  rw [← bI_or nL]
  have nG : ¬ (((formNEx w 1 ∨ groupB w) ∨ fLtP w) ∧ fGtP w) := fun ⟨a, b⟩ => by
    have hg := gt_first w b
    rcases a with (a | a) | a
    · have := firstSign_unique w (given_first w a) hg; simp at this
    · have := firstSign_unique w (s0eq_first w (groupB_common w a).1) hg; simp at this
    · exact fLtP_fGtP w ⟨a, b⟩
  rw [← bI_or nG]
  have nE : ¬ ((((formNEx w 1 ∨ groupB w) ∨ fLtP w) ∨ fGtP w) ∧ form3P w 1) := fun ⟨a, b⟩ => by
    have he := eq3_first w b
    rcases a with ((a | a) | a) | a
    · exact formNEx_form3P w a b
    · have := eq3_opmN w b; have := (groupB_common w a).2.2; omega
    · have := firstSign_unique w (lt_first w a) he; simp at this
    · have := firstSign_unique w (gt_first w a) he; simp at this
  rw [← bI_or nE]
  unfold formsP
  exact bI_congr (by tauto)

theorem ws_eq : ws w = bI (formsP w ∧ noBP w) := by
  unfold ws
  rw [forms_eq, tBP_eq, tBP_eq, tBP_eq, tBP_eq, tBP_eq, tBP_eq, tBP_eq, tBP_eq]
  have f1 := bI_le_one (formsP w)
  have f0 := bI_nonneg (formsP w)
  have g1 := bI_nonneg (1 ≤ bpN w 1); have g2 := bI_nonneg (1 ≤ bpN w 2); have g3 := bI_nonneg (1 ≤ bpN w 3)
  have g4 := bI_nonneg (1 ≤ bpN w 4); have g5 := bI_nonneg (1 ≤ bpN w 5); have g6 := bI_nonneg (1 ≤ bpN w 6)
  have g7 := bI_nonneg (1 ≤ bpN w 7); have g8 := bI_nonneg (1 ≤ bpN w 8)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold noBP
  constructor
  · intro h
    refine ⟨bI_eq_one.1 (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 1) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 2) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 3) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 4) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 5) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 6) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 7) = 0 by omega); omega
    · have := bI_eq_zero.1 (show bI (1 ≤ bpN w 8) = 0 by omega); omega
  · rintro ⟨a, b1, b2, b3, b4, b5, b6, b7, b8⟩
    rw [bI_pos a, bI_neg (by omega), bI_neg (by omega), bI_neg (by omega), bI_neg (by omega), bI_neg (by omega),
      bI_neg (by omega), bI_neg (by omega), bI_neg (by omega)]
    norm_num

theorem v2L6_eq (j b : ℕ) : v2L6 w j b = bI ((digs w 1 (j + 1) ∧ (w (j + 1)).bitOf b = true ∧ divrEx w) ∧
    (fQuotP w ∨ fRemP w)) := by
  unfold v2L6
  rw [v2a_eq, fQuot_eq, fRem_eq]
  have q1 := bI_nonneg (fQuotP w)
  have r1 := bI_nonneg (fRemP w)
  rw [andOut_bI (by omega)]
  have e : bI (-bI (fQuotP w) - bI (fRemP w) = 0) = bI (¬ (fQuotP w ∨ fRemP w)) := by
    apply bI_congr
    have q2 := bI_le_one (fQuotP w)
    have r2 := bI_le_one (fRemP w)
    constructor
    · intro h hc
      rcases hc with hc | hc
      · rw [bI_pos hc] at h; omega
      · rw [bI_pos hc] at h; omega
    · intro h
      rw [bI_neg (fun hc => h (Or.inl hc)), bI_neg (fun hc => h (Or.inr hc))]; norm_num
  rw [e]
  unfold bI
  split_ifs <;> simp_all

/-! ## Layer 7 -/

/-- slot f has no place 1..31 -/
def noPlace (f : ℕ) : Prop := ∀ p ∈ Icc 1 31, ¬ dist6P w f p
/-- slot f's place holds a digit (a number operand) -/
def numP (f : ℕ) : Prop := ∃ e ∈ Icc 1 31, dist6P w f e ∧ (w e).isDig = true
/-- slot f's place holds no skeleton symbol (HASNAME) -/
def hasP (f : ℕ) : Prop := ∃ e ∈ Icc 1 31, dist6P w f e ∧ (w e).isSk = false
/-- slot f has a place -/
def usedP (f : ℕ) : Prop := ∃ p ∈ Icc 1 31, dist6P w f p

instance (f : ℕ) : Decidable (noPlace w f) := by unfold noPlace; infer_instance
instance (f : ℕ) : Decidable (numP w f) := by unfold numP; infer_instance
instance (f : ℕ) : Decidable (hasP w f) := by unfold hasP; infer_instance
instance (f : ℕ) : Decidable (usedP w f) := by unfold usedP; infer_instance

theorem sumDist6 (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : sumP (dist6 w f) 1 31 = bI (usedP w f) :=
  (sumP_unique_of _ (dist6P w f) _ _ (fun p hp => dist6_eq w f p hf1 hf2 (mem_Icc.1 hp).1 (mem_Icc.1 hp).2)
    (fun p hp p' hp' h h' => dist6P_unique w (mem_Icc.1 hp).1 (mem_Icc.1 hp').1 h h')).trans (bI_congr Iff.rfl)

theorem usedS_eq (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : usedS w f = bI (usedP w f) := sumDist6 w f hf1 hf2

theorem dist7def_eq (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : dist7def w f = bI (noPlace w f) := by
  unfold dist7def
  rw [sumDist6 w f hf1 hf2]
  have := bI_nonneg (usedP w f)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold noPlace usedP
  constructor
  · intro h p hp hd
    rw [bI_pos ⟨p, hp, hd⟩] at h; omega
  · intro h
    rw [bI_neg (fun ⟨p, hp, hd⟩ => h p hp hd)]; norm_num

theorem numberF_eq (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : numberF w f = bI (numP w f) := by
  unfold numberF
  refine (sumP_unique_of _ (fun e => dist6P w f e ∧ (w e).isDig = true) _ _ (fun e he => ?_)
    (fun e he e' he' h h' => dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 he').1 h.1 h'.1)).trans (bI_congr Iff.rfl)
  exact and2_eq (dist6_eq w f e hf1 hf2 (mem_Icc.1 he).1 (mem_Icc.1 he).2) rfl

theorem hasF_eq (f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : hasF w f = bI (hasP w f) := by
  unfold hasF
  refine (sumP_unique_of _ (fun e => dist6P w f e ∧ (w e).isSk = false) _ _ (fun e he => ?_)
    (fun e he e' he' h h' => dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 he').1 h.1 h'.1)).trans (bI_congr Iff.rfl)
  exact and2_eq (dist6_eq w f e hf1 hf2 (mem_Icc.1 he).1 (mem_Icc.1 he).2) (noSk_eq w e)

/-- the BCD bit (j, b) of slot f -/
def valP (f j b : ℕ) : Prop :=
  ∃ e ∈ Icc 1 31, (endOk f e ∧ j ≤ 8 ∧ e + j + 2 * f ≤ 30) ∧ dist6P w f e ∧ digs w e (e + j) ∧ (w (e + j)).bitOf b = true

instance (f j b : ℕ) : Decidable (valP w f j b) := by unfold valP; infer_instance

theorem valF_eq (f j b : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : valF w f j b = bI (valP w f j b) := by
  unfold valF
  refine (sumP_unique_of _ (fun e => (endOk f e ∧ j ≤ 8 ∧ e + j + 2 * f ≤ 30) ∧ dist6P w f e ∧ digs w e (e + j) ∧
    (w (e + j)).bitOf b = true) _ _ (fun e he => ?_)
    (fun e he e' he' h h' => dist6P_unique w (mem_Icc.1 he).1 (mem_Icc.1 he').1 h.2.1 h'.2.1)).trans (bI_congr Iff.rfl)
  by_cases hc : endOk f e ∧ j ≤ 8 ∧ e + j + 2 * f ≤ 30
  · rw [if_pos hc]
    rw [dist6_eq w f e hf1 hf2 (mem_Icc.1 he).1 (mem_Icc.1 he).2]
    have h1 := bI_le_one (dist6P w f e)
    have g1 := bI_nonneg (dist6P w f e)
    have h2 := sumD_le' w e (e + j) (j + 1) (by omega)
    have h3 := bI_le_one ((w (e + j)).bitOf b = true)
    have g3 := bI_nonneg ((w (e + j)).bitOf b = true)
    rw [andOut_bI (by unfold vB; push_cast at h2 ⊢; omega)]
    apply bI_congr
    have hall := sumD_all' w e (e + j) (j + 1) (by omega)
    constructor
    · intro h
      unfold vB at h
      push_cast at h h2 hall
      exact ⟨hc, bI_eq_one.1 (by omega), hall.1 (by omega), bI_eq_one.1 (by omega)⟩
    · rintro ⟨_, x, y, z⟩
      unfold vB
      rw [bI_pos x, hall.2 y, bI_pos z]; push_cast; ring
  · rw [if_neg hc, bI_neg (fun h => hc h.1)]

/-- minus.s: a sum line, slot s used, and the operator with s - 2 operators left of it is ␣- -/
def minusP (s : ℕ) : Prop := ∃ q ∈ Icc 1 31, fSumP w ∧ opmP w q ∧ w q = .mi ∧ usedP w s ∧ opsL w q = s - 2

instance (s : ℕ) : Decidable (minusP w s) := by unfold minusP; infer_instance

theorem minusWin_eq (q s : ℕ) (hs1 : 2 ≤ s) (hs2 : s ≤ 13) :
    (if s = 2 then 1 else tT w q (s - 2)) - tT w q (s - 1) = bI (opsL w q = s - 2) := by
  simp only [tT_eq]
  unfold bI
  by_cases h2 : s = 2
  · subst h2
    by_cases h : 1 ≤ opsL w q <;> simp [h] <;> omega
  · by_cases ha : s - 2 ≤ opsL w q <;> by_cases hb : s - 1 ≤ opsL w q <;> simp [h2, ha, hb] <;> omega

theorem minusS_eq (s : ℕ) (hs1 : 2 ≤ s) (hs2 : s ≤ 13) : minusS w s = bI (minusP w s) := by
  unfold minusS
  refine (sumP_unique_of _ (fun q => fSumP w ∧ opmP w q ∧ w q = .mi ∧ usedP w s ∧ opsL w q = s - 2) _ _
    (fun q hq => ?_) (fun q hq q' hq' h h' => opsL_unique w (mem_Icc.1 hq).2 (mem_Icc.1 hq').2 h.2.1 h'.2.1
      (by rw [h.2.2.2.2, h'.2.2.2.2]))).trans (bI_congr Iff.rfl)
  have e : fSum w + opm w q + patS w q 3 + usedS w s + (if s = 2 then 1 else tT w q (s - 2)) - tT w q (s - 1) =
      bI (fSumP w) + bI (opmP w q) + patSym (w q) 3 + bI (usedP w s) + bI (opsL w q = s - 2) := by
    rw [fSum_eq, opm_eq, patS_eq, usedS_eq w s (by omega) hs2, ← minusWin_eq w q s hs1 hs2]; ring
  rw [e]
  have a1 := bI_le_one (fSumP w); have a0 := bI_nonneg (fSumP w)
  have b1 := bI_le_one (opmP w q); have b0 := bI_nonneg (opmP w q)
  have c1 := patSym_le (w q) 3
  have d1 := bI_le_one (usedP w s); have d0 := bI_nonneg (usedP w s)
  have e1 := bI_le_one (opsL w q = s - 2); have e0 := bI_nonneg (opsL w q = s - 2)
  have f := patSym_five (w q) 3 (by norm_num)
  rw [ndId_mi] at f
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), f.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_one.1 (by omega)⟩
  · rintro ⟨a, b, c, d, e⟩
    rw [bI_pos a, bI_pos b, f.2 c, bI_pos d, bI_pos e]; norm_num

end TM.Parse.Sem
