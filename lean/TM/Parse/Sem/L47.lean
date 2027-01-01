/-
TM.Parse.Sem.L47: the units of layers 4-7 at a MARK as predicates of the window (lemma P, part P5): the operator counts, the
slot of every place, the forms, one place per slot, WS, the number flags, HASNAME, the BCD bits of the number slots and the
minus flags.  No AND unit over-fires; the nine forms exclude each other.
-/
import TM.Parse.Sem.L3b

namespace TM.Parse.Sem

open Finset

variable (w : ℕ → Sym)

/-! ## Counts as natural numbers -/

/-- the operators in the body left of place p -/
def opsL (p : ℕ) : ℕ := ((Icc (p + 1) 31).filter (opmP w)).card
/-- the operators in the body -/
def opmN : ℕ := ((Icc 1 31).filter (opmP w)).card
/-- the body's signs of class i -/
def cntN (i : ℕ) : ℕ := ((Icc 1 29).filter (cntP w i)).card

theorem opsLeft_eq (p : ℕ) : opsLeft w p = (opsL w p : ℤ) :=
  sumP_count_of _ (opmP w) _ _ (fun q _ => opm_eq w q)

theorem opmAll_eq : opmAll w = (opmN w : ℤ) :=
  sumP_count_of _ (opmP w) _ _ (fun q _ => opm_eq w q)

theorem cnt_eqN (i : ℕ) (hi : i < 16) : cnt w i = (cntN w i : ℤ) := cnt_eq w i hi

theorem tT_eq (p c : ℕ) : tT w p c = bI (c ≤ opsL w p) := by
  unfold tT
  rw [thr_bI, opsLeft_eq]
  exact bI_congr Nat.cast_le

/-- an operator of the body lies left of a place exactly when its place is larger -/
theorem opsL_lt {q q' : ℕ} (hqq : q < q') (hq' : q' ≤ 31) (h : opmP w q') : opsL w q' < opsL w q := by
  unfold opsL
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q', Finset.mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hq'⟩, h⟩, ?_⟩
    intro hm
    have := (mem_Icc.1 (Finset.mem_filter.1 hm).1).1
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨mem_Icc.2 ⟨by have := (mem_Icc.1 hx.1).1; omega, (mem_Icc.1 hx.1).2⟩, hx.2⟩

theorem opsL_unique {q q' : ℕ} (hq : q ≤ 31) (hq' : q' ≤ 31) (h : opmP w q) (h' : opmP w q')
    (he : opsL w q = opsL w q') : q = q' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := opsL_lt w hlt hq' h'; omega
  · have := opsL_lt w hlt hq h; omega

/-! ## Layer 4 -/

theorem andOut_bI_one (P : Prop) [Decidable P] : andOut (bI P) 1 = bI P := by
  rw [andOut_bI (bI_le_one P)]
  exact bI_congr bI_eq_one

theorem and2_eq {a b : ℤ} {A B : Prop} [Decidable A] [Decidable B] (ha : a = bI A) (hb : b = bI B) :
    andOut (a + b) 2 = bI (A ∧ B) := by
  subst ha hb
  have h1 := bI_le_one A
  have h2 := bI_le_one B
  have g1 := bI_nonneg A
  have g2 := bI_nonneg B
  rw [andOut_bI (by omega)]
  apply bI_congr
  constructor
  · intro h; exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega)⟩
  · rintro ⟨x, y⟩; rw [bI_pos x, bI_pos y]; norm_num

theorem dvL4_eq (j b : ℕ) : dvL4 w j b = bI (v1L3P w j b ∧ dfP w) :=
  and2_eq (v1L3_eq w j b) (df_eq w)

theorem fLtP_fGtP : ¬ (fLtP w ∧ fGtP w) := by
  rintro ⟨h8, h9⟩
  rcases h8 with ⟨n, hn, f8⟩ | f8 <;> rcases h9 with ⟨n', hn', f9⟩ | f9
  · have := formNP_unique w f8 f9
    subst this
    have := f8.2.2.2
    rw [f9.2.2.2] at this
    simp at this
  · exact formNEx_form3P w ⟨n, hn, f8⟩ f9
  · exact formNEx_form3P w ⟨n', hn', f9⟩ f8
  · have := f8.2.1
    rw [f9.2.1] at this
    simp at this

theorem ltgt_eq : fLt w + fGt w = bI (fLtP w ∨ fGtP w) := by
  rw [fLt_eq, fGt_eq]
  exact (bI_or (fLtP_fGtP w)).symm

theorem v1L4_eq (j b : ℕ) : v1L4 w j b = bI (v1L3P w j b ∧ ¬ (fLtP w ∨ fGtP w)) := by
  unfold v1L4
  rw [ltgt_eq, andOut_bI_one, v1L3_eq]
  unfold bI
  by_cases h1 : v1L3P w j b <;> by_cases h2 : fLtP w ∨ fGtP w <;> simp [h1, h2]

theorem tEQB1_eq : tEQB1 w = bI (1 ≤ cntN w 1) := by
  unfold tEQB1; rw [thr_bI, cnt_eqN w 1 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tEQB2_eq : tEQB2 w = bI (2 ≤ cntN w 1) := by
  unfold tEQB2; rw [thr_bI, cnt_eqN w 1 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tLTGT1_eq : tLTGT1 w = bI (1 ≤ cntN w 8 + cntN w 9) := by
  unfold tLTGT1; rw [thr_bI, cnt_eqN w 8 (by norm_num), cnt_eqN w 9 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tCM1_eq : tCM1 w = bI (1 ≤ cntN w 10) := by
  unfold tCM1; rw [thr_bI, cnt_eqN w 10 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tCM2_eq : tCM2 w = bI (2 ≤ cntN w 10) := by
  unfold tCM2; rw [thr_bI, cnt_eqN w 10 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tTI1_eq : tTI1 w = bI (1 ≤ cntN w 4) := by
  unfold tTI1; rw [thr_bI, cnt_eqN w 4 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tDV1_eq : tDV1 w = bI (1 ≤ cntN w 5) := by
  unfold tDV1; rw [thr_bI, cnt_eqN w 5 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tFD1_eq : tFD1 w = bI (1 ≤ cntN w 6) := by
  unfold tFD1; rw [thr_bI, cnt_eqN w 6 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tMO1_eq : tMO1 w = bI (1 ≤ cntN w 7) := by
  unfold tMO1; rw [thr_bI, cnt_eqN w 7 (by norm_num)]; exact bI_congr (by norm_cast)
theorem tOTH1_eq : tOTH1 w = bI (1 ≤ cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7) := by
  unfold tOTH1
  rw [thr_bI, cnt_eqN w 4 (by norm_num), cnt_eqN w 5 (by norm_num), cnt_eqN w 6 (by norm_num),
    cnt_eqN w 7 (by norm_num)]
  exact bI_congr (by norm_cast)
theorem tOP1_eq : tOP1 w = bI (1 ≤ opmN w) := by
  unfold tOP1; rw [thr_bI, opmAll_eq]; exact bI_congr (by norm_cast)
theorem tOP2_eq : tOP2 w = bI (2 ≤ opmN w) := by
  unfold tOP2; rw [thr_bI, opmAll_eq]; exact bI_congr (by norm_cast)

/-- the counts of the bad neighbours -/
def bpN : ℕ → ℕ
  | 1 => ((Icc 1 29).filter (bp1P w)).card
  | 2 => ((Icc 1 29).filter (bp2P w)).card
  | 3 => ((Icc 1 29).filter (bp3P w)).card
  | 4 => ((Icc 1 29).filter (bp4P w)).card
  | 5 => ((Icc 1 29).filter (bp5P w)).card
  | 6 => ((Icc 1 29).filter (bp6P w)).card
  | 7 => ((Icc 2 29).filter (bp7P w)).card
  | 8 => ((Icc 1 21).filter (bp8P w)).card
  | _ => 0

/-- no bad neighbour of any kind -/
def noBP : Prop := bpN w 1 = 0 ∧ bpN w 2 = 0 ∧ bpN w 3 = 0 ∧ bpN w 4 = 0 ∧ bpN w 5 = 0 ∧ bpN w 6 = 0 ∧ bpN w 7 = 0 ∧
  bpN w 8 = 0

instance : Decidable (noBP w) := by unfold noBP; infer_instance

theorem tBP_eq (r : ℕ) : tBP w r = bI (1 ≤ bpN w r) := by
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  · simp [tBP, bpN, bI]
  · unfold tBP; rw [thr_bI, bp1_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp2_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp3_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp4_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp5_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp6_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp7_eq]; exact bI_congr (by simp [bpN])
  · unfold tBP; rw [thr_bI, bp8_eq]; exact bI_congr (by simp [bpN])
  · simp [tBP, bpN, bI]

/-! ## Layer 5 -/

/-- place p has the slot f: f - 1 operators of the body left of it (slot 13: 12 or more) -/
def slotP (p f : ℕ) : Prop := (f ≤ 12 ∧ opsL w p = f - 1) ∨ (f = 13 ∧ 12 ≤ opsL w p)

instance (p f : ℕ) : Decidable (slotP w p f) := by unfold slotP; infer_instance

theorem slotWin_eq (p f : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) : slotWin w p f = bI (slotP w p f) := by
  unfold slotWin slotP
  rw [tT_eq, tT_eq]
  unfold bI
  by_cases h1 : f = 1
  · subst h1
    by_cases h : 1 ≤ opsL w p <;> simp [h] <;> omega
  · by_cases h13 : f = 13
    · subst h13
      by_cases h : 12 ≤ opsL w p <;> simp [h]
    · have hf : f ≤ 12 := by omega
      by_cases ha : f - 1 ≤ opsL w p <;> by_cases hb : f ≤ opsL w p <;> simp [h1, h13, hf, ha, hb] <;> omega

theorem slotP_unique {p f f' : ℕ} (h : slotP w p f) (h' : slotP w p f') (hf : 1 ≤ f) (hf' : 1 ≤ f') : f = f' := by
  unfold slotP at h h'
  omega

theorem dn_sub (p : ℕ) : 1 - vD w p - vN w p = bI ((w p).isSk = false) := by
  rw [show (1 : ℤ) - vD w p - vN w p = 1 - vN w p - vD w p by ring]
  exact noSk_eq w p

theorem distN_eq (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    distN w f p = bI ((w p).isSk = false ∧ inBody w p ∧ slotP w p f) :=
  and3_eq (dn_sub w p) (body_eq w p) (slotWin_eq w p f hf1 hf2)

theorem distV_eq (f e : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) (he : 1 ≤ e) :
    distV w f e = bI (vendP w e ∧ slotP w e f) :=
  and2_eq (vend_eq w e he) (slotWin_eq w e f hf1 hf2)

/-- DIST[f][p] after layer 5: place p holds a name operand (no skeleton symbol, in the body) or the end of a VALUE operand,
with slot f -/
def dist5P (f p : ℕ) : Prop := (((w p).isSk = false ∧ inBody w p) ∨ vendP w p) ∧ slotP w p f

instance (f p : ℕ) : Decidable (dist5P w f p) := by unfold dist5P; infer_instance

theorem dist5_eq (f p : ℕ) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) (hp : 1 ≤ p) : dist5 w f p = bI (dist5P w f p) := by
  unfold dist5
  rw [distN_eq w f p hf1 hf2, distV_eq w f p hf1 hf2 hp]
  rw [← bI_or]
  · unfold dist5P
    exact bI_congr (by tauto)
  · rintro ⟨⟨hn, _, _⟩, hv, _⟩
    have := vendP_dig w hv
    have hs : (w p).isSk = true := (Sym.isSk_iff _).2 (Or.inl this)
    rw [hn] at hs
    simp at hs

theorem dist5_nonneg (f p : ℕ) : 0 ≤ dist5 w f p := by
  unfold dist5 distN distV
  exact add_nonneg (andOut_nonneg _ _) (andOut_nonneg _ _)

/-- product: S0EQ, one ␣= in the body, one operator, E1, a ␣*, no < >, no comma -/
def fProductP : Prop := s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w ∧ e1Ex w ∧ 1 ≤ cntN w 4 ∧
  ¬ (2 ≤ cntN w 1) ∧ ¬ (1 ≤ cntN w 8 + cntN w 9) ∧ ¬ (2 ≤ opmN w) ∧ ¬ (1 ≤ cntN w 10)
def fExactP : Prop := s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w ∧ e1Ex w ∧ 1 ≤ cntN w 5 ∧
  ¬ (2 ≤ cntN w 1) ∧ ¬ (1 ≤ cntN w 8 + cntN w 9) ∧ ¬ (2 ≤ opmN w) ∧ ¬ (1 ≤ cntN w 10)
def fQuotP : Prop := s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w ∧ e2Ex w ∧ 1 ≤ cntN w 6 ∧ 1 ≤ cntN w 10 ∧
  ¬ (2 ≤ cntN w 1) ∧ ¬ (1 ≤ cntN w 8 + cntN w 9) ∧ ¬ (2 ≤ opmN w) ∧ ¬ (2 ≤ cntN w 10)
def fRemP : Prop := s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w ∧ e2Ex w ∧ 1 ≤ cntN w 7 ∧ 1 ≤ cntN w 10 ∧
  ¬ (2 ≤ cntN w 1) ∧ ¬ (1 ≤ cntN w 8 + cntN w 9) ∧ ¬ (2 ≤ opmN w) ∧ ¬ (2 ≤ cntN w 10)
def fSumP : Prop := s0eqP w ∧ 1 ≤ cntN w 1 ∧ 1 ≤ opmN w ∧ e1Ex w ∧
  ¬ (2 ≤ cntN w 1) ∧ ¬ (1 ≤ cntN w 8 + cntN w 9) ∧ ¬ (1 ≤ cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7) ∧ ¬ (1 ≤ cntN w 10)

instance : Decidable (fProductP w) := by unfold fProductP; infer_instance
instance : Decidable (fExactP w) := by unfold fExactP; infer_instance
instance : Decidable (fQuotP w) := by unfold fQuotP; infer_instance
instance : Decidable (fRemP w) := by unfold fRemP; infer_instance
instance : Decidable (fSumP w) := by unfold fSumP; infer_instance

theorem fProduct_eq : fProduct w = bI (fProductP w) := by
  unfold fProduct
  rw [s0eq_eq, tEQB1_eq, tOP1_eq, e1_eq, tTI1_eq, tEQB2_eq, tLTGT1_eq, tOP2_eq, tCM1_eq]
  have a1 := bI_le_one (s0eqP w); have a0 := bI_nonneg (s0eqP w)
  have b1 := bI_le_one (1 ≤ cntN w 1); have b0 := bI_nonneg (1 ≤ cntN w 1)
  have c1 := bI_le_one (1 ≤ opmN w); have c0 := bI_nonneg (1 ≤ opmN w)
  have d1 := bI_le_one (e1Ex w); have d0 := bI_nonneg (e1Ex w)
  have e1' := bI_le_one (1 ≤ cntN w 4); have e0 := bI_nonneg (1 ≤ cntN w 4)
  have f1 := bI_le_one (2 ≤ cntN w 1); have f0 := bI_nonneg (2 ≤ cntN w 1)
  have g1 := bI_le_one (1 ≤ cntN w 8 + cntN w 9); have g0 := bI_nonneg (1 ≤ cntN w 8 + cntN w 9)
  have h1 := bI_le_one (2 ≤ opmN w); have h0 := bI_nonneg (2 ≤ opmN w)
  have i1 := bI_le_one (1 ≤ cntN w 10); have i0 := bI_nonneg (1 ≤ cntN w 10)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold fProductP
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_one.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega),
      bI_eq_zero.1 (by omega)⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩
    rw [bI_pos a, bI_pos b, bI_pos c, bI_pos d, bI_pos e, bI_neg f, bI_neg g, bI_neg h, bI_neg i]; norm_num

theorem fExact_eq : fExact w = bI (fExactP w) := by
  unfold fExact
  rw [s0eq_eq, tEQB1_eq, tOP1_eq, e1_eq, tDV1_eq, tEQB2_eq, tLTGT1_eq, tOP2_eq, tCM1_eq]
  have a1 := bI_le_one (s0eqP w); have a0 := bI_nonneg (s0eqP w)
  have b1 := bI_le_one (1 ≤ cntN w 1); have b0 := bI_nonneg (1 ≤ cntN w 1)
  have c1 := bI_le_one (1 ≤ opmN w); have c0 := bI_nonneg (1 ≤ opmN w)
  have d1 := bI_le_one (e1Ex w); have d0 := bI_nonneg (e1Ex w)
  have e1' := bI_le_one (1 ≤ cntN w 5); have e0 := bI_nonneg (1 ≤ cntN w 5)
  have f1 := bI_le_one (2 ≤ cntN w 1); have f0 := bI_nonneg (2 ≤ cntN w 1)
  have g1 := bI_le_one (1 ≤ cntN w 8 + cntN w 9); have g0 := bI_nonneg (1 ≤ cntN w 8 + cntN w 9)
  have h1 := bI_le_one (2 ≤ opmN w); have h0 := bI_nonneg (2 ≤ opmN w)
  have i1 := bI_le_one (1 ≤ cntN w 10); have i0 := bI_nonneg (1 ≤ cntN w 10)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold fExactP
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_one.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega),
      bI_eq_zero.1 (by omega)⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i⟩
    rw [bI_pos a, bI_pos b, bI_pos c, bI_pos d, bI_pos e, bI_neg f, bI_neg g, bI_neg h, bI_neg i]; norm_num

theorem fQuot_eq : fQuot w = bI (fQuotP w) := by
  unfold fQuot
  rw [s0eq_eq, tEQB1_eq, tOP1_eq, e2_eq, tFD1_eq, tCM1_eq, tEQB2_eq, tLTGT1_eq, tOP2_eq, tCM2_eq]
  have a1 := bI_le_one (s0eqP w); have a0 := bI_nonneg (s0eqP w)
  have b1 := bI_le_one (1 ≤ cntN w 1); have b0 := bI_nonneg (1 ≤ cntN w 1)
  have c1 := bI_le_one (1 ≤ opmN w); have c0 := bI_nonneg (1 ≤ opmN w)
  have d1 := bI_le_one (e2Ex w); have d0 := bI_nonneg (e2Ex w)
  have e1' := bI_le_one (1 ≤ cntN w 6); have e0 := bI_nonneg (1 ≤ cntN w 6)
  have k1 := bI_le_one (1 ≤ cntN w 10); have k0 := bI_nonneg (1 ≤ cntN w 10)
  have f1 := bI_le_one (2 ≤ cntN w 1); have f0 := bI_nonneg (2 ≤ cntN w 1)
  have g1 := bI_le_one (1 ≤ cntN w 8 + cntN w 9); have g0 := bI_nonneg (1 ≤ cntN w 8 + cntN w 9)
  have h1 := bI_le_one (2 ≤ opmN w); have h0 := bI_nonneg (2 ≤ opmN w)
  have i1 := bI_le_one (2 ≤ cntN w 10); have i0 := bI_nonneg (2 ≤ cntN w 10)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold fQuotP
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega),
      bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega)⟩
  · rintro ⟨a, b, c, d, e, k, f, g, h, i⟩
    rw [bI_pos a, bI_pos b, bI_pos c, bI_pos d, bI_pos e, bI_pos k, bI_neg f, bI_neg g, bI_neg h, bI_neg i]; norm_num

theorem fRem_eq : fRem w = bI (fRemP w) := by
  unfold fRem
  rw [s0eq_eq, tEQB1_eq, tOP1_eq, e2_eq, tMO1_eq, tCM1_eq, tEQB2_eq, tLTGT1_eq, tOP2_eq, tCM2_eq]
  have a1 := bI_le_one (s0eqP w); have a0 := bI_nonneg (s0eqP w)
  have b1 := bI_le_one (1 ≤ cntN w 1); have b0 := bI_nonneg (1 ≤ cntN w 1)
  have c1 := bI_le_one (1 ≤ opmN w); have c0 := bI_nonneg (1 ≤ opmN w)
  have d1 := bI_le_one (e2Ex w); have d0 := bI_nonneg (e2Ex w)
  have e1' := bI_le_one (1 ≤ cntN w 7); have e0 := bI_nonneg (1 ≤ cntN w 7)
  have k1 := bI_le_one (1 ≤ cntN w 10); have k0 := bI_nonneg (1 ≤ cntN w 10)
  have f1 := bI_le_one (2 ≤ cntN w 1); have f0 := bI_nonneg (2 ≤ cntN w 1)
  have g1 := bI_le_one (1 ≤ cntN w 8 + cntN w 9); have g0 := bI_nonneg (1 ≤ cntN w 8 + cntN w 9)
  have h1 := bI_le_one (2 ≤ opmN w); have h0 := bI_nonneg (2 ≤ opmN w)
  have i1 := bI_le_one (2 ≤ cntN w 10); have i0 := bI_nonneg (2 ≤ cntN w 10)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold fRemP
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega),
      bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega)⟩
  · rintro ⟨a, b, c, d, e, k, f, g, h, i⟩
    rw [bI_pos a, bI_pos b, bI_pos c, bI_pos d, bI_pos e, bI_pos k, bI_neg f, bI_neg g, bI_neg h, bI_neg i]; norm_num

theorem fSum_eq : fSum w = bI (fSumP w) := by
  unfold fSum
  rw [s0eq_eq, tEQB1_eq, tOP1_eq, e1_eq, tEQB2_eq, tLTGT1_eq, tOTH1_eq, tCM1_eq]
  have a1 := bI_le_one (s0eqP w); have a0 := bI_nonneg (s0eqP w)
  have b1 := bI_le_one (1 ≤ cntN w 1); have b0 := bI_nonneg (1 ≤ cntN w 1)
  have c1 := bI_le_one (1 ≤ opmN w); have c0 := bI_nonneg (1 ≤ opmN w)
  have d1 := bI_le_one (e1Ex w); have d0 := bI_nonneg (e1Ex w)
  have f1 := bI_le_one (2 ≤ cntN w 1); have f0 := bI_nonneg (2 ≤ cntN w 1)
  have g1 := bI_le_one (1 ≤ cntN w 8 + cntN w 9); have g0 := bI_nonneg (1 ≤ cntN w 8 + cntN w 9)
  have h1 := bI_le_one (1 ≤ cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7)
  have h0 := bI_nonneg (1 ≤ cntN w 4 + cntN w 5 + cntN w 6 + cntN w 7)
  have i1 := bI_le_one (1 ≤ cntN w 10); have i0 := bI_nonneg (1 ≤ cntN w 10)
  rw [andOut_bI (by omega)]
  apply bI_congr
  unfold fSumP
  constructor
  · intro h
    exact ⟨bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega), bI_eq_one.1 (by omega),
      bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega), bI_eq_zero.1 (by omega)⟩
  · rintro ⟨a, b, c, d, f, g, h, i⟩
    rw [bI_pos a, bI_pos b, bI_pos c, bI_pos d, bI_neg f, bI_neg g, bI_neg h, bI_neg i]; norm_num

end TM.Parse.Sem
