/-
TM.Parse.Sem.ME3: the values of the expressions of layer 3 (TM.Parse.Sem.MD3): `mrole3_eval` (lemma P, part P5 (b)).
-/
import TM.Parse.Sem.MD3

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse.Sem Finset

theorem CE.eval_ite (v : Role → ℤ) (P : Prop) [Decidable P] (a b : CE) :
    CE.eval v (if P then a else b) = if P then CE.eval v a else CE.eval v b := by
  split_ifs <;> rfl

section l3

variable (w : ℕ → Sym) (l : ℕ)

theorem cOpm_eval (q : ℕ) : CE.eval (roleU w l) (cOpm q) = opm w q := rfl

theorem cDF_eval : CE.eval (roleU w l) cDF = df w := by
  simp only [cDF, CE.eval, PE.eval, pPat_eval]; rfl

theorem cD0_eval : CE.eval (roleU w l) cD0 = d0def w := by
  show andOut ((-1) * PE.eval (roleU w l) (.sumR 1 31 pBK)) 0 = andOut (-sumP (bk w) 1 31) 0
  rw [neg_one_mul]; rfl

theorem cV1a_eval (j b : ℕ) (hb : b < 4) : CE.eval (roleU w l) (cV1a j b) = v1a w j b := by
  simp only [cV1a, CE.eval, PE.eval, pB_eval w l _ _ hb]; rfl

theorem cV2a_eval (j b : ℕ) (hb : b < 4) : CE.eval (roleU w l) (cV2a j b) = v2a w j b := by
  simp only [cV2a, CE.eval, PE.eval, pB_eval w l _ _ hb]; rfl

theorem cV1b_eval (j b c : ℕ) (hb : b < 4) : CE.eval (roleU w l) (cV1b j b c) = v1b w j b c := by
  simp only [cV1b, CE.eval, PE.eval, pB_eval w l _ _ hb]; rfl

theorem cV1L3_eval (j b : ℕ) (hb : b < 4) : CE.eval (roleU w l) (cV1L3 j b) = v1L3 w j b := by
  simp only [cV1L3, CE.eval, CE.eval_ite, cV1a_eval w l j b hb, cV1b_eval w l j b _ hb]; rfl

theorem cS0eq_eval : CE.eval (roleU w l) cS0eq = s0eq w := by
  simp only [cS0eq, CE.eval, PE.eval, pPat_eval]; rfl

theorem cE1_eval : CE.eval (roleU w l) cE1 = e1 w := by
  simp only [cE1, CE.eval, PE.eval, pPat_eval]; rfl

theorem cE2_eval : CE.eval (roleU w l) cE2 = e2 w := by
  simp only [cE2, cE2u, CE.eval, CE.eval_ite, PE.eval, pPat_eval]; rfl

theorem cFormN_eval (sid n : ℕ) : CE.eval (roleU w l) (cFormN sid n) = formN w sid n := by
  simp only [cFormN, CE.eval, PE.eval, pPat_eval]; rfl

theorem cForm3_eval (sid : ℕ) : CE.eval (roleU w l) (cForm3 sid) = form3 w sid := by
  simp only [cForm3, CE.eval, PE.eval, pPat_eval]; rfl

theorem cFGiven_eval : CE.eval (roleU w l) cFGiven = fGiven w := by
  simp only [cFGiven, CE.eval, cFormN_eval]; rfl

theorem cFLt_eval : CE.eval (roleU w l) cFLt = fLt w := by
  simp only [cFLt, CE.eval, cFormN_eval, cForm3_eval]; rfl

theorem cFGt_eval : CE.eval (roleU w l) cFGt = fGt w := by
  simp only [cFGt, CE.eval, cFormN_eval, cForm3_eval]; rfl

theorem cFEq_eval : CE.eval (roleU w l) cFEq = fEq w := by
  simp only [cFEq, cForm3_eval]; rfl

theorem cCnt_eval (i : ℕ) : CE.eval (roleU w l) (cCnt i) = cnt w i := by
  simp only [cCnt, CE.eval, PE.eval, pPat_eval]; rfl

theorem cBP1_eval : CE.eval (roleU w l) cBP1 = bp1 w := by simp only [cBP1, CE.eval, PE.eval]; rfl
theorem cBP2_eval : CE.eval (roleU w l) cBP2 = bp2 w := by simp only [cBP2, CE.eval, PE.eval]; rfl
theorem cBP3_eval : CE.eval (roleU w l) cBP3 = bp3 w := by simp only [cBP3, CE.eval, PE.eval]; rfl
theorem cBP4_eval : CE.eval (roleU w l) cBP4 = bp4 w := by simp only [cBP4, CE.eval, PE.eval]; rfl
theorem cBP5_eval : CE.eval (roleU w l) cBP5 = bp5 w := by simp only [cBP5, CE.eval, PE.eval, pPat_eval]; rfl
theorem cBP6_eval : CE.eval (roleU w l) cBP6 = bp6 w := by simp only [cBP6, CE.eval, PE.eval, pPat_eval]; rfl
theorem cBP7_eval : CE.eval (roleU w l) cBP7 = bp7 w := by simp only [cBP7, CE.eval, PE.eval]; rfl
theorem cBP8_eval : CE.eval (roleU w l) cBP8 = bp8 w := by simp only [cBP8, CE.eval, PE.eval]; rfl

theorem cVend1_eval (e n : ℕ) : CE.eval (roleU w l) (cVend1 e n) = vend1 w e n := by
  unfold cVend1 vend1
  split_ifs <;> simp only [CE.eval, PE.eval, pVbase] <;> rfl

theorem cVend2_eval (e n sid : ℕ) : CE.eval (roleU w l) (cVend2 e n sid) = vend2 w e n sid := by
  unfold cVend2 vend2
  split_ifs <;> simp only [CE.eval, PE.eval, pVbase, pPat_eval] <;> rfl

theorem cVend3_eval (e n : ℕ) : CE.eval (roleU w l) (cVend3 e n) = vend3 w e n := by
  unfold cVend3 vend3
  split_ifs <;> simp only [CE.eval, PE.eval, pVbase, pPat_eval] <;> rfl

theorem cVend_eval (e : ℕ) : CE.eval (roleU w l) (cVend e) = vend w e := by
  simp only [cVend, CE.eval, CE.eval_ite, cVend1_eval, cVend2_eval, cVend3_eval]; rfl

theorem cScr3_eval (k : ℕ) (hk : k < 18) : CE.eval (roleU w l) (cScr3 k) = scrVal w k :=
  match k, hk with
  | 0, _ => cS0eq_eval w l
  | 1, _ => cE1_eval w l
  | 2, _ => cE2_eval w l
  | 3, _ => cCnt_eval w l 1
  | 4, _ => by show CE.eval (roleU w l) (cCnt 8) + CE.eval (roleU w l) (cCnt 9) = cnt w 8 + cnt w 9
               rw [cCnt_eval, cCnt_eval]
  | 5, _ => cCnt_eval w l 10
  | 6, _ => cCnt_eval w l 4
  | 7, _ => cCnt_eval w l 5
  | 8, _ => cCnt_eval w l 6
  | 9, _ => cCnt_eval w l 7
  | 10, _ => cBP1_eval w l
  | 11, _ => cBP2_eval w l
  | 12, _ => cBP3_eval w l
  | 13, _ => cBP4_eval w l
  | 14, _ => cBP5_eval w l
  | 15, _ => cBP6_eval w l
  | 16, _ => cBP7_eval w l
  | 17, _ => cBP8_eval w l
  | k + 18, h => absurd h (by omega)

theorem cForm3k_eval (k : ℕ) (hk : k = 0 ∨ 6 ≤ k) : CE.eval (roleU w l) (cForm3k k) = formVal w k :=
  match k, hk with
  | 0, _ => cFGiven_eval w l
  | 6, _ => cFLt_eval w l
  | 7, _ => cFGt_eval w l
  | 8, _ => cFEq_eval w l
  | k + 9, _ => cFEq_eval w l
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, h => absurd h (by omega)
  | 4, h => absurd h (by omega)
  | 5, h => absurd h (by omega)

end l3

/-- **the expressions of layer 3 have the values of the roles after layer 3** -/
theorem mrole3_eval (w : ℕ → Sym) (r : Role) (hr : r.alive 3 = true) : CE.eval (roleU w 2) (mrole3 r) = roleU w 3 r := by
  cases r with
  | opm q => exact cOpm_eval w 2 q
  | d0 => exact cD0_eval w 2
  | scr k =>
    have hk : k < 18 := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr with h
      · exact h
      · simp at hr
    exact cScr3_eval w 2 k hk
  | vend e => exact cVend_eval w 2 e
  | form k =>
    have hk : k = 0 ∨ 6 ≤ k := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr with h
      · exact h
      · simp at hr
    exact cForm3k_eval w 2 k hk
  | v1 i => exact cV1L3_eval w 2 (i / 4) (i % 4) (Nat.mod_lt _ (by norm_num))
  | v2 i => exact cV2a_eval w 2 (i / 4) (i % 4) (Nat.mod_lt _ (by norm_num))
  | df => exact cDF_eval w 2
  | _ => rfl

end TM.Parse.Sem.MM
