/-
TM.Parse.Sem.ME4: the values of the expressions of layers 4-7 (TM.Parse.Sem.MD4): `mrole4_eval` .. `mrole7_eval`
(lemma P, part P5 (b)).
-/
import TM.Parse.Sem.ME3
import TM.Parse.Sem.MD4

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse.Sem Finset

theorem PE.eval_ite (v : Role → ℤ) (P : Prop) [Decidable P] (a b : PE) :
    PE.eval v (if P then a else b) = if P then PE.eval v a else PE.eval v b := by
  split_ifs <;> rfl

section vals

variable (w : ℕ → Sym)

theorem roleU_dist5 (l f p : ℕ) (hp : p ≤ 31) (hl : l ≤ 5) : roleU w l (.dist f p) = dist5 w f p := by
  show (if p ≤ 31 then (if l ≤ 5 then dist5 w f p else dist6 w f p) else dist7def w f) = dist5 w f p
  rw [if_pos hp, if_pos hl]

theorem roleU_dist6 (l f p : ℕ) (hp : p ≤ 31) (hl : 6 ≤ l) : roleU w l (.dist f p) = dist6 w f p := by
  show (if p ≤ 31 then (if l ≤ 5 then dist5 w f p else dist6 w f p) else dist7def w f) = dist6 w f p
  rw [if_pos hp, if_neg (by omega)]

theorem sum_dist5_eq (l f a b : ℕ) (hl : l ≤ 5) (hb : b ≤ 31) :
    ∑ q ∈ Icc a b, roleU w l (.dist f q) = sumP (dist5 w f) a b := by
  unfold sumP
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_Icc] at hq
  exact roleU_dist5 w l f q (by omega) hl

theorem sum_dist6_eq (l f a b : ℕ) (hl : 6 ≤ l) (hb : b ≤ 31) :
    ∑ q ∈ Icc a b, roleU w l (.dist f q) = sumP (dist6 w f) a b := by
  unfold sumP
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_Icc] at hq
  exact roleU_dist6 w l f q (by omega) hl

/-! ### Layer 4 -/

theorem cScr4_eval (l k : ℕ) (hk : 18 ≤ k) : CE.eval (roleU w l) (cScr4 k) = scrVal w k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 18 := ⟨k - 18, by omega⟩
  match m with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | m + 20 =>
    show CE.eval (roleU w l) (cScr4 ((m + 8) + 30)) = tBP w ((m + 8) + 1)
    simp only [cScr4]
    rw [if_neg (by omega)]
    rfl

theorem mrole4_eval (r : Role) (_hr : r.alive 4 = true) : CE.eval (roleU w 3) (mrole4 r) = roleU w 4 r := by
  cases r with
  | scr k =>
    show CE.eval (roleU w 3) (if k < 18 then .leaf (.scr k) else cScr4 k) = scrVal w k
    split_ifs with h
    · rfl
    · exact cScr4_eval w 3 k (by omega)
  | t p c => rfl
  | dv i => rfl
  | v1 i => rfl
  | _ => rfl

/-! ### Layer 5 -/

theorem pSlotWin_eval (l p f : ℕ) : PE.eval (roleU w l) (pSlotWin p f) = slotWin w p f := by
  unfold pSlotWin slotWin
  simp only [PE.eval, PE.eval_ite]
  rfl

theorem cDist5_eval (l f p : ℕ) : CE.eval (roleU w l) (cDist5 f p) = dist5 w f p := by
  simp only [cDist5, cDistN, cDistV, CE.eval, PE.eval, pSlotWin_eval]
  rfl

theorem cForm5k_eval (l k : ℕ) (hk : 1 ≤ k ∧ k ≤ 5) : CE.eval (roleU w l) (cForm5k k) = formVal w k :=
  match k, hk with
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 0, h => absurd h.1 (by norm_num)
  | k + 6, h => absurd h.2 (by omega)

theorem mrole5_eval (r : Role) (hr : r.alive 5 = true) : CE.eval (roleU w 4) (mrole5 r) = roleU w 5 r := by
  cases r with
  | dist f p =>
    have hp : p ≤ 31 := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr <;> first | assumption | simp at hr
    show CE.eval (roleU w 4) (if p ≤ 31 then cDist5 f p else .leaf (.dist f p)) = roleU w 5 (.dist f p)
    rw [if_pos hp, cDist5_eval, roleU_dist5 w 5 f p hp le_rfl]
  | form k =>
    show CE.eval (roleU w 4) (if 1 ≤ k ∧ k ≤ 5 then cForm5k k else .leaf (.form k)) = formVal w k
    split_ifs with h
    · exact cForm5k_eval w 4 k h
    · rfl
  | _ => rfl

/-! ### Layer 6 -/

theorem pKeepGate_eval (f p : ℕ) (hp : p ≤ 31) : PE.eval (roleU w 5) (pKeepGate f p) = keepGate w f p := by
  simp only [pKeepGate, PE.eval, pDist]
  rw [sum_dist5_eq w 5 f 1 (p - 1) le_rfl (by omega), roleU_dist5 w 5 f p hp le_rfl]
  rfl

theorem mrole6_eval (r : Role) (hr : r.alive 6 = true) : CE.eval (roleU w 5) (mrole6 r) = roleU w 6 r := by
  cases r with
  | dist f p =>
    have hp : p ≤ 31 := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr <;> first | assumption | simp at hr
    show CE.eval (roleU w 5) (if p ≤ 31 ∧ 2 ≤ p then .sub (.leaf (.dist f p)) (.keepC (pKeepGate f p))
      else .leaf (.dist f p)) = roleU w 6 (.dist f p)
    rw [roleU_dist6 w 6 f p hp (by norm_num)]
    unfold dist6
    by_cases h2 : 2 ≤ p
    · rw [if_pos ⟨hp, h2⟩, if_pos h2]
      show roleU w 5 (.dist f p) - keepOut (PE.eval (roleU w 5) (pKeepGate f p)) = dist5 w f p - keepOut (keepGate w f p)
      rw [roleU_dist5 w 5 f p hp le_rfl, pKeepGate_eval w f p hp]
    · rw [if_neg (by omega), if_neg h2]
      exact roleU_dist5 w 5 f p hp le_rfl
  | wf => rfl
  | v2 i =>
    show roleU w 5 (.v2 i) - andOut ((-1) * roleU w 5 (.form 3) - roleU w 5 (.form 4)) 0 * roleU w 5 (.v2 i) =
      roleU w 6 (.v2 i)
    rw [neg_one_mul]; rfl
  | _ => rfl

/-! ### Layer 7 -/

theorem cNumber_eval (f : ℕ) : CE.eval (roleU w 6) (cNumber f) = numberF w f := by
  simp only [cNumber, CE.eval, PE.eval, pDist]
  unfold numberF sumP
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_Icc] at he
  rw [roleU_dist6 w 6 f e (by omega) le_rfl]
  rfl

theorem cHas_eval (f : ℕ) : CE.eval (roleU w 6) (cHas f) = hasF w f := by
  simp only [cHas, CE.eval, PE.eval, pDist]
  unfold hasF sumP
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_Icc] at he
  rw [roleU_dist6 w 6 f e (by omega) le_rfl]
  rfl

theorem cValF_eval (f j b : ℕ) (hb : b < 4) : CE.eval (roleU w 6) (cValF f j b) = valF w f j b := by
  simp only [cValF, CE.eval, CE.eval_ite, PE.eval, pDist]
  unfold valF sumP
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_Icc] at he
  dsimp only
  split_ifs with h
  · rw [roleU_dist6 w 6 f e (by omega) le_rfl, pB_eval w 6 _ _ hb]
    rfl
  · rfl

theorem cMinus_eval (s : ℕ) : CE.eval (roleU w 6) (cMinus s) = minusS w s := by
  simp only [cMinus, CE.eval, PE.eval, PE.eval_ite, pDist, pPat_eval]
  rw [sum_dist6_eq w 6 s 1 31 le_rfl le_rfl]
  rfl

theorem mrole7_eval (r : Role) (_hr : r.alive 7 = true) : CE.eval (roleU w 6) (mrole7 r) = roleU w 7 r := by
  cases r with
  | dist f p =>
    show CE.eval (roleU w 6) (if p ≤ 31 then .leaf (.dist f p) else cDist7def f) = roleU w 7 (.dist f p)
    split_ifs with hp
    · show roleU w 6 (.dist f p) = roleU w 7 (.dist f p)
      rw [roleU_dist6 w 6 f p hp le_rfl, roleU_dist6 w 7 f p hp (by norm_num)]
    · simp only [cDist7def, CE.eval, PE.eval, pDist]
      rw [neg_one_mul, sum_dist6_eq w 6 f 1 31 le_rfl le_rfl]
      show andOut (-sumP (dist6 w f) 1 31) 0 =
        (if p ≤ 31 then (if 7 ≤ 5 then dist5 w f p else dist6 w f p) else dist7def w f)
      rw [if_neg hp]
      rfl
  | number s => exact cNumber_eval w s
  | minus s => exact cMinus_eval w s
  | value s i => exact cValF_eval w s (i / 4) (i % 4) (Nat.mod_lt _ (by norm_num))
  | has s => exact cHas_eval w s
  | _ => rfl

end vals

end TM.Parse.Sem.MM
