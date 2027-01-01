/-
TM.Parse.Sem.MH9: the expressions and token forms of the roles after layers 8 and 9 (lemma P, part P5 (b)): the new name
flags and slot codes are token forms (TM.Parse.Sem.MH8), DB is the AND of slot 0's code bit and DF, every other role is carried.
`mrole8_eval`, `mrole9_eval` are the model lemmas of TM.Parse.Sem.DM3.dataStepH_of_tries for layers 8 and 9.
-/
import TM.Parse.Sem.MH8

open scoped BigOperators

namespace TM.Parse.Sem.MM

open TM.Parse TM.Parse.Sem

/-- the roles after layer 8 over the roles after layer 7 -/
def mrole8 : Role → CE
  | .name _ => .zero
  | .sc _ _ => .zero
  | r => .leaf r

/-- the token forms of layer 8: the name units of slots 0..6 -/
def mtok8 : Role → TF
  | .name s => if s ≤ 6 then mtokN s else []
  | .sc s b => if s ≤ 6 then mtokC s b else []
  | _ => []

/-- the roles after layer 9 over the roles after layer 8 -/
def mrole9 : Role → CE
  | .name s => if 7 ≤ s ∧ s < 14 then .zero else .leaf (.name s)
  | .sc s b => if 7 ≤ s ∧ s < 14 then .zero else .leaf (.sc s b)
  | .db b => .andC (.add (.lf (.sc 0 b)) (.lf .df)) 2
  | r => .leaf r

/-- the token forms of layer 9: the name units of slots 7..13 -/
def mtok9 : Role → TF
  | .name s => if 7 ≤ s ∧ s < 14 then mtokN s else []
  | .sc s b => if 7 ≤ s ∧ s < 14 then mtokC s b else []
  | _ => []

variable (w : ℕ → Sym)

theorem roleVal_78 (r : Role) : roleVal w 7 r = roleVal w 8 r := by
  cases r <;> simp [roleVal]

theorem roleVal_89 (r : Role) : roleVal w 8 r = roleVal w 9 r := by
  cases r <;> simp [roleVal]

variable (win : ℕ → ℕ)

theorem TF_nil (F : ℕ → ℕ → Bool) : TF.eval F [] = 0 := rfl

/-- **the model of layer 8** -/
theorem mrole8_eval (r : Role) (hr : r.alive 8 = true) :
    (scaleZ r : ℚ) * CE.eval (roleU (symWin win) 7) (mrole8 r) + TF.eval (Fsl win 7) (mtok8 r) =
      roleVal (symWin win) 8 r := by
  have hc : ∀ r : Role, (scaleZ r : ℚ) * CE.eval (roleU (symWin win) 7) (.leaf r) = roleVal (symWin win) 8 r := by
    intro r
    simp only [CE.eval]
    rw [← roleVal_78, roleVal_scale]
    push_cast
    ring
  cases r with
  | name s =>
    have hs : s ≤ 6 := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr with h
      · exact h
      · simp at hr
    simp only [mrole8, mtok8, if_pos hs, CE.eval, Int.cast_zero, mul_zero, zero_add]
    rw [tf_name win 7 s (by omega) (Or.inl rfl)]
    rfl
  | sc s b =>
    have hs : s ≤ 6 := by
      simp only [Role.alive, Role.life] at hr
      split_ifs at hr with h
      · exact h
      · simp at hr
    simp only [mrole8, mtok8, if_pos hs, CE.eval, Int.cast_zero, mul_zero, zero_add]
    rw [tf_sc win 7 s b (by omega) (Or.inl rfl)]
    rfl
  | _ => simp only [mrole8, mtok8, TF_nil, add_zero]; exact hc _

/-- **the model of layer 9** -/
theorem mrole9_eval (r : Role) (hr : r.alive 9 = true) :
    (scaleZ r : ℚ) * CE.eval (roleU (symWin win) 8) (mrole9 r) + TF.eval (Fsl win 8) (mtok9 r) =
      roleVal (symWin win) 9 r := by
  have hc : ∀ r : Role, (scaleZ r : ℚ) * CE.eval (roleU (symWin win) 8) (.leaf r) = roleVal (symWin win) 9 r := by
    intro r
    simp only [CE.eval]
    rw [← roleVal_89, roleVal_scale]
    push_cast
    ring
  cases r with
  | name s =>
    by_cases hs : 7 ≤ s ∧ s < 14
    · simp only [mrole9, mtok9, if_pos hs, CE.eval, Int.cast_zero, mul_zero, zero_add]
      rw [tf_name win 8 s hs.2 (Or.inr ⟨rfl, hs.1⟩)]
      rfl
    · simp only [mrole9, mtok9, if_neg hs, TF_nil, add_zero]
      exact hc _
  | sc s b =>
    by_cases hs : 7 ≤ s ∧ s < 14
    · simp only [mrole9, mtok9, if_pos hs, CE.eval, Int.cast_zero, mul_zero, zero_add]
      rw [tf_sc win 8 s b hs.2 (Or.inr ⟨rfl, hs.1⟩)]
      rfl
    · simp only [mrole9, mtok9, if_neg hs, TF_nil, add_zero]
      exact hc _
  | db b =>
    simp only [mrole9, mtok9, TF_nil, add_zero]
    show ((256 : ℤ) : ℚ) * ((dbM (symWin win) b : ℤ) : ℚ) = ((256 * dbM (symWin win) b : ℤ) : ℚ)
    push_cast
    ring
  | _ => simp only [mrole9, mtok9, TF_nil, add_zero]; exact hc _

end TM.Parse.Sem.MM
