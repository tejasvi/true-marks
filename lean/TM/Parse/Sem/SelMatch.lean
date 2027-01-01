/-
TM.Parse.Sem.SelMatch: with the data match, the selection codes that layers 8 and 9 read are one-hot (`sel8`, `sel9` of
TM.Parse.IntChain.ChainOK), and the flag and selected place that `firedS` computes are the model's (lemma P, part P5).
-/
import TM.Parse.Sem.DataMatch
import TM.Parse.Sem.Sel

namespace TM.Parse.Sem

open TM.Parse

/-- the role of selection column i (i = 1..32) of slot s after layers 7 and 8 -/
def selRole (s i : ℕ) : Role := if s = 0 then (if i ≤ 31 then .bk i else .d0) else .dist s i

theorem selCols_lt : ∀ s < 14, ∀ c ∈ selCols.getD s [], c < 2560 := by decide

theorem selCols_len : ∀ s < 14, (selCols.getD s []).length = 32 := by decide

theorem role_sel7 : ∀ s < 14, ∀ i < 32, role 7 ((selCols.getD s []).getD i 0) = some (selRole s (i + 1)) := by
  decide +kernel

theorem role_sel8 : ∀ s < 14, 7 ≤ s → ∀ i < 32, role 8 ((selCols.getD s []).getD i 0) = some (selRole s (i + 1)) := by
  decide +kernel

theorem roleVal_sel (w : ℕ → Sym) (l : ℕ) (hl : 6 ≤ l) (s i : ℕ) : roleVal w l (selRole s i) = selVal w s i := by
  unfold selRole selVal
  by_cases h0 : s = 0
  · simp only [h0, if_true]
    split_ifs <;> rfl
  · simp only [h0, if_false, roleVal]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

theorem map_eq_range (xs : List ℕ) (f : ℕ → ℤ) :
    xs.map f = (List.range xs.length).map (fun i => f (xs.getD i 0)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map] at h1
    simp [List.getD_eq_getElem?_getD, h1]

/-- the selection codes of slot s as the integer row holds them are the model's -/
theorem selCodes_eq (w : ℕ → Sym) (z : ℕ → ℤ) (l : ℕ) (s : ℕ) (hs : s < 14)
    (hl : (l = 7) ∨ (l = 8 ∧ 7 ≤ s)) (hz : ∀ c, c < 2560 → z c = Mrow w l c) :
    (selCols.getD s []).map z = selVals w s := by
  rw [List.map_congr_left (fun c hc => hz c (selCols_lt s hs c hc)), map_eq_range, selCols_len s hs]
  unfold selVals
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hr : role l ((selCols.getD s []).getD i 0) = some (selRole s (i + 1)) := by
    rcases hl with rfl | ⟨rfl, h7⟩
    · exact role_sel7 s hs i hi
    · exact role_sel8 s hs h7 i hi
  unfold Mrow
  rw [hr]
  exact roleVal_sel w l (by omega) s (i + 1)

theorem selOK_of (w : ℕ → Sym) (z : ℕ → ℤ) (s : ℕ) (hs : s < 14) (h : (selCols.getD s []).map z = selVals w s) :
    SelOK z s := by
  obtain ⟨h01, hsum⟩ := selVals_onehot w s hs
  refine ⟨fun c hc => h01 (z c) (h ▸ List.mem_map_of_mem hc), ?_⟩
  rw [h, hsum]

/-- **sel8 and sel9 from the data match** -/
theorem sel_of_match (hm : DataMatch) (win : ℕ → ℕ) :
    (∀ s < 7, SelOK (zAt BsQ win 7) s) ∧ (∀ s, 7 ≤ s → s < 14 → SelOK (zAt BsQ win 8) s) := by
  refine ⟨fun s hs => ?_, fun s h7 hs => ?_⟩
  · exact selOK_of (symWin win) _ s (by omega)
      (selCodes_eq (symWin win) _ 7 s (by omega) (Or.inl rfl) (hm win 7 (by omega)))
  · exact selOK_of (symWin win) _ s hs
      (selCodes_eq (symWin win) _ 8 s hs (Or.inr ⟨rfl, h7⟩) (hm win 8 (by omega)))

/-- the flag and the selected place of IntModel on the integer row are the model's -/
theorem flag_selPlace_eq (w : ℕ → Sym) (z : ℕ → ℤ) (l s : ℕ) (hs : s < 14) (hl : (l = 7) ∨ (l = 8 ∧ 7 ≤ s))
    (hz : ∀ c, c < 2560 → z c = Mrow w l c) : flag z s = flagM w s ∧ selPlace z s = selM w s := by
  have h := selCodes_eq w z l s hs hl hz
  constructor
  · unfold flag flagM
    rw [← h, List.map_take]
  · unfold selPlace selM
    rw [← h, List.findIdx?_map]
    rfl

end TM.Parse.Sem
