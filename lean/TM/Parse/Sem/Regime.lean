/-
TM.Parse.Sem.Regime: the regime of the integer model in the parse layers 1-9 at every MARK (lemma P, part P5: RegimeAll).

`StepExact l`: at the model's row after layer l, the integer model's step of layer l + 1 (TM.Parse.IntModel.stepI, a rational
number) is the model's row after layer l + 1 (what the data match of the layer proves before rounding).  From the nine steps
follow the data match (`dataMatch_of_exact`) and the regime (`regimeAll`):
* the gates and copies by the classes of the columns before the layer (TM.Parse.Sem.RegIv, RegChk, and the kernel checks of
  RegL01 .. RegL09); the gates of layer 4 that need more than the classes by the model lemmas: the 36 erasures of V1 on
  fLt + fGt <= 1 (ltgt_eq), the two units of T_OTH1 on cnt 4 + cnt 5 + cnt 6 + cnt 7 <= opmN <= 31 (cnt_ops_le);
* the sizes, the budget and the veto of the new row by the classes after the layer (RegMasks);
* the new row's whole numbers by StepExact.
-/
import TM.Parse.Sem.StepExact
import TM.Parse.Sem.RegL01
import TM.Parse.Sem.RegL02
import TM.Parse.Sem.RegL03
import TM.Parse.Sem.RegL04
import TM.Parse.Sem.RegL05
import TM.Parse.Sem.RegL06
import TM.Parse.Sem.RegL07
import TM.Parse.Sem.RegL08
import TM.Parse.Sem.RegL09

set_option maxRecDepth 100000

namespace TM.Parse.Sem

open TM.Parse Cert

/-- **the regime of one layer**, from its checks, its exact step and the data match -/
theorem regime_of {l : ℕ} {M M' : Cls} {A H : ℕ} {X : List (List (ℕ × ℕ) × ℤ)} (hD : RegData (BsQ l) M A H X)
    (hc : clsChk M l = true) (hc' : clsChk M' (l + 1) = true) (hs : smallChk M M' = true) (hb : budgetChk M' = true)
    (hst : StepExact l) (hm : DataMatch) (hl : l < 9) (win : ℕ → ℕ)
    (hX : ∀ t ∈ X, (128 : ℤ) ∣ gateZ t.1 (zAt BsQ win l) ∧ gateZ t.1 (zAt BsQ win l) ≤ t.2) :
    Regime (BsQ l) Models.Qwen3_4B.vq (zAt BsQ win l) (firedAt win l (zAt BsQ win l)) (zAt BsQ win (l + 1)) := by
  have hz : ∀ c, c < 2560 → inIv (cCls M c) (zAt BsQ win l c) := fun c hc0 => by
    rw [hm win l (by omega) c hc0]; exact mrow_in _ hc c
  have hz' : ∀ c, c < 2560 → inIv (cCls M' c) (zAt BsQ win (l + 1) c) := fun c hc0 => by
    rw [hm win (l + 1) (by omega) c hc0]; exact mrow_in _ hc' c
  exact {
    gate := fun j _ hj => (gate_copy_of_chk hD hz hX j hj).1
    copy := fun j _ hj hu => (gate_copy_of_chk hD hz hX j hj).2 hu
    step := fun c hc0 => by
      rw [hm win (l + 1) (by omega) c hc0]
      exact (hst win (fun c' hc1 => hm win l (by omega) c' hc1) c hc0).symm
    small := fun c hc0 => small_of_chk hs hz hz' c hc0
    veto := fun c hc0 hv => by
      rw [hm win (l + 1) (by omega) c hc0]
      exact mrow_veto TM.Parse.Sem.veto _ _ c hv
    budget := budget_of_chk hb hz' }

/-! ## The gates of layer 4 that need the model -/

theorem mrow_at {w : ℕ → Sym} {l c : ℕ} {r : Role} (h : role l c = some r) : Mrow w l c = roleVal w l r := by
  unfold Mrow; rw [h]

theorem role_1604 : role 3 1604 = some (.form 6) := by decide +kernel
theorem role_2425 : role 3 2425 = some (.form 7) := by decide +kernel
theorem role_1497 : role 3 1497 = some (.scr 6) := by decide +kernel
theorem role_1593 : role 3 1593 = some (.scr 7) := by decide +kernel
theorem role_1854 : role 3 1854 = some (.scr 8) := by decide +kernel
theorem role_2249 : role 3 2249 = some (.scr 9) := by decide +kernel

theorem opmN_le (w : ℕ → Sym) : opmN w ≤ 31 := by
  unfold opmN
  have h := Finset.card_filter_le (Finset.Icc 1 31) (opmP w)
  simpa using h

theorem coef_m128 : coefAt 1 49408 = -128 := by decide +kernel
theorem coef_m384 : coefAt 1 49600 = -384 := by decide +kernel
theorem coef_256 (c : ℕ) (hc : c ∉ anc) : coefAt c 18560 = 256 := by
  unfold coefAt; rw [if_neg hc]; decide +kernel
theorem coef_512 (c : ℕ) (hc : c ∉ anc) : coefAt c 18688 = 512 := by
  unfold coefAt; rw [if_neg hc]; decide +kernel

theorem gT1 (z : ℕ → ℤ) : gateZ [(1, 49408), (1604, 18560), (2425, 18560)] z = -128 + 256 * z 1604 + 256 * z 2425 := by
  have m1 : (1 : ℕ) ∈ anc := by decide
  have m2 : (1604 : ℕ) ∉ anc := by decide
  have m3 : (2425 : ℕ) ∉ anc := by decide
  simp only [gateZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_pos m1, if_neg m2, if_neg m3,
    coef_m128, coef_256 1604 m2, coef_256 2425 m3]
  ring

theorem gT2 (z : ℕ → ℤ) (b : ℕ) (k : ℤ) (hb : coefAt 1 b = k) :
    gateZ [(1, b), (1497, 18688), (1593, 18688), (1854, 18688), (2249, 18688)] z =
      k + 512 * (z 1497 + z 1593 + z 1854 + z 2249) := by
  have m1 : (1 : ℕ) ∈ anc := by decide
  have m2 : (1497 : ℕ) ∉ anc := by decide
  have m3 : (1593 : ℕ) ∉ anc := by decide
  have m4 : (1854 : ℕ) ∉ anc := by decide
  have m5 : (2249 : ℕ) ∉ anc := by decide
  simp only [gateZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_pos m1, if_neg m2, if_neg m3, if_neg m4,
    if_neg m5, hb, coef_512 1497 m2, coef_512 1593 m3, coef_512 1854 m4, coef_512 2249 m5]
  ring

/-- **the listed gate rows of layer 4 at the row after layer 3**: the erasures of V1 (gate -128 + 256 (fLt + fGt)) and the two
units of T_OTH1 (gate -128 or -384 + 512 (cnt 4 + cnt 5 + cnt 6 + cnt 7)) -/
theorem hX4 (hm : DataMatch) (win : ℕ → ℕ) :
    ∀ t ∈ RegL04.X, (128 : ℤ) ∣ gateZ t.1 (zAt BsQ win 3) ∧ gateZ t.1 (zAt BsQ win 3) ≤ t.2 := by
  have hz : ∀ c, c < 2560 → zAt BsQ win 3 c = Mrow (symWin win) 3 c := fun c hc => hm win 3 (by norm_num) c hc
  have e1604 : zAt BsQ win 3 1604 = fLt (symWin win) := by rw [hz 1604 (by norm_num)]; exact mrow_at role_1604
  have e2425 : zAt BsQ win 3 2425 = fGt (symWin win) := by rw [hz 2425 (by norm_num)]; exact mrow_at role_2425
  have e1497 : zAt BsQ win 3 1497 = cnt (symWin win) 4 := by rw [hz 1497 (by norm_num)]; exact mrow_at role_1497
  have e1593 : zAt BsQ win 3 1593 = cnt (symWin win) 5 := by rw [hz 1593 (by norm_num)]; exact mrow_at role_1593
  have e1854 : zAt BsQ win 3 1854 = cnt (symWin win) 6 := by rw [hz 1854 (by norm_num)]; exact mrow_at role_1854
  have e2249 : zAt BsQ win 3 2249 = cnt (symWin win) 7 := by rw [hz 2249 (by norm_num)]; exact mrow_at role_2249
  have hlg := ltgt_eq (symWin win)
  have hl1 := bI_le_one (fLtP (symWin win) ∨ fGtP (symWin win))
  have hS : cnt (symWin win) 4 + cnt (symWin win) 5 + cnt (symWin win) 6 + cnt (symWin win) 7 ≤ 31 := by
    rw [cnt_eqN _ 4 (by norm_num), cnt_eqN _ 5 (by norm_num), cnt_eqN _ 6 (by norm_num), cnt_eqN _ 7 (by norm_num)]
    have := (cnt_ops_le (symWin win)).trans (opmN_le (symWin win))
    exact_mod_cast this
  intro t ht
  simp only [RegL04.X, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · dsimp only
    rw [gT1, e1604, e2425]
    refine ⟨⟨2 * (fLt (symWin win) + fGt (symWin win)) - 1, by ring⟩, ?_⟩
    linarith
  · dsimp only
    rw [gT2 _ 49408 (-128) coef_m128, e1497, e1593, e1854, e2249]
    refine ⟨⟨4 * (cnt (symWin win) 4 + cnt (symWin win) 5 + cnt (symWin win) 6 + cnt (symWin win) 7) - 1, by ring⟩, ?_⟩
    linarith
  · dsimp only
    rw [gT2 _ 49600 (-384) coef_m384, e1497, e1593, e1854, e2249]
    refine ⟨⟨4 * (cnt (symWin win) 4 + cnt (symWin win) 5 + cnt (symWin win) 6 + cnt (symWin win) 7) - 3, by ring⟩, ?_⟩
    linarith

theorem noX {X : List (List (ℕ × ℕ) × ℤ)} (h : X = []) (z : ℕ → ℤ) :
    ∀ t ∈ X, (128 : ℤ) ∣ gateZ t.1 z ∧ gateZ t.1 z ≤ t.2 := by
  subst h; intro t ht; simp at ht

/-- **the regime of the integer model in the parse layers 1-9** at every MARK, from the nine exact steps -/
theorem regimeAll (h : ∀ l, l < 9 → StepExact l) : RegimeAll Models.Qwen3_4B.vq := by
  have hm := dataMatch_of_exact h
  intro win l hl
  interval_cases l
  · exact regime_of RegL01.data cls0 cls1 small0 budget1 (h 0 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL02.data cls1 cls2 small1 budget2 (h 1 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL03.data cls2 cls3 small2 budget3 (h 2 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL04.data cls3 cls4 small3 budget4 (h 3 (by norm_num)) hm (by norm_num) win (hX4 hm win)
  · exact regime_of RegL05.data cls4 cls5 small4 budget5 (h 4 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL06.data cls5 cls6 small5 budget6 (h 5 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL07.data cls6 cls7 small6 budget7 (h 6 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL08.data cls7 cls8 small7 budget8 (h 7 (by norm_num)) hm (by norm_num) win (noX rfl _)
  · exact regime_of RegL09.data cls8 cls9 small8 budget9 (h 8 (by norm_num)) hm (by norm_num) win (noX rfl _)

end TM.Parse.Sem
