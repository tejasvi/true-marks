/-
TM.Arith.Units13: the units of layer 13 at the codes of a MARK row (`UnitsOK`), for a line the interface holds and for
one it does not hold, and the row after layer 13 (`out13`).
-/
import TM.Arith.Layer13

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### The facts that make a unit exact, with a selector of size at most 2 -/

theorem unitAt_of2 {u : UnitP} {z : ℕ → ℤ} {M S : ℤ} (hsz : sizeTest M u = true) (hG : incB u.gl = true)
    (hU : incB u.ul = true) (hzG : ∀ e ∈ u.gl, |zz z e.1| ≤ max M 1) (hzU : ∀ e ∈ u.ul, |zz z e.1| ≤ max M 1)
    (hg : gN u z ≤ 255) (hu : uN u z = S) (hS : |S| ≤ 256) (hS2 : 0 < gN u z → |S| ≤ 2) : UnitAt u z := by
  unfold sizeTest at hsz
  simp only [Bool.and_eq_true] at hsz
  refine ⟨sizeB_sum hsz.1 hG _ hzG, sizeB_sum hsz.2 hU _ hzU, by linarith, ⟨S, 0, by rw [hu]; simp, hS, by norm_num⟩,
    fun hpos => ?_⟩
  have h2 := hS2 hpos
  rw [hu]
  generalize gN u z = g at hpos hg ⊢
  by_cases h1 : |S| ≤ 1
  · refine ⟨g * S, 0, by simp, ?_, by norm_num⟩
    rw [abs_mul, abs_of_pos hpos]
    nlinarith [abs_nonneg S]
  · have hS' : S = 2 ∨ S = -2 := by
      rcases abs_le.mp h2 with ⟨a, b⟩
      have : ¬ (-1 ≤ S ∧ S ≤ 1) := fun h => h1 (abs_le.mpr h)
      omega
    rcases hS' with rfl | rfl
    · exact ⟨g, 1, by ring, by rw [abs_of_pos hpos]; linarith, by norm_num⟩
    · exact ⟨-g, 1, by ring, by rw [abs_neg, abs_of_pos hpos]; linarith, by norm_num⟩

theorem table_unitAt2 {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) (z : ℕ → ℤ)
    (hM : ∀ t ∈ T.sk, |z t.col| ≤ M) (hMs : ∀ e ∈ T.sel, |z e.1| ≤ M) (hS : |T.sc + colSum T.sel z| ≤ 256)
    (hgate : ∀ x ∈ T.rows, gN x.1 z ≤ 255 ∧ (0 < gN x.1 z → |T.sc + colSum T.sel z| ≤ 2)) :
    ∀ u ∈ T.units, UnitAt u z := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  intro u hu
  rw [← units_rows hl1 hl2] at hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  have hrow := hok.rows x hx
  unfold rowTest at hrow
  obtain ⟨hcg, hcu, _, hwg, _, _, hwu, _⟩ := unitOK_parts hrow
  have hz1 : ∀ c, anc c = true → |zz z c| ≤ max M 1 := fun c hc => by
    simp only [zz, hc, if_true, abs_one]; exact le_max_right _ _
  refine unitAt_of2 (hok.sizes x.1 (by rw [← units_rows hl1 hl2]; exact List.mem_map_of_mem hx)) hcg hcu ?_ ?_
    (hgate x hx).1 (unit_forms hok hx z).2.1 hS (hgate x hx).2
  · intro e he
    cases hc : anc e.1
    · have hm : e ∈ nonAnc x.1.gl := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 17 _ _ hwg e hm
      unfold gExp at h1
      simp only [List.map_map, List.mem_map, Function.comp] at h1
      obtain ⟨t, ht, htc⟩ := h1
      simp only [zz, hc, Bool.false_eq_true, if_false]
      rw [← htc]
      exact (hM t ht).trans (le_max_left _ _)
    · exact hz1 _ hc
  · intro e he
    cases hc : anc e.1
    · have hm : e ∈ nonAnc x.1.ul := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 10 _ _ hwu e hm
      simp only [List.mem_map] at h1
      obtain ⟨e', he', he1⟩ := h1
      simp only [zz, hc, Bool.false_eq_true, if_false]
      rw [← he1]
      exact (hMs e' he').trans (le_max_left _ _)
    · exact hz1 _ hc

/-! ### The selectors of layer 13 -/

/-- the selector of x_L for slot 1: minus the flags of an exact division, // and % -/
def xLs1Sel : LinZ := [(cForm .exact, -1), (cForm .quot, -1), (cForm .rem, -1)]

/-- the selector is at most 2 in size at codes 0 or 1, or it is x_L's selector for slot 1 -/
def selOK (T : RampT) : Bool :=
  (intLeB (-2) (T.sc + (T.sel.map fun e => min e.2 0).sum) && intLeB (T.sc + (T.sel.map fun e => max e.2 0).sum) 2) ||
  (izero T.sc && linEqB 0 T.sel xLs1Sel && linOK T.sel && linOK xLs1Sel)

/-- the selector is at most 4 in size at codes 0 or 1 -/
def selB (T : RampT) : Bool := intLeB (iabs T.sc + (T.sel.map fun e => iabs e.2).sum) 4

theorem selOK13 : tables13.all (fun T => selOK T && selB T) = true := by decide +kernel

theorem eval_bin_range (z : ℕ → ℤ) : ∀ (l : LinZ), (∀ e ∈ l, z e.1 = 0 ∨ z e.1 = 1) →
    (l.map fun e => min e.2 0).sum ≤ LinZ.eval l z ∧ LinZ.eval l z ≤ (l.map fun e => max e.2 0).sum
  | [], _ => by simp [LinZ.eval]
  | e :: l, h => by
    obtain ⟨ih1, ih2⟩ := eval_bin_range z l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [eval_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases h e List.mem_cons_self with h0 | h0 <;> rw [h0] <;> constructor <;>
      linarith [min_le_left e.2 0, min_le_right e.2 0, le_max_left e.2 0, le_max_right e.2 0]

theorem eval_bin_abs (z : ℕ → ℤ) : ∀ (l : LinZ), (∀ e ∈ l, z e.1 = 0 ∨ z e.1 = 1) →
    |LinZ.eval l z| ≤ (l.map fun e => iabs e.2).sum
  | [], _ => by simp [LinZ.eval]
  | e :: l, h => by
    have ih := eval_bin_abs z l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [eval_cons, List.map_cons, List.sum_cons, iabs_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rcases h e List.mem_cons_self with h0 | h0 <;> rw [h0] <;> simp

/-- the selector of a table of layer 13 at codes 0 or 1 on its columns -/
theorem sel_bin {T : RampT} (hT : T ∈ tables13) {z : ℕ → ℤ} (hb : ∀ e ∈ T.sel, z e.1 = 0 ∨ z e.1 = 1) :
    |T.sc + colSum T.sel z| ≤ 4 := by
  have h := List.all_eq_true.mp selOK13 T hT
  simp only [Bool.and_eq_true] at h
  have hB := intLeB_iff.mp h.2
  obtain ⟨hs, _⟩ := headOK_parts (allOK_mem allOK13 T hT).head
  obtain ⟨_, _, _, _, _, _, hnds, hsel, _⟩ := skOK_parts hs
  rw [colSum_eval hnds (fun e he => (hsel e he).1)]
  refine (abs_add_le _ _).trans ?_
  have := eval_bin_abs z T.sel hb
  rw [iabs_eq] at hB
  linarith

/-- the selector of a table of layer 13 at the codes of a line the interface holds: at most 2 in size -/
theorem sel_held {T : RampT} (hT : T ∈ tables13) {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}
    (hz : IfaceZ L lk z) (hb : ∀ e ∈ T.sel, z e.1 = 0 ∨ z e.1 = 1) : |T.sc + colSum T.sel z| ≤ 2 := by
  have h := List.all_eq_true.mp selOK13 T hT
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, _⟩ := headOK_parts (allOK_mem allOK13 T hT).head
  obtain ⟨_, _, _, _, _, _, hnds, hsel, _⟩ := skOK_parts hs
  rw [colSum_eval hnds (fun e he => (hsel e he).1)]
  unfold selOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h.1 with ⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · obtain ⟨r1, r2⟩ := eval_bin_range z T.sel hb
    have a1 := intLeB_iff.mp h1
    have a2 := intLeB_iff.mp h2
    rw [abs_le]; constructor <;> linarith
  · rw [izero_iff.mp h1, zero_add, linEqB_eval0 h3 h4 h2 z]
    unfold xLs1Sel
    simp only [eval_cons, eval_nil, hz.form]
    rw [abs_le]
    cases lineForm L <;> simp

end TM.Arith
