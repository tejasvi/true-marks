/-
TM.Arith.Sem.PWrite: reading the write lists of TM.Arith.Spec (a1list, a2list) (part of lemma G's semantic chain).
* `coef_of_mem'`: with distinct columns, LinZ.coef gives the listed value of a listed column (Sums.coef_not_mem: 0 elsewhere).
* `a1cols`, `a2cols`: the columns of layers 13 and 14, independent of the codes, distinct, in Q4.colArith, off the interface
  columns, and disjoint.
* `z1_at`, `z1_off`, `z2_at`, `z2_off`, and the membership of every output in the lists.
* `valZ_eq`, `grpZ_eq`, `tZ_eq`, `digsum_eq`: Spec's field readers are those of TM.Arith.Sem.Fields.
-/
import TM.Arith.Spec
import TM.Arith.Sem.Fields

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-! ### LinZ.coef on lists with distinct columns -/

theorem coef_of_mem' : ∀ {l : LinZ}, (l.map (·.1)).Nodup → ∀ {c : ℕ} {v : ℤ}, (c, v) ∈ l → LinZ.coef l c = v
  | [], _, _, _, h => by simp at h
  | w :: ws, hnd, c, v, h => by
    simp only [LinZ.coef]
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      simp
    · have hc : w.1 ≠ c := by
        intro e
        apply hnd.1
        rw [e]
        exact List.mem_map.mpr ⟨(c, v), h1, rfl⟩
      rw [ite_eq_right hc]
      exact coef_of_mem' hnd.2 h1

/-! ### The columns of layers 13 and 14 -/

/-- the columns layer 13 writes -/
def a1cols : List ℕ :=
  ((List.range 8).flatMap fun i => (List.range (colXB.getD i []).length).map fun b => (colXB.getD i []).getD b 0) ++
    ((List.range 8).map fun i => colXX.getD i 0) ++ ((List.range 8).map fun i => colXL.getD i 0) ++
    ((List.range 8).map fun i => colZS.getD i 0) ++ [colTs1, colTs2, colTV1, colTV2, colZB] ++
    (cmpPairs.flatMap fun P => (List.range 5).flatMap fun g => [(P.2.2.getD g (0, 0)).1, (P.2.2.getD g (0, 0)).2])

/-- the columns layer 14 writes -/
def a2cols : List ℕ :=
  ((List.range 8).map fun i => colTP.getD i 0) ++ ((List.range 8).map fun i => colTS.getD i 0) ++
    [colLTV2s2, colLTV1s2, colLTs0s1, colGTs0s1, colEQs0s1, colCutP, colCutE, colCutR]

theorem a1list_fst (z : ℕ → ℤ) : (a1list z).map (·.1) = a1cols := by
  simp [a1list, a1cols, List.map_flatMap, Function.comp_def]

theorem a2list_fst (y : ℕ → ℤ) : (a2list y).map (·.1) = a2cols := by
  simp [a2list, a2cols, Function.comp_def]

theorem a1cols_nodup : a1cols.Nodup := by decide +kernel
theorem a2cols_nodup : a2cols.Nodup := by decide +kernel
theorem a1cols_arith : ∀ c ∈ a1cols, c ∈ Q4.colArith := by decide +kernel
theorem a2cols_arith : ∀ c ∈ a2cols, c ∈ Q4.colArith := by decide +kernel
theorem a2cols_not1 : ∀ c ∈ a2cols, c ∉ a1cols := by decide +kernel
theorem iface_not_a1 : ∀ c ∈ ifaceCols, c ∉ a1cols := by decide +kernel
theorem iface_not_a2 : ∀ c ∈ ifaceCols, c ∉ a2cols := by decide +kernel

theorem mem_a1cols {z : ℕ → ℤ} {c : ℕ} {v : ℤ} (h : (c, v) ∈ a1list z) : c ∈ a1cols := by
  rw [← a1list_fst z]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem mem_a2cols {y : ℕ → ℤ} {c : ℕ} {v : ℤ} (h : (c, v) ∈ a2list y) : c ∈ a2cols := by
  rw [← a2list_fst y]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

/-! ### What the layers leave in a column -/

theorem z1_at {z : ℕ → ℤ} {c : ℕ} {v : ℤ} (h : (c, v) ∈ a1list z) : z1 z c = z c + v := by
  unfold z1
  rw [coef_of_mem' (by rw [a1list_fst]; exact a1cols_nodup) h]

theorem z1_off {z : ℕ → ℤ} {c : ℕ} (h : c ∉ a1cols) : z1 z c = z c := by
  unfold z1
  rw [coef_not_mem (by rw [a1list_fst]; exact h), add_zero]

theorem z2_at {z : ℕ → ℤ} {c : ℕ} {v : ℤ} (h : (c, v) ∈ a2list (z1 z)) : z2 z c = z1 z c + v := by
  unfold z2
  rw [coef_of_mem' (by rw [a2list_fst]; exact a2cols_nodup) h]

theorem z2_off {z : ℕ → ℤ} {c : ℕ} (h : c ∉ a2cols) : z2 z c = z1 z c := by
  unfold z2
  rw [coef_not_mem (by rw [a2list_fst]; exact h), add_zero]

/-! ### Membership of the outputs -/

section mem
variable (z : ℕ → ℤ)

theorem mem_a1_xB {i : ℕ} (hi : i < 8) {b : ℕ} (hb : b < (colXB.getD i []).length) :
    ((colXB.getD i []).getD b 0, a1xB z (mods.getD i 0) b) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; left; left; left; left
  exact ⟨i, hi, b, hb, rfl⟩

theorem mem_a1_xX {i : ℕ} (hi : i < 8) : (colXX.getD i 0, a1xX z (mods.getD i 0)) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; left; left; left; right
  exact ⟨i, hi, rfl⟩

theorem mem_a1_xL {i : ℕ} (hi : i < 8) : (colXL.getD i 0, a1xL z (mods.getD i 0)) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; left; left; right
  exact ⟨i, hi, rfl⟩

theorem mem_a1_zs {i : ℕ} (hi : i < 8) : (colZS.getD i 0, a1zs z (mods.getD i 0)) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  left; left; right
  exact ⟨i, hi, rfl⟩

theorem mem_a1_t1 : (colTs1, a1t z (.slot 1)) ∈ a1list z := by unfold a1list; simp
theorem mem_a1_t2 : (colTs2, a1t z (.slot 2)) ∈ a1list z := by unfold a1list; simp
theorem mem_a1_tv1 : (colTV1, a1t z .v1) ∈ a1list z := by unfold a1list; simp
theorem mem_a1_tv2 : (colTV2, a1t z .v2) ∈ a1list z := by unfold a1list; simp
theorem mem_a1_zB : (colZB, a1zB z) ∈ a1list z := by unfold a1list; simp

theorem mem_a1_lt {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) {g : ℕ} (hg : g < 5) :
    ((P.2.2.getD g (0, 0)).1, a1lt z P.1 P.2.1 g) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons]
  right
  exact ⟨P, hP, g, hg, Or.inl rfl⟩

theorem mem_a1_eq {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) {g : ℕ} (hg : g < 5) :
    ((P.2.2.getD g (0, 0)).2, a1eq z P.1 P.2.1 g) ∈ a1list z := by
  unfold a1list
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons]
  right
  exact ⟨P, hP, g, hg, Or.inr (Or.inl rfl)⟩

theorem mem_a2_tp (y : ℕ → ℤ) {i : ℕ} (hi : i < 8) : (colTP.getD i 0, a2tp y i) ∈ a2list y := by
  unfold a2list
  simp only [List.mem_append, List.mem_map, List.mem_range]
  left; left
  exact ⟨i, hi, rfl⟩

theorem mem_a2_ts (y : ℕ → ℤ) {i : ℕ} (hi : i < 8) : (colTS.getD i 0, a2ts y i) ∈ a2list y := by
  unfold a2list
  simp only [List.mem_append, List.mem_map, List.mem_range]
  left; right
  exact ⟨i, hi, rfl⟩

theorem mem_a2_LTV2 (y : ℕ → ℤ) : (colLTV2s2, a2LT y colCmpV2s2) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_LTV1 (y : ℕ → ℤ) : (colLTV1s2, a2LT y colCmpV1s2) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_LTs0 (y : ℕ → ℤ) : (colLTs0s1, a2LT y colCmps0s1) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_GT (y : ℕ → ℤ) : (colGTs0s1, a2GT y colCmps0s1) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_EQ (y : ℕ → ℤ) : (colEQs0s1, a2EQ y colCmps0s1) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_cutP (y : ℕ → ℤ) : (colCutP, a2cut y colTs1) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_cutE (y : ℕ → ℤ) : (colCutE, a2cut y colTV1) ∈ a2list y := by unfold a2list; simp
theorem mem_a2_cutR (y : ℕ → ℤ) : (colCutR, a2cut y colTV2) ∈ a2list y := by unfold a2list; simp

end mem

/-! ### Spec's field readers are those of Fields -/

theorem valZ_eq (z : ℕ → ℤ) (F : Fld) : valZ z F = fval F.bitCol z := rfl
theorem grpZ_eq (z : ℕ → ℤ) (F : Fld) (g : ℕ) : grpZ z F g = grpz F.bitCol z g := rfl
theorem tZ_eq (z : ℕ → ℤ) (F : Fld) : tZ z F = tlz F.bitCol z := rfl
theorem digsum_eq (z : ℕ → ℤ) (F : Fld) : ∑ i ∈ Finset.range 9, digZ z F i = digsum F.bitCol z := rfl

/-- the moduli in index order -/
theorem mods_mem : ∀ i < 8, mods.getD i 0 ∈ moduli := by decide
theorem mods_pos : ∀ i < 8, 0 < mods.getD i 0 := by decide
theorem mods_odd : ∀ i < 8, mods.getD i 0 % 2 = 1 := by decide

end TM.Arith.Sem
