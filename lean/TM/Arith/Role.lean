/-
TM.Arith.Role: from what a table writes to the Spec's terms.
* `linEqB`: two forms agree coefficient by coefficient, modulo m (exactly for m = 0); `linEqB_eval`;
* the Spec's forms as lists: `digLin`, `valLin`, `tailLin`, `digSumLin`, `grpDiffLin`, with their values;
* `writes`, `sum_filter_writes`, `tabSum_not_writes`: only the tables that list a column write into it;
* `roleB`, `role_write`: a table whose argument, selector and output are as stated writes S f(Z) with Z congruent to
  the stated form.
-/
import TM.Arith.A3
import TM.Arith.Role14

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

-- the decidable equality of Fn comes from TM.Arith.Role14

/-! ### Outputs -/

theorem outAt_mem_nd : ∀ {l : List (ℕ × Fn)}, (l.map (·.1)).Nodup → ∀ {e : ℕ × Fn}, e ∈ l → ∀ v, outAt l e.1 v = e.2.eval v
  | [], _, _, he, _ => absurd he List.not_mem_nil
  | e' :: l, hnd, e, he, v => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [outAt]
    rcases List.mem_cons.mp he with rfl | he'
    · rw [if_pos rfl]
    · have hne : e'.1 ≠ e.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem he')
      rw [if_neg hne]
      exact outAt_mem_nd hnd.2 he' v

theorem outAt_not_mem : ∀ {l : List (ℕ × Fn)} {o : ℕ}, o ∉ l.map (·.1) → ∀ v, outAt l o v = 0
  | [], _, _, _ => rfl
  | e :: l, o, h, v => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [outAt]
    rw [if_neg (fun h' => h.1 h'.symm)]
    exact outAt_not_mem h.2 v

/-! ### Forms that agree coefficient by coefficient -/

/-- the coefficients of l1 and l2 agree modulo m (exactly for m = 0) at every column of either -/
def linEqB (m : ℤ) (l1 l2 : LinZ) : Bool :=
  l1.all (fun e => izero ((e.2 - LinZ.coef l2 e.1) % m)) && l2.all (fun e => izero ((LinZ.coef l1 e.1 - e.2) % m))

/-- a form's columns are distinct and below 2560 -/
def linOK (l : LinZ) : Bool := nodupB (l.map (·.1)) && l.all (fun e => Nat.blt e.1 dq)

theorem linOK_spec {l : LinZ} (h : linOK l = true) : (l.map (·.1)).Nodup ∧ ∀ e ∈ l, e.1 < dq := by
  unfold linOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨nodupB_spec _ h.1, fun e he => nblt_iff.mp (h.2 e he)⟩

theorem linEqB_coef {m : ℤ} {l1 l2 : LinZ} (h1 : (l1.map (·.1)).Nodup) (h2 : (l2.map (·.1)).Nodup)
    (h : linEqB m l1 l2 = true) (c : ℕ) : m ∣ LinZ.coef l1 c - LinZ.coef l2 c := by
  unfold linEqB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  by_cases hc1 : c ∈ l1.map (·.1)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc1
    rw [coef_of_mem_nodup h1 he]
    exact Int.dvd_of_emod_eq_zero (izero_iff.mp (h.1 e he))
  · by_cases hc2 : c ∈ l2.map (·.1)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc2
      rw [coef_of_mem_nodup h2 he]
      exact Int.dvd_of_emod_eq_zero (izero_iff.mp (h.2 e he))
    · rw [coef_not_mem hc1, coef_not_mem hc2, sub_zero]
      exact dvd_zero m

theorem linEqB_eval {m : ℤ} {l1 l2 : LinZ} (hl1 : linOK l1 = true) (hl2 : linOK l2 = true) (h : linEqB m l1 l2 = true)
    (z : ℕ → ℤ) : m ∣ LinZ.eval l1 z - LinZ.eval l2 z := by
  obtain ⟨n1, t1⟩ := linOK_spec hl1
  obtain ⟨n2, t2⟩ := linOK_spec hl2
  rw [← colSum_eval n1 t1, ← colSum_eval n2 t2]
  unfold colSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro c _
  rw [← sub_mul]
  exact Dvd.dvd.mul_right (linEqB_coef n1 n2 h c.val) _

theorem linEqB_eval0 {l1 l2 : LinZ} (hl1 : linOK l1 = true) (hl2 : linOK l2 = true) (h : linEqB 0 l1 l2 = true)
    (z : ℕ → ℤ) : LinZ.eval l1 z = LinZ.eval l2 z := by
  have := linEqB_eval hl1 hl2 h z
  rw [zero_dvd_iff, sub_eq_zero] at this
  exact this

theorem balZ_congr {m : ℕ} {v w : ℤ} (h : (m : ℤ) ∣ v - w) : balZ m v = balZ m w := by
  have h2 : v % (m : ℤ) = w % (m : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  unfold balZ
  rw [h2]

/-! ### The Spec's forms as lists -/

/-- a times digit j of the field F -/
def digLin (F : Fld) (j : ℕ) (a : ℤ) : LinZ :=
  if h : j < 9 then [(F.bitCol ⟨j, h⟩ 0, a), (F.bitCol ⟨j, h⟩ 1, 2 * a), (F.bitCol ⟨j, h⟩ 2, 4 * a), (F.bitCol ⟨j, h⟩ 3, 8 * a)]
  else []

theorem eval_digLin (F : Fld) (j : ℕ) (a : ℤ) (z : ℕ → ℤ) : LinZ.eval (digLin F j a) z = a * digZ z F j := by
  unfold digLin digZ
  split_ifs with h
  · simp only [eval_cons, eval_nil]
    ring
  · simp [eval_nil]

theorem eval_flatMap {α : Type} (f : α → LinZ) (z : ℕ → ℤ) : ∀ (l : List α),
    LinZ.eval (l.flatMap f) z = (l.map fun x => LinZ.eval (f x) z).sum
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, eval_append, eval_flatMap f z l, List.map_cons, List.sum_cons]

theorem sum_range_list (f : ℕ → ℤ) : ∀ n, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_list f n, Finset.sum_range_succ]
    simp

/-- the number field F holds -/
def valLin (F : Fld) : LinZ := (List.range 9).flatMap fun j => digLin F j (10 ^ j)

theorem eval_valLin (F : Fld) (z : ℕ → ℤ) : LinZ.eval (valLin F) z = valZ z F := by
  unfold valLin valZ
  rw [eval_flatMap]
  simp only [eval_digLin]
  exact sum_range_list (fun j => 10 ^ j * digZ z F j) 9

/-- the sum of the digits of F at positions j + 1 .. 8 -/
def tailLin (F : Fld) (j : ℕ) : LinZ := (List.range (8 - j)).flatMap fun k => digLin F (j + 1 + k) 1

theorem eval_tailLin (F : Fld) (j : ℕ) (z : ℕ → ℤ) :
    LinZ.eval (tailLin F j) z = ∑ i ∈ Finset.Ico (j + 1) 9, digZ z F i := by
  unfold tailLin
  rw [eval_flatMap]
  simp only [eval_digLin, one_mul]
  rw [sum_range_list (fun k => digZ z F (j + 1 + k)) (8 - j), Finset.sum_Ico_eq_sum_range,
    show 9 - (j + 1) = 8 - j by omega]

/-- the sum of the digits of F -/
def digSumLin (F : Fld) : LinZ := (List.range 9).flatMap fun i => digLin F i 1

theorem eval_digSumLin (F : Fld) (z : ℕ → ℤ) : LinZ.eval (digSumLin F) z = ∑ i ∈ Finset.range 9, digZ z F i := by
  unfold digSumLin
  rw [eval_flatMap]
  simp only [eval_digLin, one_mul]
  exact sum_range_list (fun i => digZ z F i) 9

/-- digit group g of U minus that of W -/
def grpDiffLin (U W : Fld) (g : ℕ) : LinZ :=
  digLin U (2 * g) 1 ++ digLin U (2 * g + 1) 10 ++ digLin W (2 * g) (-1) ++ digLin W (2 * g + 1) (-10)

theorem eval_grpDiffLin (U W : Fld) (g : ℕ) (z : ℕ → ℤ) :
    LinZ.eval (grpDiffLin U W g) z = grpZ z U g - grpZ z W g := by
  unfold grpDiffLin grpZ
  simp only [eval_append, eval_digLin]
  ring

/-! ### Which tables write a column -/

/-- the table lists column o among its outputs -/
def writes (o : ℕ) (T : RampT) : Bool := T.outs.any fun e => Nat.beq e.1 o

theorem sum_filter_writes {f : RampT → ℤ} (o : ℕ) : ∀ (l : List RampT), (∀ T ∈ l, writes o T = false → f T = 0) →
    (l.map f).sum = ((l.filter (writes o)).map f).sum
  | [], _ => rfl
  | T :: l, h => by
    have ih := sum_filter_writes o l (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    rw [List.filter_cons]
    by_cases hT : writes o T = true
    · rw [if_pos hT, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    · have h0 : writes o T = false := by simpa using hT
      rw [if_neg hT, List.map_cons, List.sum_cons, h T List.mem_cons_self h0, zero_add, ih]

theorem not_writes {o : ℕ} {T : RampT} (h : writes o T = false) : o ∉ T.outs.map (·.1) := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  unfold writes at h
  rw [List.any_eq_false] at h
  exact h e he (Nat.beq_refl e.1)

theorem colSum_nil (z : ℕ → ℤ) : colSum [] z = 0 := by
  unfold colSum
  simp [LinZ.coef]

/-- a table that does not list column o writes nothing there -/
theorem tabSum_not_writes {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) (z : ℕ → ℤ)
    (hdom : ∀ b ∈ T.blocks, b.holds z) (hwf : T.guarded = true → z wfc = 1) (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1)
    {o : ℕ} (h : writes o T = false) : tabSum eo T z o = 0 := by
  rw [table_on hok z hdom hwf hkb o, outAt_not_mem (not_writes h)]
  simp

/-! ### The role of a table -/

/-- a table with argument congruent modulo m (exactly for m = 0) to lin, selector sel and constant sc, with (o, f) among
its outputs (distinct columns), and no kill form -/
def roleB (T : RampT) (m : ℤ) (lin sel : LinZ) (sc : ℤ) (o : ℕ) (f : Fn) : Bool :=
  linEqB m T.arg lin && linOK lin && linEqB 0 T.sel sel && linOK sel && intEqB T.sc sc &&
  T.outs.contains (o, f) && nodupB (T.outs.map (·.1)) && T.kill.isEmpty && izero T.kc

/-- **what a table with a role writes** into column o: S f(Z), S the stated selector and Z congruent to the stated form -/
theorem role_write {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {m : ℤ} {lin sel : LinZ} {sc : ℤ}
    {o : ℕ} {f : Fn} (hr : roleB T m lin sel sc o f = true) (z : ℕ → ℤ) (hdom : ∀ b ∈ T.blocks, b.holds z)
    (hwf : T.guarded = true → z wfc = 1) :
    tabSum eo T z o = (sc + LinZ.eval sel z) * f.eval (colSum T.arg z) ∧ m ∣ colSum T.arg z - LinZ.eval lin z := by
  unfold roleB at hr
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hr
  obtain ⟨hs, ha, _, _, _⟩ := headOK_parts hok.head
  obtain ⟨hnd, hlt, _, _⟩ := argOK_parts ha
  obtain ⟨_, _, _, _, _, _, hnds, hsel, _⟩ := skOK_parts hs
  have hargOK : linOK T.arg = true := by
    unfold linOK
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun e he => nblt_iff.mpr (hlt e he)⟩
    cases hb : nodupB (T.arg.map (·.1))
    · exfalso
      have key : ∀ l : List ℕ, l.Nodup → nodupB l = true := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.nodup_cons] at hl
          simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
          refine ⟨fun y hy hxy => hl.1 ?_, ih hl.2⟩
          rw [nbeq_iff.mp hxy]; exact hy
      rw [key _ hnd] at hb
      exact absurd hb (by decide)
    · rfl
  have hselOK : linOK T.sel = true := by
    unfold linOK
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun e he => nblt_iff.mpr (hsel e he).1⟩
    have key : ∀ l : List ℕ, l.Nodup → nodupB l = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.nodup_cons] at hl
        simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
        refine ⟨fun y hy hxy => hl.1 ?_, ih hl.2⟩
        rw [nbeq_iff.mp hxy]; exact hy
    exact key _ hnds
  have hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1 := by
    intro e he; rw [h8] at he; exact absurd he List.not_mem_nil
  have hsel' : colSum T.sel z = LinZ.eval sel z := by
    rw [colSum_eval (linOK_spec hselOK).1 (linOK_spec hselOK).2]
    exact linEqB_eval0 hselOK h4 h3 z
  refine ⟨?_, ?_⟩
  · rw [table_on hok z hdom hwf hkb o, h8, colSum_nil, izero_iff.mp h9, neg_zero, if_pos rfl, hsel',
      intEqB_iff.mp h5]
    have hmem : (o, f) ∈ T.outs := by simpa using h6
    rw [outAt_mem_nd (nodupB_spec _ h7) hmem]
  · rw [colSum_eval hnd hlt]
    exact linEqB_eval hargOK h2 h1 z

end TM.Arith
