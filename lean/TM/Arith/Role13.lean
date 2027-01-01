/-
TM.Arith.Role13: layer 13 writes exactly what the Spec says (`a1list`), at the codes of a line the interface holds
(wf = 1), and nothing at wf = 0.
* the families of tables (x_B bits, x_X, x_L, zs, lengths, B = 0, comparison flags), each a kernel check of the
  tables that write one column: their arguments (congruent modulo m, or equal, to the Spec's forms), selectors and
  outputs;
* `fam_*`: the sum of what the tables write into such a column is the Spec's value;
* `layer13_on`: the sum over all tables, at every column, is `LinZ.coef (a1list z) o`; `layer13_off` at wf = 0.
-/
import TM.Arith.Role
import TM.Arith.Data.Ok13

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-- the wf column -/
theorem cWF_eq : cWF = 1559 := by decide +kernel

/-! ### The families -/

/-- the table writing x_B bit b of modulus number i -/
def famXB (i b : ℕ) : Bool :=
  match tables13.filter (writes ((colXB.getD i []).getD b 0)) with
  | [T] => roleB T (mods.getD i 0 : ℤ) (valLin (.slot 2)) [] 1 ((colXB.getD i []).getD b 0) (.bit (mods.getD i 0) b)
  | _ => false

/-- the tables writing x_X of modulus number i: A for a product, V1 for an exact division or //, V2 for % -/
def famXX (i : ℕ) : Bool :=
  match tables13.filter (writes (colXX.getD i 0)) with
  | [T1, T2, T3] =>
      roleB T1 (mods.getD i 0 : ℤ) (valLin (.slot 1)) [(cForm .product, 1)] 0 (colXX.getD i 0) (.bal (mods.getD i 0)) &&
      roleB T2 (mods.getD i 0 : ℤ) (valLin .v1) [(cForm .exact, 1), (cForm .quot, 1)] 0 (colXX.getD i 0)
        (.bal (mods.getD i 0)) &&
      roleB T3 (mods.getD i 0 : ℤ) (valLin .v2) [(cForm .rem, 1)] 0 (colXX.getD i 0) (.bal (mods.getD i 0))
  | _ => false

/-- the tables writing x_L of modulus number i -/
def famXL (i : ℕ) : Bool :=
  match tables13.filter (writes (colXL.getD i 0)) with
  | [T1, T2, T3] =>
      roleB T1 (mods.getD i 0 : ℤ) (valLin (.slot 1)) [(cForm .exact, -1), (cForm .quot, -1), (cForm .rem, -1)] 0
        (colXL.getD i 0) (.bal (mods.getD i 0)) &&
      roleB T2 (mods.getD i 0 : ℤ) (valLin .v1) [(cForm .product, -1), (cForm .rem, 1)] 0 (colXL.getD i 0)
        (.bal (mods.getD i 0)) &&
      roleB T3 (mods.getD i 0 : ℤ) (valLin .v2) [(cForm .quot, 1)] 0 (colXL.getD i 0) (.bal (mods.getD i 0))
  | _ => false

/-- the slots 2 .. 13 -/
def slots2 : List (Fin 14) := (List.finRange 14).filter (fun s => 2 ≤ s.val)

/-- the tables writing zs of modulus number i: slot 1, slots 2 .. 13, V1 -/
def famZS (i : ℕ) : Bool :=
  match tables13.filter (writes (colZS.getD i 0)) with
  | T1 :: rest =>
      roleB T1 (mods.getD i 0 : ℤ) (valLin (.slot 1)) [(cName 1, 1), (cNumber 1, 1)] 0 (colZS.getD i 0)
        (.bal (mods.getD i 0)) &&
      Nat.beq (rest.take 12).length 12 &&
      (List.zip (rest.take 12) slots2).all (fun x => roleB x.1 (mods.getD i 0 : ℤ) (valLin (.slot x.2))
        [(cName x.2, 1), (cNumber x.2, 1), (cMinus x.2, -2)] 0 (colZS.getD i 0) (.bal (mods.getD i 0))) &&
      (match rest.drop 12 with
        | [TV] => roleB TV (mods.getD i 0 : ℤ) (valLin .v1) [] (-1) (colZS.getD i 0) (.bal (mods.getD i 0))
        | _ => false)
  | _ => false

/-- the fields whose lengths layer 13 writes, with their columns -/
def tFields : List (Fld × ℕ) := [(.slot 1, colTs1), (.slot 2, colTs2), (.v1, colTV1), (.v2, colTV2)]

/-- the tables writing the length of field number f: min(digits at j + 1 and above, 1) for j = 0 .. 7 -/
def famT (f : ℕ) : Bool :=
  match tables13.filter (writes (tFields.getD f (.v1, 0)).2) with
  | ts => Nat.beq ts.length 8 &&
      (List.zip ts (List.range 8)).all (fun x => roleB x.1 0 (tailLin (tFields.getD f (.v1, 0)).1 x.2) [] 1
        (tFields.getD f (.v1, 0)).2 .min1)

/-- the table writing B = 0 -/
def famZB : Bool :=
  match tables13.filter (writes colZB) with
  | [T] => roleB T 0 (digSumLin (.slot 2)) [] 1 colZB .zero
  | _ => false

/-- the table writing the lt flag of group g of pair number p -/
def famCmp (p g : ℕ) : Bool :=
  match tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1) with
  | [T] => roleB T 0 (grpDiffLin (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g) [] 1
      ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1 .neg
  | _ => false

theorem famXB_ok : ∀ i < 8, ∀ b < (colXB.getD i []).length, famXB i b = true := by decide +kernel
theorem famXX_ok : ∀ i < 8, famXX i = true := by decide +kernel
theorem famXL_ok : ∀ i < 8, famXL i = true := by decide +kernel
theorem famZS_ok : ∀ i < 8, famZS i = true := by decide +kernel
theorem famT_ok : ∀ f < 4, famT f = true := by decide +kernel
theorem famZB_ok : famZB = true := by decide +kernel
theorem famCmp_ok : ∀ p < 3, ∀ g < 5, famCmp p g = true := by decide +kernel

theorem kill13 : tables13.all (fun T => T.kill.isEmpty) = true := by decide +kernel
theorem guard13 : tables13.all (fun T => T.guarded) = true := by decide +kernel

theorem kill13_nil : ∀ T ∈ tables13, T.kill = [] := by
  intro T hT
  have := List.all_eq_true.mp kill13 T hT
  simpa using this

/-! ### The codes at which the tables are on -/

/-- the codes of a MARK at which every table of layer 13 is on: wf = 1 and every block holds one of its values -/
structure On13 (z : ℕ → ℤ) : Prop where
  wf : z cWF = 1
  dom : ∀ T ∈ tables13, ∀ b ∈ T.blocks, b.holds z

theorem on13_table {z : ℕ → ℤ} (h : On13 z) {T : RampT} (hT : T ∈ tables13) :
    TableOK 1559 (-14) 1 T ∧ (∀ b ∈ T.blocks, b.holds z) ∧ (T.guarded = true → z 1559 = 1) :=
  ⟨allOK_mem allOK13 T hT, h.dom T hT, fun _ => by rw [← cWF_eq]; exact h.wf⟩

theorem not_writes_zero {z : ℕ → ℤ} (h : On13 z) (o : ℕ) :
    ∀ T ∈ tables13, writes o T = false → tabSum (-14) T z o = 0 := by
  intro T hT hw
  obtain ⟨hok, hd, hg⟩ := on13_table h hT
  have hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1 := by
    intro e he
    rw [kill13_nil T hT] at he; exact absurd he List.not_mem_nil
  exact tabSum_not_writes hok z hd hg hkb hw

/-- the table writing the eq flag of group g of pair number p -/
def famCmpEq (p g : ℕ) : Bool :=
  match tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2) with
  | [T] => roleB T 0 (grpDiffLin (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g) [] 1
      ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2 .zero
  | _ => false

theorem famCmpEq_ok : ∀ p < 3, ∀ g < 5, famCmpEq p g = true := by decide +kernel

/-! ### The families at the codes -/

theorem sum13_filter {z : ℕ → ℤ} (h : On13 z) (o : ℕ) :
    (tables13.map fun T => tabSum (-14) T z o).sum = ((tables13.filter (writes o)).map fun T => tabSum (-14) T z o).sum :=
  sum_filter_writes o tables13 (not_writes_zero h o)

theorem role13 {z : ℕ → ℤ} (h : On13 z) {T : RampT} (hT : T ∈ tables13) {m : ℤ} {lin sel : LinZ} {sc : ℤ} {o : ℕ}
    {f : Fn} (hr : roleB T m lin sel sc o f = true) :
    tabSum (-14) T z o = (sc + LinZ.eval sel z) * f.eval (colSum T.arg z) ∧ m ∣ colSum T.arg z - LinZ.eval lin z := by
  obtain ⟨hok, hd, hg⟩ := on13_table h hT
  exact role_write hok hr z hd hg

theorem zip_sum {α β : Type} (f : α → ℤ) (g : β → ℤ) : ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
    (∀ x ∈ List.zip l1 l2, f x.1 = g x.2) → (l1.map f).sum = (l2.map g).sum
  | [], [], _, _ => rfl
  | a :: l1, b :: l2, hl, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h (a, b) (by simp),
      zip_sum f g l1 l2 (by simpa using hl) (fun x hx => h x (by simp [hx]))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem fam_xB {z : ℕ → ℤ} (h : On13 z) {i b : ℕ} (hi : i < 8) (hb : b < (colXB.getD i []).length) :
    (tables13.map fun T => tabSum (-14) T z ((colXB.getD i []).getD b 0)).sum = a1xB z (mods.getD i 0) b := by
  rw [sum13_filter h]
  have hf := famXB_ok i hi b hb
  unfold famXB at hf
  have hsub : ∀ T ∈ tables13.filter (writes ((colXB.getD i []).getD b 0)), T ∈ tables13 :=
    fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes ((colXB.getD i []).getD b 0)) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, rest⟩⟩
  · simp at hf
  · obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) hf
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, Fn.eval]
    rw [balZ_congr c1, eval_valLin]
    unfold a1xB wfZ hM
    simp [eval_nil, h.wf]
  · simp at hf

theorem fam_xX {z : ℕ → ℤ} (h : On13 z) {i : ℕ} (hi : i < 8) :
    (tables13.map fun T => tabSum (-14) T z (colXX.getD i 0)).sum = a1xX z (mods.getD i 0) := by
  rw [sum13_filter h]
  have hf := famXX_ok i hi
  unfold famXX at hf
  have hsub : ∀ T ∈ tables13.filter (writes (colXX.getD i 0)), T ∈ tables13 := fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes (colXX.getD i 0)) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, _ | ⟨T3, _ | ⟨T4, rest⟩⟩⟩⟩
  · simp at hf
  · simp at hf
  · simp at hf
  · simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) h1
    obtain ⟨e2, c2⟩ := role13 h (hsub T2 (by simp)) h2
    obtain ⟨e3, c3⟩ := role13 h (hsub T3 (by simp)) h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, Fn.eval]
    rw [balZ_congr c1, balZ_congr c2, balZ_congr c3, eval_valLin, eval_valLin, eval_valLin]
    unfold a1xX wfZ formZ
    simp only [eval_cons, eval_nil, h.wf]
    ring
  · simp at hf

theorem fam_xL {z : ℕ → ℤ} (h : On13 z) {i : ℕ} (hi : i < 8) :
    (tables13.map fun T => tabSum (-14) T z (colXL.getD i 0)).sum = a1xL z (mods.getD i 0) := by
  rw [sum13_filter h]
  have hf := famXL_ok i hi
  unfold famXL at hf
  have hsub : ∀ T ∈ tables13.filter (writes (colXL.getD i 0)), T ∈ tables13 := fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes (colXL.getD i 0)) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, _ | ⟨T3, _ | ⟨T4, rest⟩⟩⟩⟩
  · simp at hf
  · simp at hf
  · simp at hf
  · simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) h1
    obtain ⟨e2, c2⟩ := role13 h (hsub T2 (by simp)) h2
    obtain ⟨e3, c3⟩ := role13 h (hsub T3 (by simp)) h3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e3, Fn.eval]
    rw [balZ_congr c1, balZ_congr c2, balZ_congr c3, eval_valLin, eval_valLin, eval_valLin]
    unfold a1xL wfZ formZ
    simp only [eval_cons, eval_nil, h.wf]
    ring
  · simp at hf

theorem slots2_sum (g : Fin 14 → ℤ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val), g s = (slots2.map g).sum := by
  have hu : (Finset.univ : Finset (Fin 14)).val = ↑(List.finRange 14) := rfl
  rw [Finset.sum_eq_multiset_sum, Finset.filter_val, hu, Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe]
  rfl

theorem fam_zs {z : ℕ → ℤ} (h : On13 z) {i : ℕ} (hi : i < 8) :
    (tables13.map fun T => tabSum (-14) T z (colZS.getD i 0)).sum = a1zs z (mods.getD i 0) := by
  rw [sum13_filter h]
  have hf := famZS_ok i hi
  unfold famZS at hf
  have hsub : ∀ T ∈ tables13.filter (writes (colZS.getD i 0)), T ∈ tables13 := fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes (colZS.getD i 0)) = ts at hf hsub
  rcases ts with _ | ⟨T1, rest⟩
  · simp at hf
  · simp only [Bool.and_eq_true, List.all_eq_true] at hf
    obtain ⟨⟨⟨h1, hlen⟩, hmid⟩, hv⟩ := hf
    obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) h1
    have hsub' : ∀ T ∈ rest, T ∈ tables13 := fun T hT => hsub T (List.mem_cons_of_mem _ hT)
    have hsplit := List.take_append_drop 12 rest
    generalize hd : rest.drop 12 = dr at hv hsplit
    rcases dr with _ | ⟨TV, _ | ⟨TV2, dr'⟩⟩
    · simp at hv
    · have hTV : TV ∈ tables13 := hsub' TV (by rw [← hsplit]; simp)
      obtain ⟨eV, cV⟩ := role13 h hTV hv
      have hmidsum : ((rest.take 12).map fun T => tabSum (-14) T z (colZS.getD i 0)).sum =
          (slots2.map fun s => (z (cName s) + z (cNumber s) - 2 * z (cMinus s)) *
            balZ (mods.getD i 0) (valZ z (.slot s))).sum := by
        apply zip_sum
        · rw [nbeq_iff.mp hlen]; rfl
        · intro x hx
          have hT : x.1 ∈ tables13 := hsub' x.1 (List.mem_of_mem_take (List.of_mem_zip hx).1)
          obtain ⟨ex, cx⟩ := role13 h hT (hmid x hx)
          rw [ex, Fn.eval, balZ_congr cx, eval_valLin]
          simp only [eval_cons, eval_nil]
          ring
      rw [List.map_cons, List.sum_cons, ← hsplit, List.map_append, List.sum_append, hmidsum, e1, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, eV, Fn.eval, Fn.eval, balZ_congr c1, balZ_congr cV, eval_valLin,
        eval_valLin]
      unfold a1zs wfZ usedZ
      rw [slots2_sum]
      simp only [eval_cons, eval_nil, h.wf]
      ring
    · simp at hv

theorem fam_t {z : ℕ → ℤ} (h : On13 z) {f : ℕ} (hf : f < 4) :
    (tables13.map fun T => tabSum (-14) T z (tFields.getD f (.v1, 0)).2).sum = a1t z (tFields.getD f (.v1, 0)).1 := by
  rw [sum13_filter h]
  have hfk := famT_ok f hf
  unfold famT at hfk
  simp only [Bool.and_eq_true, List.all_eq_true] at hfk
  obtain ⟨hlen, hall⟩ := hfk
  have hs : ((tables13.filter (writes (tFields.getD f (.v1, 0)).2)).map fun T =>
      tabSum (-14) T z (tFields.getD f (.v1, 0)).2).sum =
      ((List.range 8).map fun j => min (∑ i ∈ Finset.Ico (j + 1) 9, digZ z (tFields.getD f (.v1, 0)).1 i) 1).sum := by
    apply zip_sum
    · rw [nbeq_iff.mp hlen]; simp
    · intro x hx
      have hT : x.1 ∈ tables13 := (List.mem_filter.mp (List.of_mem_zip hx).1).1
      obtain ⟨ex, cx⟩ := role13 h hT (hall x hx)
      rw [zero_dvd_iff, sub_eq_zero] at cx
      rw [ex, Fn.eval, cx, eval_tailLin]
      simp [eval_nil]
  rw [hs, sum_range_list]
  unfold a1t wfZ tZ
  simp [h.wf]

theorem fam_zB {z : ℕ → ℤ} (h : On13 z) :
    (tables13.map fun T => tabSum (-14) T z colZB).sum = a1zB z := by
  rw [sum13_filter h]
  have hf := famZB_ok
  unfold famZB at hf
  have hsub : ∀ T ∈ tables13.filter (writes colZB), T ∈ tables13 := fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes colZB) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, rest⟩⟩
  · simp at hf
  · obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) hf
    rw [zero_dvd_iff, sub_eq_zero] at c1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, Fn.eval, c1, eval_digSumLin]
    unfold a1zB wfZ
    simp [eval_nil, h.wf]
  · simp at hf

theorem fam_lt {z : ℕ → ℤ} (h : On13 z) {p g : ℕ} (hp : p < 3) (hg : g < 5) :
    (tables13.map fun T => tabSum (-14) T z ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1).sum =
      a1lt z (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g := by
  rw [sum13_filter h]
  have hf := famCmp_ok p hp g hg
  unfold famCmp at hf
  have hsub : ∀ T ∈ tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1), T ∈ tables13 :=
    fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, rest⟩⟩
  · simp at hf
  · obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) hf
    rw [zero_dvd_iff, sub_eq_zero] at c1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, Fn.eval, c1, eval_grpDiffLin]
    unfold a1lt wfZ
    simp [eval_nil, h.wf]
  · simp at hf

theorem fam_eq {z : ℕ → ℤ} (h : On13 z) {p g : ℕ} (hp : p < 3) (hg : g < 5) :
    (tables13.map fun T => tabSum (-14) T z ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2).sum =
      a1eq z (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g := by
  rw [sum13_filter h]
  have hf := famCmpEq_ok p hp g hg
  unfold famCmpEq at hf
  have hsub : ∀ T ∈ tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2), T ∈ tables13 :=
    fun T hT => (List.mem_filter.mp hT).1
  generalize tables13.filter (writes ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2) = ts at hf hsub
  rcases ts with _ | ⟨T1, _ | ⟨T2, rest⟩⟩
  · simp at hf
  · obtain ⟨e1, c1⟩ := role13 h (hsub T1 (by simp)) hf
    rw [zero_dvd_iff, sub_eq_zero] at c1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, Fn.eval, c1, eval_grpDiffLin]
    unfold a1eq wfZ
    simp [eval_nil, h.wf]
  · simp at hf

/-! ### The whole layer -/

/-- the entries of a1list, family by family -/
theorem a1list_cases (z : ℕ → ℤ) (P : ℕ × ℤ → Prop)
    (hxB : ∀ i < 8, ∀ b < (colXB.getD i []).length, P ((colXB.getD i []).getD b 0, a1xB z (mods.getD i 0) b))
    (hxX : ∀ i < 8, P (colXX.getD i 0, a1xX z (mods.getD i 0)))
    (hxL : ∀ i < 8, P (colXL.getD i 0, a1xL z (mods.getD i 0)))
    (hzs : ∀ i < 8, P (colZS.getD i 0, a1zs z (mods.getD i 0)))
    (ht : ∀ f < 4, P ((tFields.getD f (.v1, 0)).2, a1t z (tFields.getD f (.v1, 0)).1))
    (hzB : P (colZB, a1zB z))
    (hlt : ∀ p < 3, ∀ g < 5, P (((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1,
      a1lt z (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g))
    (heq : ∀ p < 3, ∀ g < 5, P (((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2,
      a1eq z (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g)) :
    ∀ e ∈ a1list z, P e := by
  intro e he
  unfold a1list at he
  rcases List.mem_append.mp he with h5 | h6
  · rcases List.mem_append.mp h5 with h4 | h5
    · rcases List.mem_append.mp h4 with h3 | h4
      · rcases List.mem_append.mp h3 with h2 | h3
        · rcases List.mem_append.mp h2 with h1 | h2
          · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp h1
            obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
            exact hxB i (List.mem_range.mp hi) b (List.mem_range.mp hb')
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
            exact hxX i (List.mem_range.mp hi)
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h3
          exact hxL i (List.mem_range.mp hi)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h4
        exact hzs i (List.mem_range.mp hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · exact ht 0 (by norm_num)
      · exact ht 1 (by norm_num)
      · exact ht 2 (by norm_num)
      · exact ht 3 (by norm_num)
      · exact hzB
  · obtain ⟨Q, hQ, hmem⟩ := List.mem_flatMap.mp h6
    obtain ⟨g, hg, hmem'⟩ := List.mem_flatMap.mp hmem
    have hg' := List.mem_range.mp hg
    unfold cmpPairs at hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ hmem'
    rcases hQ with rfl | rfl | rfl <;> rcases hmem' with rfl | rfl
    · exact hlt 0 (by norm_num) g hg'
    · exact heq 0 (by norm_num) g hg'
    · exact hlt 1 (by norm_num) g hg'
    · exact heq 1 (by norm_num) g hg'
    · exact hlt 2 (by norm_num) g hg'
    · exact heq 2 (by norm_num) g hg'

/-- the columns layer 13 writes -/
def A1cols : List ℕ := (a1list (fun _ => 0)).map (·.1)

theorem a1list_cols (z : ℕ → ℤ) : (a1list z).map (·.1) = A1cols := rfl

theorem A1cols_nodup : A1cols.Nodup := by decide +kernel

theorem outs13_cols : tables13.all (fun T => T.outs.all (fun e => A1cols.contains e.1)) = true := by decide +kernel

/-- **layer 13 writes a1list** at the codes of a line the interface holds -/
theorem layer13_on {z : ℕ → ℤ} (h : On13 z) (o : ℕ) :
    (tables13.map fun T => tabSum (-14) T z o).sum = LinZ.coef (a1list z) o := by
  by_cases ho : o ∈ (a1list z).map (·.1)
  · have hnd : ((a1list z).map (·.1)).Nodup := by rw [a1list_cols]; exact A1cols_nodup
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
    rw [coef_of_mem_nodup hnd he]
    exact a1list_cases z (fun e => (tables13.map fun T => tabSum (-14) T z e.1).sum = e.2)
      (fun i hi b hb => fam_xB h hi hb) (fun i hi => fam_xX h hi) (fun i hi => fam_xL h hi)
      (fun i hi => fam_zs h hi) (fun f hf => fam_t h hf) (fam_zB h) (fun p hp g hg => fam_lt h hp hg)
      (fun p hp g hg => fam_eq h hp hg) e he
  · rw [coef_not_mem ho, sum13_filter h]
    have hnil : tables13.filter (writes o) = [] := by
      rw [List.filter_eq_nil_iff]
      intro T hT hw
      apply ho
      rw [a1list_cols]
      unfold writes at hw
      obtain ⟨e, he, hbeq⟩ := List.any_eq_true.mp hw
      have hcol := List.all_eq_true.mp (List.all_eq_true.mp outs13_cols T hT) e he
      rw [← nbeq_iff.mp hbeq]
      simpa using hcol
    rw [hnil]
    rfl

theorem coef_zero_vals : ∀ {l : LinZ}, (∀ e ∈ l, e.2 = 0) → ∀ c, LinZ.coef l c = 0
  | [], _, _ => rfl
  | e :: l, h, c => by
    simp only [LinZ.coef]
    split_ifs
    · exact h e List.mem_cons_self
    · exact coef_zero_vals (fun e' he' => h e' (List.mem_cons_of_mem _ he')) c

/-- **layer 13 at wf = 0**: it writes nothing, and a1list is 0 -/
theorem layer13_off {z : ℕ → ℤ} (hw0 : z cWF = 0) (hb : ∀ T ∈ tables13, ∀ e ∈ T.arg, z e.1 = 0 ∨ z e.1 = 1) (o : ℕ) :
    (tables13.map fun T => tabSum (-14) T z o).sum = LinZ.coef (a1list z) o := by
  have h0 : ∀ T ∈ tables13, tabSum (-14) T z o = 0 := by
    intro T hT
    have hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1 := by
      intro e he
      rw [kill13_nil T hT] at he; exact absurd he List.not_mem_nil
    exact table_off (allOK_mem allOK13 T hT) z (List.all_eq_true.mp guard13 T hT) (by rw [← cWF_eq]; exact hw0)
      (hb T hT) hkb o
  rw [List.map_congr_left h0]
  simp only [List.map_const', List.sum_replicate, smul_zero]
  symm
  apply coef_zero_vals
  exact a1list_cases z (fun e => e.2 = 0)
    (fun i _ b _ => by simp [a1xB, wfZ, hw0]) (fun i _ => by simp [a1xX, wfZ, hw0])
    (fun i _ => by simp [a1xL, wfZ, hw0]) (fun i _ => by simp [a1zs, wfZ, hw0]) (fun f _ => by simp [a1t, wfZ, hw0])
    (by simp [a1zB, wfZ, hw0]) (fun p _ g _ => by simp [a1lt, wfZ, hw0]) (fun p _ g _ => by simp [a1eq, wfZ, hw0])

end TM.Arith
