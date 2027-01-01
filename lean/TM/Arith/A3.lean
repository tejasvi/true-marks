/-
TM.Arith.A3: layer 15 (the AND units A3) at a MARK (DESIGN_ARITH.md section 6).
* `a3lin`: the gate of each AND unit as a linear form and a constant, with `a3gate_lin`;
* `a3chk`: the kernel check of a unit of layer 15 against its plan (gate form, up 1, down row the difference of mark
  vectors); `a3plan` lists the plan of the ten units in the order of the file (NO, GIVEN, the eight YES units);
* `a3_gN`, `a3_uN`, `a3_dn`: what a checked unit's rows give at any codes;
* `outN_a3`: the output of layer 15 at codes y, in units of 2^49, is `a3vec y`.
-/
import TM.Arith.TableOut
import TM.Arith.Spec
import TM.Arith.Data.A15

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### The gates as linear forms -/

theorem eval_nil (y : ℕ → ℤ) : LinZ.eval [] y = 0 := rfl

theorem eval_cons (e : ℕ × ℤ) (l : LinZ) (y : ℕ → ℤ) : LinZ.eval (e :: l) y = e.2 * y e.1 + LinZ.eval l y := by
  simp [LinZ.eval]

theorem eval_append (l1 l2 : LinZ) (y : ℕ → ℤ) : LinZ.eval (l1 ++ l2) y = LinZ.eval l1 y + LinZ.eval l2 y := by
  simp [LinZ.eval]

theorem foldl_add {α : Type} (g : α → ℤ) : ∀ (l : List α) (acc : ℤ), l.foldl (fun a x => a + g x) acc = acc + (l.map g).sum
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, foldl_add g l, List.map_cons, List.sum_cons]; ring

theorem foldl_add_sub {α : Type} (p q : α → ℤ) : ∀ (l : List α) (acc : ℤ),
    l.foldl (fun a x => a + p x - q x) acc = acc + (l.map fun x => p x - q x).sum
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, foldl_add_sub p q l, List.map_cons, List.sum_cons]; ring

/-- minus the form flags other than f -/
def otherL (f : Form) : LinZ :=
  ([Form.given, .product, .exact, .quot, .rem, .sum, .lt, .gt, .eq].filter (· ≠ f)).map fun f' => (cForm f', -1)

/-- found_s - name_s for s = 1..13 -/
def namesL : LinZ := ((List.finRange 14).filter (1 ≤ ·.val)).flatMap fun s => [(cFound s, 1), (cName s, -1)]

/-- the sum of the codes cs -/
def sumL (cs : List ℕ) : LinZ := cs.map fun c => (c, 1)

theorem eval_map_const {α : Type} (col : α → ℕ) (a : ℤ) (y : ℕ → ℤ) : ∀ (l : List α),
    LinZ.eval (l.map fun x => (col x, a)) y = a * (l.map fun x => y (col x)).sum
  | [] => by simp [LinZ.eval]
  | x :: l => by rw [List.map_cons, eval_cons, eval_map_const col a y l, List.map_cons, List.sum_cons]; ring

theorem eval_otherL (f : Form) (y : ℕ → ℤ) : LinZ.eval (otherL f) y = -otherForms y f := by
  unfold otherL otherForms
  rw [eval_map_const, foldl_add]
  ring

theorem eval_namesL (y : ℕ → ℤ) : LinZ.eval namesL y = namesZ y := by
  unfold namesL namesZ
  rw [foldl_add_sub, zero_add]
  generalize (List.finRange 14).filter (1 ≤ ·.val) = l
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons, eval_cons, eval_cons, eval_nil]
    ring

theorem eval_sumL (cs : List ℕ) (y : ℕ → ℤ) : LinZ.eval (sumL cs) y = sum8 y cs := by
  unfold sumL sum8
  rw [eval_map_const, foldl_add]
  ring

/-- **the gate of each AND unit**: a linear form of the codes and a constant -/
def a3lin : A3U → LinZ × ℤ
  | .given => ([(cForm .given, 1)] ++ otherL .given ++ [(cFound 0, -1), (cWF, 17)], -17)
  | .yes .product => ([(cForm .product, 1)] ++ otherL .product ++ [(cFound 0, -1)] ++ namesL ++ [(colCutP, -1)] ++
      sumL colTP ++ [(cWF, 17)], -25)
  | .yes .exact => ([(cForm .exact, 1)] ++ otherL .exact ++ [(cFound 0, -1)] ++ namesL ++ [(colCutE, -1), (colZB, -1)] ++
      sumL colTP ++ [(cWF, 17)], -25)
  | .yes .quot => ([(cForm .quot, 1)] ++ otherL .quot ++ [(cFound 0, -1)] ++ namesL ++ [(colCutE, -1), (colLTV2s2, 1)] ++
      sumL colTP ++ [(cWF, 17)], -26)
  | .yes .rem => ([(cForm .rem, 1)] ++ otherL .rem ++ [(cFound 0, -1)] ++ namesL ++ [(colCutR, -1), (colLTV1s2, 1)] ++
      sumL colTP ++ [(cWF, 17)], -26)
  | .yes .sum => ([(cForm .sum, 1)] ++ otherL .sum ++ [(cFound 0, -1)] ++ namesL ++ sumL colTS ++ [(cWF, 17)], -25)
  | .yes .lt => ([(cForm .lt, 1)] ++ otherL .lt ++ [(cFound 0, 1)] ++ namesL ++ [(colLTs0s1, 1), (cWF, 17)], -19)
  | .yes .gt => ([(cForm .gt, 1)] ++ otherL .gt ++ [(cFound 0, 1)] ++ namesL ++ [(colGTs0s1, 1), (cWF, 17)], -19)
  | .yes .eq => ([(cForm .eq, 1)] ++ otherL .eq ++ [(cFound 0, 1)] ++ namesL ++ [(colEQs0s1, 1), (cWF, 17)], -19)
  | .yes .given => ([], 0)

theorem a3gate_lin (u : A3U) (y : ℕ → ℤ) : a3gate y u = LinZ.eval (a3lin u).1 y + (a3lin u).2 := by
  cases u with
  | given =>
    simp only [a3gate, a3lin, eval_append, eval_cons, eval_nil, eval_otherL]
    ring
  | yes f =>
    cases f <;>
    simp only [a3gate, a3lin, eval_append, eval_cons, eval_nil, eval_otherL, eval_namesL, eval_sumL] <;> ring

/-! ### The mark vectors as bit masks -/

/-- the bit mask of a list of columns -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun m c => m ||| (1 <<< c)) 0

/-- u_v by bit masks -/
def uVecB (v : Verdict) (c : ℕ) : ℤ :=
  let (pos, neg) : List ℕ × List ℕ := match v with
    | .yes => (Q4.uPosYES, Q4.uNegYES)
    | .no => (Q4.uPosNO, Q4.uNegNO)
    | .given => (Q4.uPosGIVEN, Q4.uNegGIVEN)
  if (maskOf pos).testBit c then 63 else if (maskOf neg).testBit c then -63 else 0

theorem testBit_maskOf_aux (c : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (l.foldl (fun m x => m ||| (1 <<< x)) acc).testBit c = (acc.testBit c || decide (c ∈ l))
  | [], acc => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, testBit_maskOf_aux c l, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = c
    · subst h; simp
    · simp [h, List.mem_cons, Ne.symm h]

theorem testBit_maskOf (l : List ℕ) (c : ℕ) : (maskOf l).testBit c = decide (c ∈ l) := by
  unfold maskOf
  rw [testBit_maskOf_aux]
  simp

theorem uVecB_eq (v : Verdict) (c : Fin dq) : uVecB v c.val = uVec v c := by
  cases v <;> simp [uVecB, uVec, testBit_maskOf]

/-! ### The check of layer 15 -/

/-- the down row of the NO unit (u_NO) and of the unit of verdict v (u_v - u_NO), in units of 2^42 -/
def dNO : LinZ := (List.range 2560).map fun c => (c, uVecB .no c)
def dOf (v : Verdict) : LinZ := (List.range 2560).map fun c => (c, uVecB v c - uVecB .no c)

/-- the plan of the ten units of layer 15: gate form and constant, down row -/
def a3plan : List ((LinZ × ℤ) × LinZ) := (([], 1), dNO) :: a3units.map fun u => (a3lin u, dOf u.verdict)

/-- a row lists exactly the nonzero entries of the form lin (in any order), each decoding at the scale s to its value -/
def coefEqB (s : ℤ) (lin : LinZ) (es : List (ℕ × ℕ)) : Bool :=
  lin.all (fun e => decIs (bitsAt es e.1) s e.2) && es.all (fun e => lin.any fun x => Nat.beq x.1 e.1)

theorem coef_of_mem_nodup : ∀ {l : LinZ}, (l.map (·.1)).Nodup → ∀ {e : ℕ × ℤ}, e ∈ l → LinZ.coef l e.1 = e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | e' :: l, hnd, e, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [LinZ.coef]
    rcases List.mem_cons.mp he with rfl | he'
    · rw [if_pos rfl]
    · have hne : e'.1 ≠ e.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem he')
      rw [if_neg hne]
      exact coef_of_mem_nodup hnd.2 he'

theorem coefEqB_spec {s : ℤ} {lin : LinZ} {es : List (ℕ × ℕ)} (hnd : (lin.map (·.1)).Nodup)
    (h : coefEqB s lin es = true) (c : ℕ) : (decodeInt (bitsAt es c) s).getD 0 = LinZ.coef lin c := by
  unfold coefEqB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  by_cases hc : c ∈ lin.map (·.1)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    rw [coef_of_mem_nodup hnd he, decIs_spec (h.1 e he)]
    rfl
  · rw [coef_not_mem hc]
    have hb : bitsAt es c = 0 := by
      apply bitsAt_not_mem
      intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨x, hx, hxe⟩ := h.2 e he
      exact hc (List.mem_map.mpr ⟨x, hx, nbeq_iff.mp hxe⟩)
    rw [hb, decodeInt_zero']
    rfl

/-- **the kernel check of a unit of layer 15** against its plan -/
def a3chk (x : UnitP × (LinZ × ℤ) × LinZ) : Bool :=
  incB x.1.gl && incB x.1.ul && incB x.1.dl && nodupB (x.2.1.1.map (·.1)) &&
  x.2.1.1.all (fun e => !anc e.1 && Nat.blt e.1 dq) &&
  coefEqB 17 x.2.1.1 (nonAnc x.1.gl) && (nonAnc x.1.gl).all (fun e => (decodeInt e.2 17).isSome) &&
  ancDec x.1.gl 3 && intEqB (ancSum x.1.gl 3) x.2.1.2 &&
  (nonAnc x.1.ul).isEmpty && ancDec x.1.ul (-4) && intEqB (ancSum x.1.ul (-4)) 1 &&
  walkE 42 x.2.2 x.1.dl

theorem a3_len : units15.length = a3plan.length := by decide +kernel

theorem a3_c0 : chunkAll a3chk (List.zip units15 a3plan) 1 0 = true := by decide +kernel
theorem a3_c1 : chunkAll a3chk (List.zip units15 a3plan) 1 1 = true := by decide +kernel
theorem a3_c2 : chunkAll a3chk (List.zip units15 a3plan) 1 2 = true := by decide +kernel
theorem a3_c3 : chunkAll a3chk (List.zip units15 a3plan) 1 3 = true := by decide +kernel
theorem a3_c4 : chunkAll a3chk (List.zip units15 a3plan) 1 4 = true := by decide +kernel
theorem a3_c5 : chunkAll a3chk (List.zip units15 a3plan) 1 5 = true := by decide +kernel
theorem a3_c6 : chunkAll a3chk (List.zip units15 a3plan) 1 6 = true := by decide +kernel
theorem a3_c7 : chunkAll a3chk (List.zip units15 a3plan) 1 7 = true := by decide +kernel
theorem a3_c8 : chunkAll a3chk (List.zip units15 a3plan) 1 8 = true := by decide +kernel
theorem a3_c9 : chunkAll a3chk (List.zip units15 a3plan) 1 9 = true := by decide +kernel

/-- every unit of layer 15 passes its check -/
theorem a3_ok : ∀ x ∈ List.zip units15 a3plan, a3chk x = true :=
  all_of_chunks _ _ 1 10 (by decide +kernel) (fun i hi => match i, hi with
    | 0, _ => a3_c0 | 1, _ => a3_c1 | 2, _ => a3_c2 | 3, _ => a3_c3 | 4, _ => a3_c4 | 5, _ => a3_c5 | 6, _ => a3_c6
    | 7, _ => a3_c7 | 8, _ => a3_c8 | 9, _ => a3_c9 | _ + 10, h => absurd h (by omega))

/-! ### What a checked unit gives -/

theorem a3chk_parts {x : UnitP × (LinZ × ℤ) × LinZ} (h : a3chk x = true) :
    incB x.1.gl = true ∧ incB x.1.ul = true ∧ incB x.1.dl = true ∧ (x.2.1.1.map (·.1)).Nodup ∧
    (∀ e ∈ x.2.1.1, anc e.1 = false ∧ e.1 < dq) ∧ coefEqB 17 x.2.1.1 (nonAnc x.1.gl) = true ∧
    ancSum x.1.gl 3 = x.2.1.2 ∧ nonAnc x.1.ul = [] ∧ ancSum x.1.ul (-4) = 1 ∧ walkE 42 x.2.2 x.1.dl = true ∧
    ancDec x.1.gl 3 = true ∧ ancDec x.1.ul (-4) = true ∧ (∀ e ∈ nonAnc x.1.gl, (decodeInt e.2 17).isSome = true) := by
  unfold a3chk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h6'⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  refine ⟨h1, h2, h3, nodupB_spec _ h4, fun e he => ⟨(h5 e he).1, nblt_iff.mp (h5 e he).2⟩, h6, intEqB_iff.mp h8, h9,
    intEqB_iff.mp h11, h12, h7, h10, h6'⟩

/-- the gate of a checked unit: its form and constant -/
theorem a3_gN {x : UnitP × (LinZ × ℤ) × LinZ} (h : a3chk x = true) (y : ℕ → ℤ) :
    gN x.1 y = LinZ.eval x.2.1.1 y + x.2.1.2 := by
  obtain ⟨hcg, _, _, hnd, hcol, hwg, hanc, _⟩ := a3chk_parts h
  have hwalk := coefEqB_spec hnd hwg
  have hpt : ∀ c : ℕ, c < dq → coefAt x.1.gl scG c * zz y c =
      (if anc c then (decodeInt (bitsAt x.1.gl c) 3).getD 0 else 0) + LinZ.coef x.2.1.1 c * y c := by
    intro c _
    by_cases ha : anc c = true
    · have h0 : LinZ.coef x.2.1.1 c = 0 := by
        apply coef_not_mem
        intro hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [(hcol e he).1] at ha
        exact absurd ha (by decide)
      simp only [h0, zero_mul, add_zero, ha, if_true, zz, coefAt, scG, mul_one]
    · have ha' : anc c = false := by simpa using ha
      have hzz : zz y c = y c := by simp [zz, ha']
      have hsc : scG c = 17 := by simp [scG, ha']
      rw [hzz, if_neg ha, zero_add]
      congr 1
      unfold coefAt
      rw [hsc, ← bitsAt_nonAnc x.1.gl ha', hwalk c]
  have h1 : gN x.1 y = ∑ c : Fin dq, (if anc c.val then (decodeInt (bitsAt x.1.gl c.val) 3).getD 0 else 0) +
      ∑ c : Fin dq, LinZ.coef x.2.1.1 c.val * y c.val :=
    sumFin_split (d := dq) (fun c => coefAt x.1.gl scG c * zz y c)
      (fun c => if anc c then (decodeInt (bitsAt x.1.gl c) 3).getD 0 else 0) (fun c => LinZ.coef x.2.1.1 c * y c) hpt
  rw [h1, sum_anchors' x.1.gl 3 hcg, hanc]
  have h2 : ∑ c : Fin dq, LinZ.coef x.2.1.1 c.val * y c.val = LinZ.eval x.2.1.1 y := by
    unfold LinZ.eval
    exact sum_coef (d := dq) y x.2.1.1 hnd (fun e he => (hcol e he).2)
  rw [h2]
  ring

/-- the up value of a checked unit is 1 -/
theorem a3_uN {x : UnitP × (LinZ × ℤ) × LinZ} (h : a3chk x = true) (y : ℕ → ℤ) : uN x.1 y = 1 := by
  obtain ⟨_, hcu, _, _, _, _, _, hne, hanc, _⟩ := a3chk_parts h
  have hpt : ∀ c : ℕ, c < dq → coefAt x.1.ul scU c * zz y c =
      (if anc c then (decodeInt (bitsAt x.1.ul c) (-4)).getD 0 else 0) + 0 := by
    intro c _
    by_cases ha : anc c = true
    · simp only [ha, if_true, zz, coefAt, scU, mul_one, add_zero]
    · have ha' : anc c = false := by simpa using ha
      have hb : bitsAt x.1.ul c = 0 := by rw [← bitsAt_nonAnc x.1.ul ha', hne]; rfl
      rw [coefAt_zero hb, if_neg ha]
      ring
  have h1 : uN x.1 y = ∑ c : Fin dq, (if anc c.val then (decodeInt (bitsAt x.1.ul c.val) (-4)).getD 0 else 0) +
      ∑ _c : Fin dq, (0 : ℤ) :=
    sumFin_split (d := dq) (fun c => coefAt x.1.ul scU c * zz y c)
      (fun c => if anc c then (decodeInt (bitsAt x.1.ul c) (-4)).getD 0 else 0) (fun _ => 0) hpt
  rw [h1, sum_anchors' x.1.ul (-4) hcu, hanc]
  simp

theorem coef_map_key (f : ℕ → ℤ) : ∀ (l : List ℕ) (c : ℕ), c ∈ l → LinZ.coef (l.map fun c' => (c', f c')) c = f c
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, c, h => by
    simp only [List.map_cons, LinZ.coef]
    split_ifs with hx
    · rw [hx]
    · rcases List.mem_cons.mp h with h' | h'
      · exact absurd h'.symm hx
      · exact coef_map_key f l c h'

theorem coef_range_map (f : ℕ → ℤ) (n c : ℕ) (hc : c < n) :
    LinZ.coef ((List.range n).map fun c' => (c', f c')) c = f c :=
  coef_map_key f (List.range n) c (List.mem_range.mpr hc)

/-- the down coefficients of a checked unit: its plan's row -/
theorem a3_dn {x : UnitP × (LinZ × ℤ) × LinZ} (h : a3chk x = true) (hnd : (x.2.2.map (·.1)).Nodup) (o : ℕ) :
    coefAt x.1.dl (fun _ => 49 - 7) o = LinZ.coef x.2.2 o := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwd, _⟩ := a3chk_parts h
  exact (walkE_spec 42 x.2.2 x.1.dl hnd hwd).1 o

theorem map_pair_fst (f : ℕ → ℤ) : ∀ (l : List ℕ), ((l.map fun c => (c, f c)).map (·.1)) = l
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.map_cons, map_pair_fst f l]

theorem range_map_nodup (f : ℕ → ℤ) (n : ℕ) : (((List.range n).map fun c => (c, f c)).map (·.1)).Nodup := by
  rw [map_pair_fst]
  exact List.nodup_range

/-! ### The output of layer 15 -/

theorem a3plan_snd_nodup : ∀ x ∈ a3plan, (x.2.map (·.1)).Nodup := by
  intro x hx
  simp only [a3plan, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨u, _, rfl⟩
  · exact range_map_nodup _ 2560
  · exact range_map_nodup _ 2560

/-- **the output of layer 15 at the codes y**, in units of 2^49: u_NO plus (u_v - u_NO) max(gate, 0) for each AND unit -/
theorem outN_a3 (y : ℕ → ℤ) (c : Fin dq) : outN 49 units15 y c.val = a3vec y c := by
  have hz : units15 = (List.zip units15 a3plan).map (·.1) := (List.map_fst_zip (le_of_eq a3_len)).symm
  have hterm : ∀ x ∈ List.zip units15 a3plan,
      coefAt x.1.dl (fun _ => 49 - 7) c.val * (max (gN x.1 y) 0 * uN x.1 y) =
        LinZ.coef x.2.2 c.val * max (LinZ.eval x.2.1.1 y + x.2.1.2) 0 := by
    intro x hx
    have h := a3_ok x hx
    have hnd := a3plan_snd_nodup x.2 (List.of_mem_zip hx).2
    rw [a3_dn h hnd, a3_gN h, a3_uN h, mul_one]
  unfold outN
  rw [hz]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left hterm]
  have hcl : c.val < 2560 := c.isLt
  -- the plan, unit by unit
  have hpl : ∀ (us : List UnitP) (ps : List A3U), us.length = ps.length →
      ((List.zip us (ps.map fun u => (a3lin u, dOf u.verdict))).map fun x =>
        LinZ.coef x.2.2 c.val * max (LinZ.eval x.2.1.1 y + x.2.1.2) 0).sum =
      (ps.map fun u => (uVec u.verdict c - uVec .no c) * max (a3gate y u) 0).sum := by
    intro us ps hl
    induction ps generalizing us with
    | nil => cases us <;> simp
    | cons u ps ih =>
      cases us with
      | nil => simp at hl
      | cons u' us =>
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
        rw [ih us (by simpa using hl)]
        congr 1
        unfold dOf
        rw [coef_range_map _ 2560 c.val hcl, uVecB_eq, uVecB_eq, ← a3gate_lin]
  obtain ⟨u0, us, hus⟩ : ∃ u0 us, units15 = u0 :: us := ⟨_, _, rfl⟩
  have hl : us.length = a3units.length := by
    have := a3_len
    rw [hus] at this
    simpa [a3plan] using this
  rw [hus]
  unfold a3plan
  simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
  rw [hpl us a3units hl]
  unfold a3vec dNO
  rw [coef_range_map _ 2560 c.val hcl, uVecB_eq]
  simp [eval_nil]

end TM.Arith
