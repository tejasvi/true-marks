/-
TM.Arith.TableOut: what a table that passes its check writes at the codes of a MARK (DESIGN_ARITH.md section 8a, part 3).
* `table_on`: at codes whose argument blocks hold their values (and wf = 1 for a guarded table), with the kill columns
  0 or 1, the table writes S f(Z) into each of its output columns, S its selector and Z its argument, when the kill form
  is 0, and nothing otherwise;
* `table_off`: a guarded table writes nothing at wf = 0 when the codes it reads are 0 or 1;
* `table_unitAt`: the facts that make each of its units exact (`UnitAt`).
-/
import TM.Arith.Chk

open scoped BigOperators

namespace TM.Arith

/-- the function a table writes into column o, at the argument value v (0 off its outputs) -/
def outAt : List (ℕ × Fn) → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | e :: es, o, v => if e.1 = o then e.2.eval v else outAt es o v

/-- what the units of a table write into column o at the codes z, in units of 2^eo -/
noncomputable def tabSum (eo : ℤ) (T : RampT) (z : ℕ → ℤ) (o : ℕ) : ℤ :=
  (T.units.map fun u => coefAt u.dl (fun _ => eo - 7) o * (max (gN u z) 0 * uN u z)).sum

/-! ### Lists -/

theorem listEqB_eq : ∀ {a b : List ℤ}, listEqB a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listEqB, Bool.and_eq_true] at h
    rw [intEqB_iff.mp h.1, listEqB_eq h.2]
  | [], _ :: _, h => by simp [listEqB] at h
  | _ :: _, [], h => by simp [listEqB] at h

theorem addRow_length (h : ℤ) : ∀ (acc ds : List ℤ), (addRow h acc ds).length = acc.length
  | a :: as, d :: ds => by simp only [addRow, List.length_cons, addRow_length h as ds]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem coef_zip_addRow (h : ℤ) (o : ℕ) : ∀ (K : List ℕ) (acc ds : List ℤ), K.length ≤ acc.length →
    LinZ.coef (List.zip K (addRow h acc ds)) o = LinZ.coef (List.zip K acc) o + LinZ.coef (List.zip K ds) o * h
  | [], _, _, _ => by simp [LinZ.coef]
  | _ :: _, [], _, hl => by simp at hl
  | k :: K, a :: acc, [], _ => by
    show LinZ.coef (List.zip (k :: K) (a :: acc)) o = LinZ.coef (List.zip (k :: K) (a :: acc)) o +
      LinZ.coef (List.zip (k :: K) []) o * h
    simp [LinZ.coef]
  | k :: K, a :: acc, d :: ds, hl => by
    simp only [addRow, List.zip_cons_cons, LinZ.coef]
    have ih := coef_zip_addRow h o K acc ds (by simp at hl; omega)
    split_ifs with hk
    · ring
    · exact ih

theorem coef_zip_sumsAt (v : ℤ) (K : List ℕ) (o : ℕ) : ∀ (rows : List (UnitP × RampU × List ℤ)) (acc : List ℤ),
    K.length ≤ acc.length →
    LinZ.coef (List.zip K (sumsAt v rows acc)) o = LinZ.coef (List.zip K acc) o +
      (rows.map fun x => LinZ.coef (List.zip K x.2.2) o * imax0 (x.2.1.s * v + x.2.1.c)).sum
  | [], acc, _ => by simp [sumsAt]
  | x :: xs, acc, hl => by
    simp only [sumsAt, List.map_cons, List.sum_cons]
    rw [coef_zip_sumsAt v K o xs _ (by rw [addRow_length]; exact hl), coef_zip_addRow _ o K acc x.2.2 hl]
    ring

theorem coef_zip_replicate (o : ℕ) : ∀ (K : List ℕ) (n : ℕ), LinZ.coef (List.zip K (List.replicate n 0)) o = 0
  | [], _ => by simp [LinZ.coef]
  | _ :: _, 0 => by simp [LinZ.coef]
  | k :: K, n + 1 => by
    simp only [List.replicate_succ, List.zip_cons_cons, LinZ.coef]
    split_ifs
    · rfl
    · exact coef_zip_replicate o K n

theorem coef_zip_outs (v : ℤ) (o : ℕ) : ∀ (outs : List (ℕ × Fn)),
    LinZ.coef (List.zip (outs.map (·.1)) (outs.map fun e => e.2.eval v)) o = outAt outs o v
  | [] => by simp [LinZ.coef, outAt]
  | e :: es => by
    simp only [List.map_cons, List.zip_cons_cons, LinZ.coef, outAt]
    rw [coef_zip_outs v o es]

/-- **the values check gives the outputs**: at a value v of the interval, the units' ramps at v weighted by their down
coefficients at column o add up to the table's function at o -/
theorem rows_out {T : RampT} {v : ℤ} (hv : valTest T v = true) (o : ℕ) :
    (T.rows.map fun x => LinZ.coef (dExp T x.2.2) o * imax0 (x.2.1.s * v + x.2.1.c)).sum = outAt T.outs o v := by
  unfold valTest at hv
  simp only [Bool.and_eq_true] at hv
  have he := listEqB_eq hv.2
  have h1 := coef_zip_sumsAt v (T.outs.map (·.1)) o T.rows (List.replicate T.outs.length 0) (by simp)
  rw [he, coef_zip_replicate, zero_add, coef_zip_outs] at h1
  unfold dExp
  exact h1.symm

theorem valTest_le {T : RampT} {v : ℤ} (hv : valTest T v = true) {r : RampU} (hr : r ∈ T.us) : r.s * v + r.c ≤ 255 := by
  unfold valTest at hv
  simp only [Bool.and_eq_true, List.all_eq_true] at hv
  exact intLeB_iff.mp (hv.1 r hr)

theorem mem_rows {T : RampT} {x : UnitP × RampU × List ℤ} (hx : x ∈ T.rows) : x.1 ∈ T.units ∧ x.2.1 ∈ T.us := by
  unfold RampT.rows at hx
  have h1 := List.of_mem_zip hx
  exact ⟨h1.1, (List.of_mem_zip h1.2).1⟩

theorem units_rows {T : RampT} (h1 : T.units.length = T.us.length) (h2 : T.units.length = T.dd.length) :
    T.rows.map (·.1) = T.units := by
  unfold RampT.rows
  apply List.map_fst_zip
  simp only [List.length_zip]
  omega

/-! ### The parts of the check -/

theorem headOK_parts {wfc : ℕ} {T : RampT} (h : headOK wfc T = true) :
    skOK T wfc = true ∧ argOK T = true ∧ guardOK T = true ∧ killOK T = true ∧ domOK T = true := by
  unfold headOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem argOK_parts {T : RampT} (h : argOK T = true) :
    (T.arg.map (·.1)).Nodup ∧ (∀ e ∈ T.arg, e.1 < dq) ∧ (T.kill.map (·.1)).Nodup ∧ (∀ e ∈ T.kill, e.1 < dq) := by
  unfold argOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨nodupB_spec _ h1, fun e he => nblt_iff.mp (h2 e he), nodupB_spec _ h3, fun e he => nblt_iff.mp (h4 e he)⟩

theorem colSum_eval {l : LinZ} (hnd : (l.map (·.1)).Nodup) (hlt : ∀ e ∈ l, e.1 < dq) (z : ℕ → ℤ) :
    colSum l z = LinZ.eval l z := by
  unfold colSum LinZ.eval
  exact sum_coef (d := dq) z l hnd hlt

/-- the argument lies in the interval when the blocks hold their values -/
theorem arg_range {wfc : ℕ} {T : RampT} (hh : headOK wfc T = true) {z : ℕ → ℤ} (hdom : ∀ b ∈ T.blocks, b.holds z) :
    colSum T.arg z ∈ rangeZ T.lo T.hi := by
  obtain ⟨_, ha, _, _, hd⟩ := headOK_parts hh
  obtain ⟨hnd, hlt, _, _⟩ := argOK_parts ha
  rw [colSum_eval hnd hlt]
  unfold domOK at hd
  simp only [Bool.and_eq_true] at hd
  have hlo := intEqB_iff.mp hd.1
  have hhi := intEqB_iff.mp hd.2
  obtain ⟨h1, h2⟩ := blocks_range z T.blocks hdom
  apply mem_rangeZ
  · rw [hlo]; exact h1
  · rw [hhi]; exact h2

/-- the kill form at codes 0 or 1: 256 m with m at most the number of its coefficients 256 -/
theorem kill_sum (z : ℕ → ℤ) : ∀ (l : LinZ), (∀ e ∈ l, e.2 = 256 ∨ e.2 = -256) → (∀ e ∈ l, z e.1 = 0 ∨ z e.1 = 1) →
    ∃ m : ℤ, LinZ.eval l z = 256 * m ∧ m ≤ ((l.filter fun e => intEqB e.2 256).length : ℤ)
  | [], _, _ => ⟨0, by simp [LinZ.eval], by simp⟩
  | e :: l, hc, hz => by
    obtain ⟨m, hm1, hm2⟩ := kill_sum z l (fun e' he' => hc e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hz e' (List.mem_cons_of_mem _ he'))
    have hev : LinZ.eval (e :: l) z = e.2 * z e.1 + LinZ.eval l z := by simp [LinZ.eval]
    rcases hc e List.mem_cons_self with h | h
    · refine ⟨z e.1 + m, by rw [hev, hm1, h]; ring, ?_⟩
      have hb : intEqB e.2 256 = true := intEqB_iff.mpr h
      rw [List.filter_cons, if_pos hb, List.length_cons]
      push_cast
      rcases hz e List.mem_cons_self with h0 | h0 <;> rw [h0] <;> linarith
    · refine ⟨-z e.1 + m, by rw [hev, hm1, h]; ring, ?_⟩
      have hb : intEqB e.2 256 = false := by
        cases hb' : intEqB e.2 256
        · rfl
        · rw [intEqB_iff.mp hb'] at h; exact absurd h (by decide)
      rw [List.filter_cons, if_neg (by rw [hb]; decide)]
      rcases hz e List.mem_cons_self with h0 | h0 <;> rw [h0] <;> linarith

/-- the kill form is 0 or at most -256 -/
theorem kill_cases {wfc : ℕ} {T : RampT} (hh : headOK wfc T = true) {z : ℕ → ℤ} (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1) :
    colSum T.kill z = -T.kc ∨ colSum T.kill z ≤ -T.kc - 256 := by
  obtain ⟨_, ha, _, hk, _⟩ := headOK_parts hh
  obtain ⟨_, _, hnd, hlt⟩ := argOK_parts ha
  rw [colSum_eval hnd hlt]
  unfold killOK at hk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hk
  have hc : ∀ e ∈ T.kill, e.2 = 256 ∨ e.2 = -256 := fun e he => by
    rcases hk.1 e he with h | h
    · exact Or.inl (intEqB_iff.mp h)
    · exact Or.inr (intEqB_iff.mp h)
  have hkc := intEqB_iff.mp hk.2
  obtain ⟨m, hm1, hm2⟩ := kill_sum z T.kill hc hkb
  rw [hm1, hkc]
  rcases eq_or_lt_of_le hm2 with h | h
  · left; rw [h]; ring
  · right; linarith

/-- a form at codes 0 or 1, times a, is at most the sum of the positive parts of its coefficients times a -/
theorem eval_le_pos (z : ℕ → ℤ) (a : ℤ) : ∀ (l : LinZ), (∀ e ∈ l, z e.1 = 0 ∨ z e.1 = 1) →
    a * LinZ.eval l z ≤ (l.map fun e => max 0 (a * e.2)).sum
  | [], _ => by simp [LinZ.eval]
  | e :: l, hz => by
    have ih := eval_le_pos z a l (fun e' he' => hz e' (List.mem_cons_of_mem _ he'))
    have hev : a * LinZ.eval (e :: l) z = (a * e.2) * z e.1 + a * LinZ.eval l z := by simp [LinZ.eval]; ring
    rw [hev, List.map_cons, List.sum_cons]
    have : (a * e.2) * z e.1 ≤ max 0 (a * e.2) := by
      rcases hz e List.mem_cons_self with h0 | h0
      · rw [h0, mul_zero]; exact le_max_left _ _
      · rw [h0, mul_one]; exact le_max_right _ _
    linarith

/-! ### The gates and the outputs -/

theorem unit_forms {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {x : UnitP × RampU × List ℤ}
    (hx : x ∈ T.rows) (z : ℕ → ℤ) :
    gN x.1 z = (x.2.1.c - x.2.1.w + T.kc) + x.2.1.s * colSum T.arg z + x.2.1.w * z wfc + colSum T.kill z ∧
    uN x.1 z = T.sc + colSum T.sel z ∧
    ∀ o, coefAt x.1.dl (fun _ => eo - 7) o = LinZ.coef (dExp T x.2.2) o := by
  have hu := hok.rows x hx
  unfold rowTest at hu
  obtain ⟨hs, _⟩ := headOK_parts hok.head
  exact ⟨gN_form hu hs (mem_rows hx).2 z, uN_form hu hs z, fun o => dco_eq hu hs o⟩

theorem guard_w {wfc : ℕ} {T : RampT} (hh : headOK wfc T = true) (hg : T.guarded = false) {r : RampU} (hr : r ∈ T.us) :
    r.w = 0 := by
  obtain ⟨_, _, hgd, _, _⟩ := headOK_parts hh
  unfold guardOK at hgd
  rw [hg] at hgd
  simp only [Bool.false_eq_true, if_false, List.all_eq_true] at hgd
  exact izero_iff.mp (hgd r hr)

/-- on: every gate is s Z + c + (kc + kill), at most 255 -/
theorem gate_on {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {z : ℕ → ℤ}
    (hwf : T.guarded = true → z wfc = 1) {x : UnitP × RampU × List ℤ} (hx : x ∈ T.rows) :
    gN x.1 z = x.2.1.s * colSum T.arg z + x.2.1.c + (T.kc + colSum T.kill z) := by
  obtain ⟨hg, _, _⟩ := unit_forms hok hx z
  rw [hg]
  cases hgu : T.guarded
  · rw [guard_w hok.head hgu (mem_rows hx).2]; ring
  · rw [hwf hgu]; ring

theorem gates_on {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {z : ℕ → ℤ}
    (hdom : ∀ b ∈ T.blocks, b.holds z) (hwf : T.guarded = true → z wfc = 1) (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1)
    {x : UnitP × RampU × List ℤ} (hx : x ∈ T.rows) :
    gN x.1 z ≤ 255 ∧ (colSum T.kill z ≠ -T.kc → gN x.1 z ≤ -1) := by
  have hv := hok.vals _ (arg_range hok.head hdom)
  have h1 := valTest_le hv (mem_rows hx).2
  rw [gate_on hok hwf hx]
  rcases kill_cases hok.head hkb with hk | hk
  · rw [hk]; exact ⟨by linarith, fun h => absurd rfl h⟩
  · exact ⟨by linarith, fun _ => by linarith⟩

/-- off: at wf = 0 every gate of a guarded table is at most -1 when the codes it reads are 0 or 1 -/
theorem gates_off {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {z : ℕ → ℤ} (hg : T.guarded = true)
    (hw0 : z wfc = 0) (hab : ∀ e ∈ T.arg, z e.1 = 0 ∨ z e.1 = 1) (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1)
    {x : UnitP × RampU × List ℤ} (hx : x ∈ T.rows) : gN x.1 z ≤ -1 := by
  obtain ⟨hgf, _, _⟩ := unit_forms hok hx z
  obtain ⟨_, ha, hgd, _, _⟩ := headOK_parts hok.head
  obtain ⟨hnd, hlt, hnd2, hlt2⟩ := argOK_parts ha
  unfold guardOK at hgd
  rw [hg] at hgd
  simp only [if_true, List.all_eq_true, Bool.and_eq_true] at hgd
  have hb := intLeB_iff.mp (hgd x.2.1 (mem_rows hx).2).2
  have e1 := eval_le_pos z x.2.1.s T.arg hab
  have e2 := eval_le_pos z 1 T.kill hkb
  simp only [one_mul] at e2
  rw [hgf, hw0, colSum_eval hnd hlt, colSum_eval hnd2 hlt2]
  linarith

theorem tabSum_rows {eo : ℤ} {T : RampT} (h1 : T.units.length = T.us.length) (h2 : T.units.length = T.dd.length)
    (z : ℕ → ℤ) (o : ℕ) :
    tabSum eo T z o = (T.rows.map fun x => coefAt x.1.dl (fun _ => eo - 7) o * (max (gN x.1 z) 0 * uN x.1 z)).sum := by
  unfold tabSum
  rw [← units_rows h1 h2, List.map_map]
  rfl

theorem skOK_len {wfc : ℕ} {T : RampT} (h : headOK wfc T = true) :
    T.units.length = T.us.length ∧ T.units.length = T.dd.length := by
  obtain ⟨hs, _⟩ := headOK_parts h
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, h11⟩ := skOK_parts hs
  exact ⟨h10, h11⟩

/-- **what a table writes, on**: S f(Z) into column o when the kill form is 0, nothing otherwise -/
theorem table_on {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) (z : ℕ → ℤ)
    (hdom : ∀ b ∈ T.blocks, b.holds z) (hwf : T.guarded = true → z wfc = 1) (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1)
    (o : ℕ) :
    tabSum eo T z o =
      if colSum T.kill z = -T.kc then (T.sc + colSum T.sel z) * outAt T.outs o (colSum T.arg z) else 0 := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  rw [tabSum_rows hl1 hl2]
  split_ifs with hk
  · have hv := hok.vals _ (arg_range hok.head hdom)
    rw [← rows_out hv o, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    obtain ⟨_, hu, hd⟩ := unit_forms hok hx z
    rw [gate_on hok hwf hx, hk, hu, hd o, ← imax0_eq]
    ring_nf
  · have h0 : ∀ x ∈ T.rows, coefAt x.1.dl (fun _ => eo - 7) o * (max (gN x.1 z) 0 * uN x.1 z) = 0 := by
      intro x hx
      have := (gates_on hok hdom hwf hkb hx).2 hk
      rw [max_eq_right (by linarith), zero_mul, mul_zero]
    rw [List.map_congr_left h0]
    simp

/-- **what a table writes, off**: nothing, for a guarded table at wf = 0 with the codes it reads 0 or 1 -/
theorem table_off {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) (z : ℕ → ℤ) (hg : T.guarded = true)
    (hw0 : z wfc = 0) (hab : ∀ e ∈ T.arg, z e.1 = 0 ∨ z e.1 = 1) (hkb : ∀ e ∈ T.kill, z e.1 = 0 ∨ z e.1 = 1) (o : ℕ) :
    tabSum eo T z o = 0 := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  rw [tabSum_rows hl1 hl2]
  have h0 : ∀ x ∈ T.rows, coefAt x.1.dl (fun _ => eo - 7) o * (max (gN x.1 z) 0 * uN x.1 z) = 0 := by
    intro x hx
    have := gates_off hok hg hw0 hab hkb hx
    rw [max_eq_right (by linarith), zero_mul, mul_zero]
  rw [List.map_congr_left h0]
  simp

/-! ### The facts that make the units exact -/

theorem iabs_eq (x : ℤ) : iabs x = |x| := by unfold iabs; exact Int.natCast_natAbs x

theorem sizeB_sum {M : ℤ} {l : List (ℕ × ℕ)} {sc : ℕ → ℤ} (hs : sizeB M l sc = true) (hl : incB l = true) (w : ℕ → ℤ)
    (hw : ∀ e ∈ l, |w e.1| ≤ max M 1) :
    ∑ c : Fin dq, |coefAt l sc c.val * w c.val| ≤ 2 ^ 24 := by
  obtain ⟨hnd, hlt⟩ := incB_spec hl
  have h1 := sum_bitsAt (d := dq) (fun c b => |(decodeInt b (sc c)).getD 0 * w c|)
    (fun c => by simp [decodeInt_zero']) l hnd hlt
  unfold coefAt
  rw [h1]
  unfold sizeB at hs
  have h2 := intLeB_iff.mp hs
  refine le_trans ?_ h2
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro e he
  rw [abs_mul, iabs_eq]
  exact mul_le_mul_of_nonneg_left (hw e he) (abs_nonneg _)

/-- the facts that make a unit exact, from its sizes, its gate bound and its up value -/
theorem unitAt_of {u : UnitP} {z : ℕ → ℤ} {M S : ℤ} (hsz : sizeTest M u = true) (hG : incB u.gl = true)
    (hU : incB u.ul = true) (hzG : ∀ e ∈ u.gl, |zz z e.1| ≤ max M 1) (hzU : ∀ e ∈ u.ul, |zz z e.1| ≤ max M 1)
    (hg : gN u z ≤ 255) (hu : uN u z = S) (hS : |S| ≤ 256) (hS1 : 0 < gN u z → |S| ≤ 1) : UnitAt u z := by
  unfold sizeTest at hsz
  simp only [Bool.and_eq_true] at hsz
  refine ⟨sizeB_sum hsz.1 hG _ hzG, sizeB_sum hsz.2 hU _ hzU, by linarith, ⟨S, 0, by rw [hu]; simp, hS, by norm_num⟩,
    fun hpos => ⟨gN u z * S, 0, by rw [hu]; simp, ?_, by norm_num⟩⟩
  have h1 := hS1 hpos
  rw [abs_mul, abs_of_pos hpos]
  generalize gN u z = g at hpos hg ⊢
  nlinarith [abs_nonneg S]

/-- **the units of a table are exact** at codes of size at most M in the columns it reads, with its gates at most 255,
and its selector at most 1 in size where a gate is positive -/
theorem table_unitAt {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) (z : ℕ → ℤ)
    (hM : ∀ t ∈ T.sk, |z t.col| ≤ M) (hMs : ∀ e ∈ T.sel, |z e.1| ≤ M) (hS : |T.sc + colSum T.sel z| ≤ 256)
    (hgate : ∀ x ∈ T.rows, gN x.1 z ≤ 255 ∧ (0 < gN x.1 z → |T.sc + colSum T.sel z| ≤ 1)) :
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
  refine unitAt_of (hok.sizes x.1 (by rw [← units_rows hl1 hl2]; exact List.mem_map_of_mem hx)) hcg hcu ?_ ?_
    (hgate x hx).1 (unit_forms hok hx z).2.1 hS (hgate x hx).2
  · intro e he
    cases hc : anc e.1
    · have hm : e ∈ nonAnc x.1.gl := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 17 _ _ hwg e hm
      unfold gExp at h1
      simp only [List.map_map, List.mem_map, Function.comp] at h1
      obtain ⟨t, ht, htc⟩ := h1
      have := hM t ht
      simp only [zz, hc, Bool.false_eq_true, if_false]
      rw [← htc]
      exact this.trans (le_max_left _ _)
    · exact hz1 _ hc
  · intro e he
    cases hc : anc e.1
    · have hm : e ∈ nonAnc x.1.ul := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 10 _ _ hwu e hm
      simp only [List.mem_map] at h1
      obtain ⟨e', he', he1⟩ := h1
      have := hMs e' he'
      simp only [zz, hc, Bool.false_eq_true, if_false]
      rw [← he1]
      exact this.trans (le_max_left _ _)
    · exact hz1 _ hc

end TM.Arith
