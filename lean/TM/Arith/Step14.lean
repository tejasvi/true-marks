/-
TM.Arith.Step14: the row after layer 14 at a MARK row after the look-up.
* `a1_sq`: the squares of what layer 13 writes add up to at most 168,361 (in units of 2^-28);
* `markIn14`, `units14_ok`: what the units of layer 14 see and need at the row after layer 13;
* `out14`: every entry of the row after layer 14 is the entry plus a2list 2^-14, exactly.
-/
import TM.Arith.Step13
import TM.Arith.Role14Z

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

variable {host : Net Vq dq Hq Gq mq Fq} {K : Kernel} {base : ℝ}

/-! ### Facts about the columns -/

theorem outs14_cols : tables14.all (fun T => T.outs.all (fun e => A2cols.contains e.1)) = true := by decide +kernel
theorem sel14 : tables14.all (fun T => T.sel.isEmpty && intEqB T.sc 1) = true := by decide +kernel
theorem A2cols_arith : A2cols.all (fun c => Q4.colArith.contains c) = true := by decide +kernel
theorem A12_disj : A2cols.all (fun c => !A1cols.contains c) = true := by decide +kernel
theorem A1_off : A1cols.all (fun c => !anc c && !vetoMask.testBit c) = true := by decide +kernel
theorem A2_off : A2cols.all (fun c => !anc c && !vetoMask.testBit c) = true := by decide +kernel
theorem units14_len : units14.length ≤ Fq := by decide +kernel

theorem vetoMask_of {c : ℕ} (h : vetoAt vetoT c ≠ none) : vetoMask.testBit c = true := by
  cases hb : vetoMask.testBit c
  · exact absurd (vetoAt_none_of_mask hb) h
  · rfl

theorem off_cols {l : List ℕ} (hl : l.all (fun c => !anc c && !vetoMask.testBit c) = true) {c : ℕ}
    (h : anc c = true ∨ vetoAt vetoT c ≠ none) : c ∉ l := by
  intro hc
  have := List.all_eq_true.mp hl c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  rcases h with h | h
  · rw [this.1] at h; exact absurd h (by decide)
  · rw [vetoMask_of h] at this; exact absurd this.2 (by decide)

theorem colDsum_off14 (c : ℕ) (hc : c ∉ A2cols) : colDsum tables14 c = 0 := by
  unfold colDsum
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hv
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨dd, _, rfl⟩ := List.mem_map.mp hw
  rw [coef_not_mem]
  · rfl
  · intro hm
    unfold dExp at hm
    have h1 := (zip_fst_sublist _ _).subset hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    have := List.all_eq_true.mp (List.all_eq_true.mp outs14_cols T hT) e he
    exact hc (List.elem_iff.mp this)

/-! ### The squares of what layer 13 writes -/

theorem sum_sq_coef {l : LinZ} (hnd : (l.map (·.1)).Nodup) (hlt : ∀ e ∈ l, e.1 < dq) :
    ∑ c : Fin dq, (LinZ.coef l c.val) ^ 2 = (l.map fun e => e.2 ^ 2).sum := by
  have h := sum_coef (d := dq) (LinZ.coef l) l hnd hlt
  rw [show (∑ c : Fin dq, (LinZ.coef l c.val) ^ 2) = ∑ c : Fin dq, LinZ.coef l c.val * LinZ.coef l c.val from
    Finset.sum_congr rfl fun c _ => sq _, h]
  congr 1
  apply List.map_congr_left
  intro e he
  rw [coef_of_mem_nodup hnd he, sq]

theorem sum_le_of {α : Type} (f g : α → ℤ) : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (sum_le_of f g l (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sq_le_of_abs {x B : ℤ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  have := abs_nonneg x
  rw [← sq_abs]; exact pow_le_pow_left₀ this h 2

theorem sq_le_one_of_bin {x : ℤ} (h : x = 0 ∨ x = 1) : x ^ 2 ≤ 1 := by rcases h with rfl | rfl <;> norm_num

/-- the bound of the square of what layer 13 writes into each of its columns -/
def bndList : LinZ :=
  ((List.range 8).flatMap fun i => (colXB.getD i []).map fun c => (c, (1:ℤ))) ++
  ((List.range 8).map fun i => (colXX.getD i 0, hM (mods.getD i 0) ^ 2)) ++
  ((List.range 8).map fun i => (colXL.getD i 0, (2 * hM (mods.getD i 0)) ^ 2)) ++
  ((List.range 8).map fun i => (colZS.getD i 0, (14 * hM (mods.getD i 0)) ^ 2)) ++
  [(colTs1, 64), (colTs2, 64), (colTV1, 64), (colTV2, 64), (colZB, 1)] ++
  (cmpPairs.flatMap fun P => (List.range 5).flatMap fun g => [((P.2.2.getD g (0, 0)).1, 1), ((P.2.2.getD g (0, 0)).2, 1)])

def bnd1 (c : ℕ) : ℤ := LinZ.coef bndList c

theorem bnd_xB : ∀ i < 8, ∀ b < (colXB.getD i []).length, bnd1 ((colXB.getD i []).getD b 0) = 1 := by decide +kernel
theorem bnd_xX : ∀ i < 8, bnd1 (colXX.getD i 0) = hM (mods.getD i 0) ^ 2 := by decide +kernel
theorem bnd_xL : ∀ i < 8, bnd1 (colXL.getD i 0) = (2 * hM (mods.getD i 0)) ^ 2 := by decide +kernel
theorem bnd_zs : ∀ i < 8, bnd1 (colZS.getD i 0) = (14 * hM (mods.getD i 0)) ^ 2 := by decide +kernel
theorem bnd_t : ∀ f < 4, bnd1 (tFields.getD f (.v1, 0)).2 = 64 := by decide +kernel
theorem bnd_zB : bnd1 colZB = 1 := by decide +kernel
theorem bnd_lt : ∀ p < 3, ∀ g < 5, bnd1 ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).1 = 1 := by decide +kernel
theorem bnd_eq : ∀ p < 3, ∀ g < 5, bnd1 ((cmpPairs.getD p (.v1, .v1, [])).2.2.getD g (0, 0)).2 = 1 := by decide +kernel
theorem bnd_sum : (A1cols.map bnd1).sum = 168361 := by decide +kernel

/-- **the squares of what layer 13 writes at a line the interface holds** add up to at most 168,361 -/
theorem a1_sq {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) : ((a1list z).map fun e => e.2 ^ 2).sum ≤ 168361 := by
  have hb : ∀ e ∈ a1list z, e.2 ^ 2 ≤ bnd1 e.1 :=
    a1list_cases z (fun e => e.2 ^ 2 ≤ bnd1 e.1)
      (fun i hi b hb => by rw [bnd_xB i hi b hb]; exact sq_le_one_of_bin (Sem.r1_xB hz (mods.getD i 0) b))
      (fun i hi => by rw [bnd_xX i hi]; exact sq_le_of_abs (Sem.r1_xX hz hok hsm hi))
      (fun i hi => by rw [bnd_xL i hi]; exact sq_le_of_abs (Sem.r1_xL hz hok hsm hi))
      (fun i hi => by rw [bnd_zs i hi]; exact sq_le_of_abs (Sem.r1_zs hz hok hsm hi))
      (fun f hf => by
        rw [bnd_t f hf]
        obtain ⟨h1, h2⟩ := Sem.r1_t hz hok hsm (tFields.getD f (.v1, 0)).1
        show (a1t z (tFields.getD f (.v1, 0)).1) ^ 2 ≤ 64
        nlinarith)
      (by rw [bnd_zB]; exact sq_le_one_of_bin (Sem.r1_zB hz))
      (fun p hp g hg => by rw [bnd_lt p hp g hg]; exact sq_le_one_of_bin (Sem.r1_lt hz _ _ g))
      (fun p hp g hg => by rw [bnd_eq p hp g hg]; exact sq_le_one_of_bin (Sem.r1_eq hz _ _ g))
  refine (sum_le_of _ (fun e => bnd1 e.1) _ hb).trans (le_of_eq ?_)
  rw [← bnd_sum, ← a1list_cols z, List.map_map]
  rfl

theorem A2_len : A2cols.length = 24 := by decide +kernel

/-- the squares of what layer 14 writes add up to at most 24, when every value is 0 or 1 -/
theorem a2_sq {y : ℕ → ℤ} (h : ∀ w ∈ a2list y, w.2 = 0 ∨ w.2 = 1) : ((a2list y).map fun e => e.2 ^ 2).sum ≤ 24 := by
  refine (sum_le_of _ (fun _ => (1:ℤ)) _ (fun e he => sq_le_one_of_bin (h e he))).trans (le_of_eq ?_)
  have : (a2list y).length = 24 := by rw [← A2_len, ← a2list_cols y, List.length_map]
  simp [List.map_const', List.sum_replicate, this]

/-! ### Layer 14 at a MARK row -/

theorem A1_lt : A1cols.all (fun c => Nat.blt c dq) = true := by decide +kernel

theorem a1_nd (z : ℕ → ℤ) : ((a1list z).map (·.1)).Nodup := by rw [a1list_cols]; exact A1cols_nodup

theorem a1_lt (z : ℕ → ℤ) : ∀ e ∈ a1list z, e.1 < dq := fun e he => by
  have h : e.1 ∈ A1cols := by rw [← a1list_cols z]; exact List.mem_map_of_mem he
  exact nblt_iff.mp (List.all_eq_true.mp A1_lt e.1 h)

theorem a1_sq_any {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : ((a1list (zRow r)).map fun e => e.2 ^ 2).sum ≤ 168361 := by
  cases pl with
  | some L =>
    exact a1_sq (Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))) (hpl L rfl)
      hr.small
  | none =>
    have hm : MalZ (zRow r) :=
      Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))
    have h0 : ∀ e ∈ a1list (zRow r), e.2 = 0 :=
      a1list_cases (zRow r) (fun e => e.2 = 0)
        (fun i _ b _ => by simp [a1xB, wfZ, hm.wf]) (fun i _ => by simp [a1xX, wfZ, hm.wf])
        (fun i _ => by simp [a1xL, wfZ, hm.wf]) (fun i _ => by simp [a1zs, wfZ, hm.wf])
        (fun f _ => by simp [a1t, wfZ, hm.wf]) (by simp [a1zB, wfZ, hm.wf]) (fun p _ g _ => by simp [a1lt, wfZ, hm.wf])
        (fun p _ g _ => by simp [a1eq, wfZ, hm.wf])
    rw [List.map_congr_left (fun e he => by rw [h0 e he]; norm_num : ∀ e ∈ a1list (zRow r), e.2 ^ 2 = (0:ℤ))]
    simp

theorem a2_bin {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : ∀ w ∈ a2list (z1 (zRow r)), w.2 = 0 ∨ w.2 = 1 := by
  have har : ∀ c ∈ Q4.colArith, zRow r c = 0 := fun c hc => zRow_arith hr hc
  cases pl with
  | some L =>
    exact Sem.r2_held (Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc)))
      (hpl L rfl) hr.small har
  | none =>
    exact Sem.r2_mal (Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))) har

theorem on14_any {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : On14 (z1 (zRow r)) := by
  have har : ∀ c ∈ Q4.colArith, zRow r c = 0 := fun c hc => zRow_arith hr hc
  cases pl with
  | some L =>
    exact on14_held (Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc)))
      (hpl L rfl) hr.small har
  | none =>
    exact on14_mal (Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))) har

theorem read14 {u : UnitP} (hu : u ∈ units14) {c : ℕ} (hc : anc c = false)
    (hb : bitsAt u.gl c ≠ 0 ∨ bitsAt u.ul c ≠ 0) : c ∈ A1cols := by
  obtain ⟨T, hT, huT⟩ := mem_units14 hu
  have hcol := List.all_eq_true.mp cols14_ok T hT
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcol
  rcases read_cols (allOK_mem allOK14 T hT) huT hc hb with ⟨t, ht, rfl⟩ | ⟨e, he, rfl⟩
  · exact mem_of_mask (hcol.1.1 t ht).1
  · exact mem_of_mask (hcol.1.2 e he).1

theorem arith_zero {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    {c : Fin dq} (hc : c.val ∈ A1cols) : (r c).val = 0 := by
  rw [← at'_val]; exact hr.arith c.val (List.elem_iff.mp (List.all_eq_true.mp A1cols_arith c.val hc))

theorem coef_off {l : LinZ} {c : ℕ} (h : c ∉ l.map (·.1)) : LinZ.coef l c = 0 := coef_not_mem h

/-- **what the units of layer 14 see at the row after layer 13** -/
theorem markIn14 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) (r1 : Fin dq → B16)
    (h1 : ∀ c, (r1 c).fin ∧ (r1 c).val = (r c).val + (LinZ.coef (a1list (zRow r)) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) :
    MarkIn units14 (z1 (zRow r)) r1 where
  fin c := by
    refine ⟨(h1 c).1, ?_⟩
    rw [(h1 c).2]
    have ha := (lr_small hr c).2
    have hb : |(LinZ.coef (a1list (zRow r)) c.val : ℝ)| ≤ 196 := by exact_mod_cast (write13 hr hpl c.val).2
    have h2 : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
    have h3 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    calc |(r c).val + (LinZ.coef (a1list (zRow r)) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)|
        ≤ |(r c).val| + |(LinZ.coef (a1list (zRow r)) c.val : ℝ)| * (2:ℝ) ^ (-14:ℤ) := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos h2]
      _ ≤ 1 + 196 * 1 := by nlinarith [abs_nonneg (LinZ.coef (a1list (zRow r)) c.val : ℝ)]
      _ ≤ 2 ^ 20 := by norm_num
  ancOne c h := by
    have hc := off_cols A1_off (Or.inl h)
    rw [(h1 c).2, coef_off (by rw [a1list_cols]; exact hc), lr_anc hr c h]; simp
  vetoZero c h := by
    have hc := off_cols A1_off (Or.inr h)
    rw [(h1 c).2, coef_off (by rw [a1list_cols]; exact hc), lr_veto hr c h]; simp
  read c ha _ hb := by
    obtain ⟨u, hu, hb'⟩ := hb
    have hc := read14 hu ha hb'
    rw [(h1 c).2, arith_zero hr hc, zero_add]
    unfold z1
    rw [zRow_arith hr (List.elem_iff.mp (List.all_eq_true.mp A1cols_arith c.val hc)), zero_add]
  sq := by
    have hcross : ∀ c : Fin dq, (r1 c).val ^ 2 =
        (r c).val ^ 2 + ((LinZ.coef (a1list (zRow r)) c.val : ℤ) ^ 2 : ℤ) * (2:ℝ) ^ (-28:ℤ) := by
      intro c
      rw [(h1 c).2]
      by_cases h0 : LinZ.coef (a1list (zRow r)) c.val = 0
      · rw [h0]; simp
      · have hc : c.val ∈ A1cols := by rw [← a1list_cols (zRow r)]; exact coef_mem_cols h0
        rw [arith_zero hr hc]
        push_cast
        rw [show (2:ℝ) ^ (-28:ℤ) = (2:ℝ) ^ (-14:ℤ) * (2:ℝ) ^ (-14:ℤ) by
          rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num]
        ring
    rw [Finset.sum_congr rfl fun c _ => hcross c, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hs : ∑ c : Fin dq, (((LinZ.coef (a1list (zRow r)) c.val : ℤ) ^ 2 : ℤ) : ℝ) ≤ 168361 := by
      have := sum_sq_coef (a1_nd (zRow r)) (a1_lt (zRow r))
      have h2 : ∑ c : Fin dq, (LinZ.coef (a1list (zRow r)) c.val) ^ 2 ≤ 168361 := by
        rw [this]; exact a1_sq_any hr hpl
      exact_mod_cast h2
    have hr2 := lr_sq hr
    have h28 : (0:ℝ) < (2:ℝ) ^ (-28:ℤ) := by positivity
    have h28' : (168361:ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 7 / 10000 := by norm_num
    nlinarith

theorem guard14 : tables14.all (fun T => !T.guarded) = true := by decide +kernel

theorem coef_z1 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) {c : ℕ} (hc : c ∈ A1cols) : |z1 (zRow r) c| ≤ 196 := by
  unfold z1
  rw [zRow_arith hr (List.elem_iff.mp (List.all_eq_true.mp A1cols_arith c hc)), zero_add]
  exact (write13 hr hpl c).2

/-- **the units of layer 14 at the row after layer 13** -/
theorem units14_ok {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) : UnitsOK units14 (z1 (zRow r)) (-14) := by
  have hon := on14_any hr hpl
  have hsel : ∀ T ∈ tables14, T.sel = [] ∧ T.sc = 1 := by
    intro T hT
    have := List.all_eq_true.mp sel14 T hT
    simp only [Bool.and_eq_true, List.isEmpty_iff] at this
    exact ⟨this.1, intEqB_iff.mp this.2⟩
  have hS : ∀ T ∈ tables14, T.sc + colSum T.sel (z1 (zRow r)) = 1 := by
    intro T hT; rw [(hsel T hT).1, (hsel T hT).2, colSum_nil]; ring
  have hgate : ∀ T ∈ tables14, ∀ x ∈ T.rows, gN x.1 (z1 (zRow r)) ≤ 255 := by
    intro T hT x hx
    have hg : T.guarded = false := by
      have := List.all_eq_true.mp guard14 T hT
      simpa using this
    exact (gates_on (allOK_mem allOK14 T hT) (hon.dom T hT) (fun h' => by rw [hg] at h'; exact absurd h' (by decide))
      (hon.kill T hT) hx).1
  refine ⟨units14_len, qchk14, unitStatic14, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units14 hu
    have hcol := List.all_eq_true.mp cols14_ok T hT
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcol
    refine table_unitAt2 (allOK_mem allOK14 T hT) (z1 (zRow r)) (fun t ht => coef_z1 hr hpl (mem_of_mask (hcol.1.1 t ht).1))
      (fun e he => by rw [(hsel T hT).1] at he; exact absurd he List.not_mem_nil) (by rw [hS T hT]; norm_num)
      (fun x hx => ⟨hgate T hT x hx, fun _ => by rw [hS T hT]; norm_num⟩) u huT
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units14 hu
    exact dec_of_table (allOK_mem allOK14 T hT) u huT
  · intro c
    have h := sz_tables (z1 (zRow r)) c.val 255 (by norm_num) tables14 (fun T hT => allOK_mem allOK14 T hT) (by
      intro T hT x hx
      rw [(unit_forms (allOK_mem allOK14 T hT) hx (z1 (zRow r))).2.1, hS T hT, mul_one,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le (hgate T hT x hx) (by norm_num))
    have hd : 255 * colDsum tables14 c.val ≤ 2 ^ 24 := by
      by_cases hc : c.val ∈ A2cols
      · have := intLeB_iff.mp (List.all_eq_true.mp dsum14 c.val hc)
        linarith
      · rw [colDsum_off14 c.val hc]; norm_num
    exact h.trans hd
  · intro c
    unfold units14
    rw [outN_flatMap, layer14_on hon c.val]
    refine (coef_small (by norm_num) (fun e he => ?_) c.val).trans (by norm_num : (1:ℤ) ≤ 256)
    rcases a2_bin hr hpl e he with h | h <;> rw [h] <;> norm_num

theorem write14 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    (hpl : LineOK pl) (c : ℕ) :
    outN (-14) units14 (z1 (zRow r)) c = LinZ.coef (a2list (z1 (zRow r))) c ∧
      |LinZ.coef (a2list (z1 (zRow r))) c| ≤ 1 := by
  unfold units14
  rw [outN_flatMap, layer14_on (on14_any hr hpl) c]
  refine ⟨rfl, coef_small (by norm_num) (fun e he => ?_) c⟩
  rcases a2_bin hr hpl e he with h | h <;> rw [h] <;> norm_num

/-- **the row after layer 14 at a MARK row**: the row after layer 13 plus a2list 2^-14, exactly -/
theorem out14 (hK : KernelRules K base host) {T : ℕ} (hT : T ≤ 4096) (x1 : Fin T → Fin dq → B16)
    (hall : ∀ i c, (x1 i c).fin ∧ |(x1 i c).val| ≤ 2 ^ 20) (j : Fin T) {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ}
    {r : Fin dq → B16} (hr : LookRow pl lk r) (hpl : LineOK pl)
    (h1 : ∀ c, (x1 j c).fin ∧ (x1 j c).val = (r c).val + (LinZ.coef (a1list (zRow r)) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ))
    (c : Fin dq) :
    (K.layer host.grp (layerOf vetoT units14) x1 j c).fin ∧
      (K.layer host.grp (layerOf vetoT units14) x1 j c).val =
        (x1 j c).val + (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  have hu := units14_ok hr hpl
  have hin := markIn14 hr hpl (x1 j) h1
  obtain ⟨hw, hsz⟩ := write14 hr hpl c.val
  by_cases h0 : LinZ.coef (a2list (z1 (zRow r))) c.val = 0
  · have := mark_exact hK hu hT x1 hall j hin c (b := x1 j c) (hall j c).1 (by rw [hw, h0]; simp)
      ((hall j c).2.trans (by norm_num))
    rw [h0]; simpa using this
  · have hcol : c.val ∈ A2cols := by
      have := coef_mem_cols h0
      rwa [a2list_cols] at this
    have hz : (x1 j c).val = 0 := by
      rw [(h1 c).2]
      have hnA1 : c.val ∉ A1cols := by
        intro h'
        have := List.all_eq_true.mp A12_disj c.val hcol
        simp only [Bool.not_eq_true'] at this
        have h2 : A1cols.contains c.val = true := List.elem_iff.mpr h'
        rw [h2] at this; exact absurd this (by decide)
      rw [coef_off (by rw [a1list_cols]; exact hnA1)]
      rw [← at'_val, hr.arith c.val (List.elem_iff.mp (List.all_eq_true.mp A2cols_arith c.val hcol))]
      simp
    obtain ⟨hb1, hb2⟩ := encode_val _ _ (encOk14 (hsz.trans (by norm_num)))
    have := mark_exact hK hu hT x1 hall j hin c hb1 (by rw [hw, hz, hb2, zero_add])
      (by rw [hb2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
          have h1' : |(LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)| ≤ 1 := by exact_mod_cast hsz
          have h2 : (2:ℝ) ^ (-14:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
          have h3 : (1:ℝ) ≤ (2:ℝ) ^ (120:ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
          nlinarith [abs_nonneg (LinZ.coef (a2list (z1 (zRow r))) c.val : ℝ)])
    rw [this.2, hb2, hz, zero_add]
    exact ⟨this.1, rfl⟩

end TM.Arith
