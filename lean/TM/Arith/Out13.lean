/-
TM.Arith.Out13: layer 13 at a MARK row after the look-up.
* `units13_ok`: the units of layer 13 at the row's codes (`UnitsOK`), for a line the interface holds and for one it does
  not hold;
* `out13`: every entry of the row after layer 13 is the entry plus a1list 2^-14, exactly.
-/
import TM.Arith.Units13
import TM.Arith.Sem.PChain

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### The codes of the row -/

theorem zRow_bin {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) {c : ℕ}
    (hc : c ∈ ifaceCols) : zRow r c = 0 ∨ zRow r c = 1 := by
  have h := zRow_code hr c (List.mem_append_left _ hc)
  rcases iface_read hr c hc with h0 | h1
  · left
    rw [h0] at h
    have : (zRow r c : ℝ) = 0 := by
      have h2 : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
      nlinarith [h]
    exact_mod_cast this
  · right
    rw [h1] at h
    unfold cv at h
    simp only [if_true] at h
    have h2 : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
    have : (zRow r c : ℝ) = 1 := by
      have h3 : ((zRow r c : ℝ) - 1) * (2:ℝ) ^ (-14:ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · linarith
    exact_mod_cast this

theorem zRow_arith {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) {c : ℕ}
    (hc : c ∈ Q4.colArith) : zRow r c = 0 := by
  unfold zRow; rw [hr.arith c hc]; simp

/-! ### The layer as a sum of its tables -/

theorem outN_flatMap (eo : ℤ) (z : ℕ → ℤ) (c : ℕ) : ∀ (Ts : List RampT),
    outN eo (Ts.flatMap RampT.units) z c = (Ts.map fun T => tabSum eo T z c).sum
  | [] => rfl
  | T :: Ts => by
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← outN_flatMap eo z c Ts]
    unfold outN tabSum
    rw [List.map_append, List.sum_append]

theorem rows_dd {T : RampT} (h1 : T.units.length = T.us.length) (h2 : T.units.length = T.dd.length) :
    T.rows.map (·.2.2) = T.dd := by
  unfold RampT.rows
  rw [show (fun x : UnitP × RampU × List ℤ => x.2.2) = Prod.snd ∘ Prod.snd from rfl, ← List.map_map,
    List.map_snd_zip (by simp only [List.length_zip]; omega), List.map_snd_zip (by omega)]

/-- the accumulated sizes in a column of the units of a list of checked tables -/
theorem sz_tables {wfc : ℕ} {eo M : ℤ} (z : ℕ → ℤ) (c : ℕ) (B : ℤ) (hB0 : 0 ≤ B) : ∀ (Ts : List RampT),
    (∀ T ∈ Ts, TableOK wfc eo M T) → (∀ T ∈ Ts, ∀ x ∈ T.rows, |max (gN x.1 z) 0 * uN x.1 z| ≤ B) →
    ((Ts.flatMap RampT.units).map fun u => |coefAt u.dl (fun _ => eo - 7) c * (max (gN u z) 0 * uN u z)|).sum ≤
      B * colDsum Ts c
  | [], _, _ => by simp [colDsum]
  | T :: Ts, hok, hB => by
    have ih := sz_tables z c B hB0 Ts (fun T' hT' => hok T' (List.mem_cons_of_mem _ hT'))
      (fun T' hT' => hB T' (List.mem_cons_of_mem _ hT'))
    rw [List.flatMap_cons, List.map_append, List.sum_append]
    unfold colDsum at ih ⊢
    rw [List.map_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ ih
    have hokT := hok T List.mem_cons_self
    obtain ⟨hl1, hl2⟩ := skOK_len hokT.head
    have e1 : (T.units.map fun u => |coefAt u.dl (fun _ => eo - 7) c * (max (gN u z) 0 * uN u z)|).sum =
        (T.rows.map fun x => |coefAt x.1.dl (fun _ => eo - 7) c * (max (gN x.1 z) 0 * uN x.1 z)|).sum := by
      rw [← units_rows hl1 hl2, List.map_map]; rfl
    have e2 : (T.dd.map fun dd => iabs (LinZ.coef (dExp T dd) c)).sum =
        (T.rows.map fun x => iabs (LinZ.coef (dExp T x.2.2) c)).sum := by
      rw [← rows_dd hl1 hl2, List.map_map]; rfl
    rw [e1, e2, ← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro x hx
    rw [(unit_forms hokT hx z).2.2 c, abs_mul, iabs_eq, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB T List.mem_cons_self x hx) (abs_nonneg _)

theorem colDsum_off (c : ℕ) (hc : c ∉ A1cols) : colDsum tables13 c = 0 := by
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
    have := List.all_eq_true.mp (List.all_eq_true.mp outs13_cols T hT) e he
    exact hc (List.elem_iff.mp this)

/-! ### The units of layer 13 at the codes of a MARK row -/

theorem hM_le : ∀ i < 8, hM (mods.getD i 0) ≤ 14 := by decide

theorem coef_small {B : ℤ} (hB : 0 ≤ B) : ∀ {l : LinZ}, (∀ e ∈ l, |e.2| ≤ B) → ∀ c, |LinZ.coef l c| ≤ B
  | [], _, _ => by simp [LinZ.coef, hB]
  | e :: l, h, c => by
    simp only [LinZ.coef]
    split_ifs
    · exact h e List.mem_cons_self
    · exact coef_small hB (fun e' he' => h e' (List.mem_cons_of_mem _ he')) c

/-- the values of a1list at a line the interface holds are at most 196 in size -/
theorem a1_small {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) : ∀ e ∈ a1list z, |e.2| ≤ 196 :=
  a1list_cases z (fun e => |e.2| ≤ 196)
    (fun i _ b _ => by rcases Sem.r1_xB hz (mods.getD i 0) b with h | h <;> rw [h] <;> norm_num)
    (fun i hi => (Sem.r1_xX hz hok hsm hi).trans (by have := hM_le i hi; linarith))
    (fun i hi => (Sem.r1_xL hz hok hsm hi).trans (by have := hM_le i hi; linarith))
    (fun i hi => (Sem.r1_zs hz hok hsm hi).trans (by have := hM_le i hi; linarith))
    (fun f _ => by
      obtain ⟨h1, h2⟩ := Sem.r1_t hz hok hsm (tFields.getD f (.v1, 0)).1
      rw [abs_le]; constructor <;> linarith)
    (by rcases Sem.r1_zB hz with h | h <;> rw [h] <;> norm_num)
    (fun p _ g _ => by rcases Sem.r1_lt hz (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g
      with h | h <;> rw [h] <;> norm_num)
    (fun p _ g _ => by rcases Sem.r1_eq hz (cmpPairs.getD p (.v1, .v1, [])).1 (cmpPairs.getD p (.v1, .v1, [])).2.1 g
      with h | h <;> rw [h] <;> norm_num)

theorem dec_of_table {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) :
    ∀ u ∈ T.units, rowDec u.dl (fun _ => eo - 7) = true := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  obtain ⟨hs, _⟩ := headOK_parts hok.head
  obtain ⟨_, _, _, _, _, _, _, _, hndo, _⟩ := skOK_parts hs
  intro u hu
  rw [← units_rows hl1 hl2] at hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  have hrow := hok.rows x hx
  unfold rowTest at hrow
  obtain ⟨_, _, _, _, _, _, _, _, _, hwd⟩ := unitOK_parts hrow
  have hnd : ((dExp T x.2.2).map (·.1)).Nodup := by
    unfold dExp
    exact hndo.sublist (zip_fst_sublist _ _)
  unfold rowDec
  rw [List.all_eq_true]
  exact (walkE_spec (eo - 7) (dExp T x.2.2) x.1.dl hnd hwd).2

theorem units13_len : units13.length ≤ Fq := by decide +kernel

/-- the codes of a MARK row on the columns the tables of layer 13 read are 0 or 1 -/
theorem cols13_bin {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r)
    {T : RampT} (hT : T ∈ tables13) :
    (∀ t ∈ T.sk, zRow r t.col = 0 ∨ zRow r t.col = 1) ∧ (∀ e ∈ T.sel, zRow r e.1 = 0 ∨ zRow r e.1 = 1) ∧
    (∀ e ∈ T.arg, zRow r e.1 = 0 ∨ zRow r e.1 = 1) := by
  have hc := List.all_eq_true.mp cols13_ok T hT
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact ⟨fun t ht => zRow_bin hr (mem_of_mask (hc.1.1 t ht).1), fun e he => zRow_bin hr (mem_of_mask (hc.1.2 e he).1),
    fun e he => zRow_bin hr (mem_of_mask (hc.2 e he))⟩

theorem abs_le_one_of_bin {x : ℤ} (h : x = 0 ∨ x = 1) : |x| ≤ 1 := by rcases h with rfl | rfl <;> simp

/-- **the units of layer 13 at a MARK row of a line the interface holds** -/
theorem units13_held {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow (some L) lk r)
    (hok : lineOk L = true) : UnitsOK units13 (zRow r) (-14) := by
  have hz : IfaceZ L lk (zRow r) :=
    Sem.ifaceZ_of_iface hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))
  have hon : On13 (zRow r) := ⟨hz.wf, on13_dom (ifaceZ_bcd hz)⟩
  have hgate : ∀ T ∈ tables13, ∀ x ∈ T.rows, gN x.1 (zRow r) ≤ 255 ∧
      |T.sc + colSum T.sel (zRow r)| ≤ 2 := by
    intro T hT x hx
    obtain ⟨hok', hd, hg⟩ := on13_table hon hT
    have hkb : ∀ e ∈ T.kill, zRow r e.1 = 0 ∨ zRow r e.1 = 1 := by
      intro e he; rw [kill13_nil T hT] at he; exact absurd he List.not_mem_nil
    exact ⟨(gates_on hok' hd hg hkb hx).1, sel_held hT hz (cols13_bin hr hT).2.1⟩
  refine ⟨units13_len, qchk13, unitStatic13, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units13 hu
    obtain ⟨hb1, hb2, _⟩ := cols13_bin hr hT
    exact table_unitAt2 (allOK_mem allOK13 T hT) (zRow r) (fun t ht => abs_le_one_of_bin (hb1 t ht))
      (fun e he => abs_le_one_of_bin (hb2 e he)) ((sel_bin hT hb2).trans (by norm_num))
      (fun x hx => ⟨(hgate T hT x hx).1, fun _ => (hgate T hT x hx).2⟩) u huT
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units13 hu
    exact dec_of_table (allOK_mem allOK13 T hT) u huT
  · intro c
    have h := sz_tables (zRow r) c.val 510 (by norm_num) tables13 (fun T hT => allOK_mem allOK13 T hT) (by
      intro T hT x hx
      obtain ⟨hg1, hS⟩ := hgate T hT x hx
      rw [(unit_forms (allOK_mem allOK13 T hT) hx (zRow r)).2.1, abs_mul, abs_of_nonneg (le_max_right _ _)]
      have h1 : max (gN x.1 (zRow r)) 0 ≤ 255 := max_le hg1 (by norm_num)
      generalize max (gN x.1 (zRow r)) 0 = g at h1 ⊢
      generalize T.sc + colSum T.sel (zRow r) = S at hS ⊢
      by_cases hg : 0 ≤ g
      · calc g * |S| ≤ 255 * 2 := mul_le_mul h1 hS (abs_nonneg _) (by norm_num)
          _ = 510 := by norm_num
      · have : g * |S| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
        linarith)
    have hd : 510 * colDsum tables13 c.val ≤ 2 ^ 24 := by
      by_cases hc : c.val ∈ A1cols
      · have := intLeB_iff.mp (List.all_eq_true.mp dsum13 c.val hc)
        linarith
      · rw [colDsum_off c.val hc]; norm_num
    exact h.trans hd
  · intro c
    unfold units13
    rw [outN_flatMap, layer13_on hon c.val]
    exact (coef_small (by norm_num) (a1_small hz hok hr.small) c.val).trans (by norm_num)

/-- **the units of layer 13 at a MARK row of a line the interface does not hold** -/
theorem units13_mal {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow none lk r) :
    UnitsOK units13 (zRow r) (-14) := by
  have hm : MalZ (zRow r) := Sem.malZ_of_malformed hr.codes (fun c hc => zRow_code hr c (List.mem_append_left _ hc))
  have hw0 : zRow r 1559 = 0 := by rw [← cWF_eq]; exact hm.wf
  have hoff : ∀ T ∈ tables13, ∀ x ∈ T.rows, gN x.1 (zRow r) ≤ -1 := by
    intro T hT x hx
    have hkb : ∀ e ∈ T.kill, zRow r e.1 = 0 ∨ zRow r e.1 = 1 := by
      intro e he; rw [kill13_nil T hT] at he; exact absurd he List.not_mem_nil
    exact gates_off (allOK_mem allOK13 T hT) (List.all_eq_true.mp guard13 T hT) hw0 (cols13_bin hr hT).2.2 hkb hx
  refine ⟨units13_len, qchk13, unitStatic13, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units13 hu
    obtain ⟨hb1, hb2, _⟩ := cols13_bin hr hT
    exact table_unitAt2 (allOK_mem allOK13 T hT) (zRow r) (fun t ht => abs_le_one_of_bin (hb1 t ht))
      (fun e he => abs_le_one_of_bin (hb2 e he)) ((sel_bin hT hb2).trans (by norm_num))
      (fun x hx => ⟨by linarith [hoff T hT x hx], fun h => absurd h (by linarith [hoff T hT x hx])⟩) u huT
  · intro u hu
    obtain ⟨T, hT, huT⟩ := mem_units13 hu
    exact dec_of_table (allOK_mem allOK13 T hT) u huT
  · intro c
    have h := sz_tables (zRow r) c.val 0 le_rfl tables13 (fun T hT => allOK_mem allOK13 T hT) (by
      intro T hT x hx
      rw [max_eq_right (by linarith [hoff T hT x hx]), zero_mul, abs_zero])
    exact h.trans (by norm_num)
  · intro c
    unfold units13
    rw [outN_flatMap, layer13_off hm.wf (fun T hT e he => (cols13_bin hr hT).2.2 e he) c.val]
    rw [coef_zero_vals (fun e he => ?_) c.val]
    · norm_num
    · exact a1list_cases (zRow r) (fun e => e.2 = 0)
        (fun i _ b _ => by simp [a1xB, wfZ, hm.wf]) (fun i _ => by simp [a1xX, wfZ, hm.wf])
        (fun i _ => by simp [a1xL, wfZ, hm.wf]) (fun i _ => by simp [a1zs, wfZ, hm.wf])
        (fun f _ => by simp [a1t, wfZ, hm.wf]) (by simp [a1zB, wfZ, hm.wf]) (fun p _ g _ => by simp [a1lt, wfZ, hm.wf])
        (fun p _ g _ => by simp [a1eq, wfZ, hm.wf]) e he

end TM.Arith
