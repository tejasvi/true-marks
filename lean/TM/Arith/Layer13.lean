/-
TM.Arith.Layer13: layer 13 at a MARK row after the look-up.
* the facts of a `LookRow` as the units see them (anchors, veto columns, size, squares);
* `read_cols`: a unit of a table reads only the columns of the table's skeleton and selector (besides anchors);
* the units of layer 13 at the codes of the row (`UnitsOK`), for a line the interface holds and for one it does not hold;
* `out13`: the row after layer 13 is the row plus a1list 2^-14, exactly.
-/
import TM.Arith.MarkG

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### A MARK row after the look-up -/

theorem at'_val (r : Fin dq → B16) (c : Fin dq) : at' r c.val = (r c).val := by
  unfold at'; rw [dif_pos c.isLt]

theorem lr_anc {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) (c : Fin dq)
    (h : anc c.val = true) : (r c).val = 1 := by
  rw [← at'_val]; exact hr.anchors c.val ((anc_iff c.val).mp h)

theorem lr_veto {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) (c : Fin dq)
    (h : vetoAt vetoT c.val ≠ none) : (r c).val = 0 := by
  rw [← at'_val]; exact hr.veto c.val (vetoT_supp h)

theorem sq_split (r : Fin dq → B16) :
    ∑ c, (r c).val ^ 2 = ∑ c, (if c.val ∈ Q4.anchors then (r c).val ^ 2 else 0) + normRest r := by
  unfold normRest
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> ring

theorem lr_sq {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) :
    ∑ c, (r c).val ^ 2 ≤ 10 + 356 / 10000 := by
  rw [sq_split]
  have h1 : ∑ c : Fin dq, (if c.val ∈ Q4.anchors then (r c).val ^ 2 else 0) =
      ∑ c : Fin dq, (if c.val ∈ Q4.anchors then (1:ℝ) else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [← at'_val, hr.anchors c.val h]; norm_num
    · rfl
  have h2 : ∑ c : Fin dq, (if c.val ∈ Q4.anchors then (1:ℝ) else 0) = 10 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter fun c : Fin dq => c.val ∈ Q4.anchors).card = 10 := by decide
    rw [this]; norm_num
  rw [h1, h2]
  linarith [hr.budget]

theorem lr_small {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) (c : Fin dq) :
    (r c).fin ∧ |(r c).val| ≤ 1 := by
  refine ⟨hr.fin c, ?_⟩
  by_cases ha : c.val ∈ Q4.anchors
  · rw [← at'_val, hr.anchors c.val ha]; norm_num
  · have h1 : (r c).val ^ 2 ≤ normRest r := by
      unfold normRest
      have := Finset.single_le_sum (f := fun c' : Fin dq => if c'.val ∈ Q4.anchors then (0:ℝ) else (r c').val ^ 2)
        (fun c' _ => by split_ifs <;> positivity) (Finset.mem_univ c)
      simpa [ha] using this
    have h2 := hr.budget
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((r c).val - 1), sq_nonneg ((r c).val + 1)]

/-! ### What a unit reads -/

theorem read_cols {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T) {u : UnitP} (hu : u ∈ T.units) {c : ℕ}
    (hc : anc c = false) (hb : bitsAt u.gl c ≠ 0 ∨ bitsAt u.ul c ≠ 0) :
    (∃ t ∈ T.sk, t.col = c) ∨ (∃ e ∈ T.sel, e.1 = c) := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  rw [← units_rows hl1 hl2] at hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  have hrow := hok.rows x hx
  unfold rowTest at hrow
  obtain ⟨_, _, _, hwg, _, _, hwu, _⟩ := unitOK_parts hrow
  rcases hb with hb | hb
  · left
    rcases bitsAt_cases x.1.gl c with h0 | ⟨e, he, rfl, _⟩
    · exact absurd h0 hb
    · have hm : e ∈ nonAnc x.1.gl := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 17 _ _ hwg e hm
      unfold gExp at h1
      simp only [List.map_map, List.mem_map, Function.comp] at h1
      exact h1
  · right
    rcases bitsAt_cases x.1.ul c with h0 | ⟨e, he, rfl, _⟩
    · exact absurd h0 hb
    · have hm : e ∈ nonAnc x.1.ul := by
        unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩
      have h1 := walkE_sub 10 _ _ hwu e hm
      simp only [List.mem_map] at h1
      exact h1

/-- a unit of layer 13 reads only interface columns (besides anchors) -/
theorem read13 {u : UnitP} (hu : u ∈ units13) {c : ℕ} (hc : anc c = false)
    (hb : bitsAt u.gl c ≠ 0 ∨ bitsAt u.ul c ≠ 0) : c ∈ ifaceCols := by
  obtain ⟨T, hT, huT⟩ := mem_units13 hu
  have hcol := List.all_eq_true.mp cols13_ok T hT
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcol
  rcases read_cols (allOK_mem allOK13 T hT) huT hc hb with ⟨t, ht, rfl⟩ | ⟨e, he, rfl⟩
  · exact mem_of_mask (hcol.1.1 t ht).1
  · exact mem_of_mask (hcol.1.2 e he).1

/-- **what the units of layer 13 see at a MARK row** -/
theorem markIn13 {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (hr : LookRow pl lk r) :
    MarkIn units13 (zRow r) r where
  fin c := ⟨(lr_small hr c).1, (lr_small hr c).2.trans (by norm_num)⟩
  ancOne c h := lr_anc hr c h
  vetoZero c h := lr_veto hr c h
  read c ha _ hb := by
    obtain ⟨u, hu, hb'⟩ := hb
    rw [← at'_val]
    exact zRow_code hr c.val (List.mem_append_left _ (read13 hu ha hb'))
  sq := (lr_sq hr).trans (by norm_num)

end TM.Arith
