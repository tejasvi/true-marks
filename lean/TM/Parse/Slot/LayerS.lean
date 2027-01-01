/-
TM.Parse.Slot.LayerS: **a slot layer at a MARK row** (`layer_mark`): the layer's output at the MARK is the MARK row in integer form
with the next integer row.  The attention (TM.Parse.Slot.attn_row, lemma S), the exact norm (`nrow_slot`: NRowS), the name gates
by GateFactsS (their firing, firesS, is the model's firedS for the window: `fires_iff`), the MLP (TM.Parse.Slot.mlp_modelT) and
the residual additions (exact; the copies cancel at the head columns).
-/
import TM.Parse.Slot.NormS
import TM.Parse.Slot.MlpS4

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM TM.Parse NetSem2.M3 M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the checks of a slot layer's unit table**: unit indices distinct, no token the MARK, every unit that reads a head in the
table -/
structure TblData (B : BlockData) (tbl : List (Nat × Nat × Nat)) : Prop where
  nd : (tbl.map (·.1)).Nodup
  mark : tbl.all (fun e => e.2.2 != Q4.markId) = true
  heads : B.g.all (fun r => !(r.rest.any (fun e => (hcols B).contains e.1)) || tbl.any (fun e => e.1 == r.i)) = true

/-- 16 times a bf16 number between 2^-100 and 2^20 in size is a bf16 number with exponent field at least 2 -/
theorem scale_up16 (n : B16) (hlo : (2:ℝ) ^ (-100:ℤ) ≤ |n.val|) (hhi : |n.val| ≤ 2 ^ 20) :
    ∃ w : B16, w.fin ∧ w.val = 16 * n.val ∧ 2 ≤ w.ex := by
  have hex1 : 27 ≤ n.ex := ex_ge_of (by norm_num) (by rw [show ((27:ℕ):ℤ) - 127 = -100 by norm_num]; exact hlo)
  have hex2 : n.ex ≤ 147 := ex_le_of (by omega)
    (by rw [show ((147:ℕ):ℤ) - 127 = ((20:ℕ):ℤ) by norm_num, zpow_natCast]; exact hhi)
  have hr := val_rep n (by omega)
  set m : ℤ := if n.neg then -((128 + n.fr : ℕ) : ℤ) else ((128 + n.fr : ℕ) : ℤ) with hm
  have hmb : |m| ≤ 256 := by
    have := n.fr_lt
    rw [hm]; split_ifs <;> push_cast <;> [rw [abs_neg]; skip] <;> rw [abs_of_nonneg (by positivity)] <;> omega
  obtain ⟨w, hwf, hwv⟩ := B16.exists_val m ((n.ex : ℤ) - 130) hmb (by omega) (by omega)
  have hval : w.val = 16 * n.val := by
    rw [hwv, hr, hm, show ((n.ex : ℤ) - 130) = 4 + ((n.ex : ℤ) - 134) by ring, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    push_cast; norm_num; ring
  refine ⟨w, hwf, hval, ex_ge_two ?_⟩
  rw [hval, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  calc (2:ℝ) ^ (-125:ℤ) ≤ 16 * (2:ℝ) ^ (-100:ℤ) := by norm_num [zpow_neg]
    _ ≤ 16 * |n.val| := by gcongr

/-- the model's output at a head column is 0: its down row is the feature erasure, whose model value is 0 -/
theorem outI_hc {B : BlockData} {vq : Nat} (hM : MlpData B vq) (hDn : DnData B vq) (z : ℕ → ℤ) (fired : ℕ → Bool)
    {c : ℕ} (hc : c ∈ hcols B) : outI B z fired c = 0 := by
  obtain ⟨rd, hf⟩ : ∃ rd, B.dn.find? (fun r => r.i == c) = some rd := by
    have := List.all_eq_true.mp hDn.all c hc
    cases h : B.dn.find? (fun r => r.i == c) with
    | none => rw [h] at this; exact absurd this (by decide)
    | some rd => exact ⟨rd, rfl⟩
  have hcc : (hcols B).contains rd.i = true := by rw [find_i hf]; exact List.contains_iff_mem.mpr hc
  obtain ⟨jc, hrr, hjc, hupc⟩ := dnOn_shape hDn (find_mem hf) hcc
  rw [find_i hf] at hupc
  unfold outI
  rw [restOf_found hf, hrr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hh : hidI B z fired jc = 0 := by
    obtain ⟨ru, hfu⟩ : ∃ ru, B.u.find? (fun r => r.i == jc) = some ru := by
      unfold upCol restOf at hupc
      cases h : B.u.find? (fun r => r.i == jc) with
      | none => rw [h] at hupc; simp at hupc
      | some ru => exact ⟨ru, rfl⟩
    have hok := List.all_eq_true.mp hM.up ru (find_mem hfu)
    unfold upOK at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨_, hok2⟩ := hok
    have her := List.all_eq_true.mp hM.eraseG ru (find_mem hfu)
    match hr : ru.rest, hok2, her with
    | [(c0, bu)], hok2, her =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok2
      obtain ⟨⟨hbu, -⟩, -⟩ := hok2
      subst hbu
      have hru : restOf B.u jc = some [(c0, 14848)] := by rw [restOf_found hfu, hr]
      have hc0 : c0 = c := by
        unfold upCol at hupc; rw [hru] at hupc; simpa using hupc
      subst hc0
      have hcc' : (hcols B).contains c0 = true := List.contains_iff_mem.mpr hc
      simp only [hcc', Bool.not_true, Bool.false_or, beq_iff_eq, find_i hfu] at her
      have hrh : readsHead B jc = false := by
        unfold readsHead; rw [her]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        cases h : (hcols B).contains 1 with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h) (fun h1 => hM.hca 1 h1 (by decide))
      unfold hidI
      rw [hru]
      simp only [hrh, hcc', Bool.false_eq_true, ite_false, ite_true]
    | [], hok2, _ => simp at hok2
    | _ :: _ :: _, hok2, _ => simp at hok2
  rw [hh, mul_zero]


theorem find_nodup3 {tbl : List (Nat × Nat × Nat)} (hnd : (tbl.map (·.1)).Nodup) {j s t : ℕ} (hm : (j, s, t) ∈ tbl) :
    tbl.find? (fun e => e.1 == j) = some (j, s, t) := by
  induction tbl with
  | nil => simp at hm
  | cons e tbl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hm with h | h
    · subst h; simp
    · have hne : e.1 ≠ j := fun e' => hnd.1 ⟨(j, s, t), h, e'.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h

theorem uniq3 {tbl : List (Nat × Nat × Nat)} (hnd : (tbl.map (·.1)).Nodup) {j s t s' t' : ℕ} (hm : (j, s, t) ∈ tbl)
    (hm' : (j, s', t') ∈ tbl) : s' = s ∧ t' = t := by
  induction tbl with
  | nil => simp at hm
  | cons e tbl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hm with h | h <;> rcases List.mem_cons.mp hm' with h' | h'
    · rw [← h] at h'; simp only [Prod.mk.injEq, true_and] at h'; exact ⟨h'.1, h'.2⟩
    · exact absurd ⟨(j, s', t'), h', by rw [← h]⟩ hnd.1
    · exact absurd ⟨(j, s, t), h, by rw [← h']⟩ hnd.1
    · exact ih hnd.2 h h'

/-- **the name units' firing at a MARK**: firesS (the gate facts' form) is the model's firedS for the window -/
theorem fires_iff {B : BlockData} {tbl : List (Nat × Nat × Nat)} (hTb : TblData B tbl) {T : ℕ} (ts : Fin T → Fin Vq)
    (z : ℕ → ℤ) (p : Fin T) (hsp : ∀ s, selPlace z s ≤ p.val) (j : ℕ) (hj : ∃ s t, (j, s, t) ∈ tbl) :
    firesS tbl (fun js => ts js ≠ q4.MARK) ts z p j ↔ firedS tbl (winAt ts p.val) z j = true := by
  obtain ⟨s, t, hm⟩ := hj
  have hfind : tbl.find? (fun e => e.1 == j) = some (j, s, t) := find_nodup3 hTb.nd hm
  have huniq : ∀ s' t', (j, s', t') ∈ tbl → s' = s ∧ t' = t := fun s' t' hm' => uniq3 hTb.nd hm hm'
  have htm : t ≠ Q4.markId := by
    have := List.all_eq_true.mp hTb.mark (j, s, t) hm
    simpa using this
  have hsp' := hsp s
  have hwin : winAt ts p.val (selPlace z s) = (ts ⟨p.val - selPlace z s, by have := p.isLt; omega⟩).val := by
    unfold winAt
    rw [dif_pos ⟨hsp', by have := p.isLt; omega⟩]
  unfold firedS
  rw [hfind]
  simp only [Bool.and_eq_true, beq_iff_eq, hwin]
  constructor
  · rintro ⟨s', t', hm', hfl, js, hjs, -, htok⟩
    obtain ⟨e1, e2⟩ := huniq s' t' hm'
    subst e1; subst e2
    refine ⟨hfl, ?_⟩
    have : js = ⟨p.val - selPlace z s', by have := p.isLt; omega⟩ := Fin.ext (by simp only; omega)
    rw [← this]; exact htok
  · rintro ⟨hfl, htok⟩
    refine ⟨s, t, hm, hfl, ⟨p.val - selPlace z s, by have := p.isLt; omega⟩, by simp only; omega, ?_, htok⟩
    intro hM
    apply htm
    rw [← htok, hM]
    rfl

end TM.Parse.Slot

#print axioms TM.Parse.Slot.scale_up16
#print axioms TM.Parse.Slot.outI_hc
#print axioms TM.Parse.Slot.fires_iff
