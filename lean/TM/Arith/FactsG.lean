/-
TM.Arith.FactsG: kernel-checked facts about the tables of layers 13 and 14 and the units of layer 15 that the MARK step
needs, and what they give.
* the digits of the argument blocks of layer 13 (`blk13`, `tupAt`): at BCD codes every block holds one of its values;
* the columns the units read: interface columns (layer 13), layer 13's output columns (layer 14), never the veto's;
* `unitStatic13`, `unitStatic14`, `unitStatic15`: the static facts (`UnitStatic`) of every unit;
* `dsum13`, `dsum14`: in every column the down coefficients of the units add up to at most 32768 in size.
-/
import TM.Arith.MarkStep
import TM.Arith.Data.Ok14
import TM.Arith.Data.Blk13
import TM.Arith.QChk13
import TM.Arith.QChk14
import TM.Arith.QChk15
import TM.Arith.Sem.PRange

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Arith

open TM TM.System1 TM.Arith.Data

/-! ### The digits of the blocks of layer 13 -/

/-- the block reads the bits kk of digit j of the field F and lists the values of those bits for the digits 0 .. 9 -/
def tupAt (F : Fld) (j : Fin 9) (kk : List (Fin 4)) : ArgBlock → Bool
  | .tup cols _ vals => (cols == kk.map (F.bitCol j)) &&
      (List.range 10).all (fun d => vals.contains (kk.map fun k => if d.testBit k.val then 1 else 0))
  | .rng .. => false

theorem tupAt_holds {F : Fld} {j : Fin 9} {kk : List (Fin 4)} {b : ArgBlock} (h : tupAt F j kk b = true) {z : ℕ → ℤ}
    {d : ℕ} (hd : d < 10) (hz : ∀ k : Fin 4, z (F.bitCol j k) = if d.testBit k.val then 1 else 0) : b.holds z := by
  cases b with
  | tup cols coefs vals =>
    simp only [tupAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hc, hv⟩ := h
    show cols.map z ∈ vals
    rw [hc, List.map_map]
    have hm : kk.map (z ∘ F.bitCol j) = kk.map fun k => if d.testBit k.val then 1 else 0 :=
      List.map_congr_left (fun k _ => hz k)
    rw [hm]
    exact List.elem_iff.mp (hv d hd)
  | rng col coef lo hi => simp [tupAt] at h

/-- every block of every table of layer 13 reads one digit -/
def blkOK13 : Bool := Nat.beq tables13.length blk13.length &&
  (List.zip tables13 blk13).all fun p => Nat.beq p.1.blocks.length p.2.length &&
    (List.zip p.1.blocks p.2).all fun q => tupAt q.2.1 q.2.2.1 q.2.2.2 q.1

theorem blkOK13_ok : blkOK13 = true := by decide +kernel

theorem exists_zip_left {α β : Type} : ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length → ∀ {a : α}, a ∈ l1 →
    ∃ b, (a, b) ∈ List.zip l1 l2
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | x :: l1, [], hl, _, _ => by simp at hl
  | x :: l1, y :: l2, hl, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := exists_zip_left (by simpa using hl) ha'
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-- **the blocks of layer 13 hold** at codes whose every digit is the BCD code of a digit 0 .. 9 -/
theorem on13_dom {z : ℕ → ℤ} (hbcd : ∀ (F : Fld) (j : Fin 9), ∃ d < 10, ∀ k : Fin 4,
      z (F.bitCol j k) = if d.testBit k.val then 1 else 0) :
    ∀ T ∈ tables13, ∀ b ∈ T.blocks, b.holds z := by
  have h := blkOK13_ok
  unfold blkOK13 at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  intro T hT b hb
  obtain ⟨bs, hTb⟩ := exists_zip_left (nbeq_iff.mp hlen) hT
  have h2 := hall (T, bs) hTb
  obtain ⟨hl2, hq⟩ := h2
  obtain ⟨q, hq'⟩ := exists_zip_left (nbeq_iff.mp hl2) hb
  have h3 := hq (b, q) hq'
  obtain ⟨d, hd, hz⟩ := hbcd q.1 q.2.1
  exact tupAt_holds h3 hd hz

/-- the codes of a line the interface holds are BCD codes -/
theorem ifaceZ_bcd {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) (F : Fld) (j : Fin 9) :
    ∃ d < 10, ∀ k : Fin 4, z (F.bitCol j k) = if d.testBit k.val then 1 else 0 := by
  have h := Sem.fld_bcd (Sem.zHeld_of_ifaceZ hz) F
  refine ⟨Sem.fldVal L lk F / 10 ^ j.val % 10, Nat.mod_lt _ (by norm_num), fun k => ?_⟩
  rw [h j k]
  rfl

/-! ### The columns the units read -/

/-- the columns layer 14 writes -/
def A2cols : List ℕ := (a2list (fun _ => 0)).map (·.1)

theorem a2list_cols (y : ℕ → ℤ) : (a2list y).map (·.1) = A2cols := rfl

def ifaceMask : ℕ := maskOf ifaceCols
def a1Mask : ℕ := maskOf A1cols
def a2Mask : ℕ := maskOf A2cols
def vetoMask : ℕ := maskOf (vetoT.map (·.1))

theorem mem_of_mask {l : List ℕ} {c : ℕ} (h : (maskOf l).testBit c = true) : c ∈ l := by
  rw [testBit_maskOf] at h; simpa using h

theorem not_mem_of_mask {l : List ℕ} {c : ℕ} (h : (maskOf l).testBit c = false) : c ∉ l := by
  rw [testBit_maskOf] at h; simpa using h

theorem vetoAt_none_of_mask {c : ℕ} (h : vetoMask.testBit c = false) : vetoAt vetoT c = none := by
  have hc := not_mem_of_mask h
  cases hv : vetoAt vetoT c with
  | none => rfl
  | some v =>
    exfalso
    have key : ∀ (vt : List (ℕ × ℤ)), vetoAt vt c ≠ none → c ∈ vt.map (·.1) := by
      intro vt
      induction vt with
      | nil => intro h'; exact absurd rfl h'
      | cons e es ih =>
        intro h'
        simp only [vetoAt] at h'
        split_ifs at h' with he
        · exact List.mem_map.mpr ⟨e, List.mem_cons_self, he⟩
        · exact List.mem_cons_of_mem _ (ih h')
    exact hc (key vetoT (by rw [hv]; simp))

/-- layer 13: skeleton and selector columns are interface columns off the veto, argument columns interface columns -/
def cols13OK : Bool := tables13.all fun T =>
  T.sk.all (fun t => ifaceMask.testBit t.col && !vetoMask.testBit t.col) &&
  T.sel.all (fun e => ifaceMask.testBit e.1 && !vetoMask.testBit e.1) &&
  T.arg.all (fun e => ifaceMask.testBit e.1)

/-- layer 14: skeleton, selector and kill columns are layer 13's outputs, off the veto -/
def cols14OK : Bool := tables14.all fun T =>
  T.sk.all (fun t => a1Mask.testBit t.col && !vetoMask.testBit t.col) &&
  T.sel.all (fun e => a1Mask.testBit e.1 && !vetoMask.testBit e.1) &&
  T.kill.all (fun e => a1Mask.testBit e.1)

/-- layer 15: the gate forms read interface columns and the outputs of layers 13 and 14, off the veto -/
def cols15OK : Bool := a3units.all fun u =>
  (a3lin u).1.all fun e => (ifaceMask.testBit e.1 || a1Mask.testBit e.1 || a2Mask.testBit e.1) && !vetoMask.testBit e.1

theorem cols13_ok : cols13OK = true := by decide +kernel
theorem cols14_ok : cols14OK = true := by decide +kernel
theorem cols15_ok : cols15OK = true := by decide +kernel

theorem anc_noveto : ∀ c < 18, anc c = true → vetoAt vetoT c = none := by decide +kernel

theorem anc_noveto' {c : ℕ} (h : anc c = true) : vetoAt vetoT c = none := by
  have hc : c < 18 := by
    unfold anc at h; simp only [Bool.and_eq_true] at h; exact nblt_iff.mp h.1
  exact anc_noveto c hc h

/-! ### The static facts of the units -/

theorem rowDec_of {l : List (ℕ × ℕ)} {s0 s1 : ℤ} {sc : ℕ → ℤ} (hsc : ∀ c, sc c = if anc c then s1 else s0)
    (hn : ∀ e ∈ nonAnc l, (decodeInt e.2 s0).isSome = true) (ha : ancDec l s1 = true) : rowDec l sc = true := by
  unfold rowDec
  rw [List.all_eq_true]
  intro e he
  rw [hsc]
  cases hc : anc e.1
  · simp only [Bool.false_eq_true, if_false]
    exact hn e (by unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [hc]⟩)
  · simp only [if_true]
    unfold ancDec at ha
    rw [List.all_eq_true] at ha
    exact ha e (List.mem_filter.mpr ⟨he, hc⟩)

theorem enc_of_kv {u : UnitP} (hk : u.kv ∈ ksA) : ∀ c v, vetoAt vetoT c = some v → encOk v u.kv = true := by
  intro c v hv
  obtain ⟨e, he, rfl⟩ := vetoAt_mem hv
  have h := vetoEnc_A
  unfold vetoEnc at h
  rw [List.all_eq_true] at h
  exact List.all_eq_true.mp (h u.kv hk) e he

/-- **the static facts of the units of a checked table** whose skeleton and selector columns are off the veto -/
theorem unitStatic_of_table {wfc : ℕ} {eo M : ℤ} {T : RampT} (hok : TableOK wfc eo M T)
    (hsk : ∀ t ∈ T.sk, vetoAt vetoT t.col = none) (hsel : ∀ e ∈ T.sel, vetoAt vetoT e.1 = none)
    (hkv : ∀ u ∈ T.units, u.kv ∈ ksA) : ∀ u ∈ T.units, UnitStatic vetoT u := by
  obtain ⟨hl1, hl2⟩ := skOK_len hok.head
  obtain ⟨hs, _⟩ := headOK_parts hok.head
  obtain ⟨hnd, _, _, _, _, _, hnds, _⟩ := skOK_parts hs
  intro u hu
  have hu' := hu
  rw [← units_rows hl1 hl2] at hu'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu'
  have hrow := hok.rows x hx
  unfold rowTest at hrow
  obtain ⟨hcg, hcu, _, hwg, hadg, _, hwu, hadu, _⟩ := unitOK_parts hrow
  have hndG : ((gExp T x.2.1).map (·.1)).Nodup := by
    unfold gExp; simp only [List.map_map, Function.comp]; exact hnd
  refine ⟨rowDec_of (s0 := 17) (s1 := 3) (fun c => rfl) (walkE_spec 17 _ _ hndG hwg).2 hadg,
    rowDec_of (s0 := 10) (s1 := -4) (fun c => rfl) (walkE_spec 10 _ _ hnds hwu).2 hadu, ?_, ?_,
    enc_of_kv (hkv x.1 hu), fun c hc => anc_noveto' hc⟩
  · intro c hc
    rcases bitsAt_cases x.1.gl c with h0 | ⟨e, he, rfl, _⟩
    · exact h0
    · exfalso
      cases ha : anc e.1
      · have hm : e ∈ nonAnc x.1.gl := by
          unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [ha]⟩
        have h1 := walkE_sub 17 _ _ hwg e hm
        unfold gExp at h1
        simp only [List.map_map, List.mem_map, Function.comp] at h1
        obtain ⟨t, ht, htc⟩ := h1
        exact hc (htc ▸ hsk t ht)
      · exact hc (anc_noveto' ha)
  · intro c hc
    rcases bitsAt_cases x.1.ul c with h0 | ⟨e, he, rfl, _⟩
    · exact h0
    · exfalso
      cases ha : anc e.1
      · have hm : e ∈ nonAnc x.1.ul := by
          unfold nonAnc; rw [List.mem_filter]; exact ⟨he, by simp [ha]⟩
        have h1 := walkE_sub 10 _ _ hwu e hm
        simp only [List.mem_map] at h1
        obtain ⟨e', he', he1⟩ := h1
        exact hc (he1 ▸ hsel e' he')
      · exact hc (anc_noveto' ha)

theorem kv_of_qall {us : List UnitP} (h : qAll ksA Models.Qwen3_4B.Kn L1A us = true) : ∀ u ∈ us, u.kv ∈ ksA :=
  fun u hu => (unitQ_of_all h u hu).kv

theorem mem_units13 {u : UnitP} (hu : u ∈ units13) : ∃ T ∈ tables13, u ∈ T.units := by
  unfold units13 at hu; exact List.mem_flatMap.mp hu

theorem mem_units14 {u : UnitP} (hu : u ∈ units14) : ∃ T ∈ tables14, u ∈ T.units := by
  unfold units14 at hu; exact List.mem_flatMap.mp hu

theorem units13_of {u : UnitP} {T : RampT} (hT : T ∈ tables13) (hu : u ∈ T.units) : u ∈ units13 := by
  unfold units13; exact List.mem_flatMap.mpr ⟨T, hT, hu⟩

theorem units14_of {u : UnitP} {T : RampT} (hT : T ∈ tables14) (hu : u ∈ T.units) : u ∈ units14 := by
  unfold units14; exact List.mem_flatMap.mpr ⟨T, hT, hu⟩

/-- **the static facts of the units of layer 13** -/
theorem unitStatic13 : ∀ u ∈ units13, UnitStatic vetoT u := by
  intro u hu
  obtain ⟨T, hT, huT⟩ := mem_units13 hu
  have hc := List.all_eq_true.mp cols13_ok T hT
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact unitStatic_of_table (allOK_mem allOK13 T hT) (fun t ht => vetoAt_none_of_mask (hc.1.1 t ht).2)
    (fun e he => vetoAt_none_of_mask (hc.1.2 e he).2) (fun u' hu' => kv_of_qall qchk13 u' (units13_of hT hu')) u huT

/-- **the static facts of the units of layer 14** -/
theorem unitStatic14 : ∀ u ∈ units14, UnitStatic vetoT u := by
  intro u hu
  obtain ⟨T, hT, huT⟩ := mem_units14 hu
  have hc := List.all_eq_true.mp cols14_ok T hT
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
  exact unitStatic_of_table (allOK_mem allOK14 T hT) (fun t ht => vetoAt_none_of_mask (hc.1.1 t ht).2)
    (fun e he => vetoAt_none_of_mask (hc.1.2 e he).2) (fun u' hu' => kv_of_qall qchk14 u' (units14_of hT hu')) u huT

/-! ### The down coefficients, column by column -/

/-- the sum of the sizes of the down coefficients of the tables Ts in column c -/
def colDsum (Ts : List RampT) (c : ℕ) : ℤ := (Ts.map fun T => (T.dd.map fun dd => iabs (LinZ.coef (dExp T dd) c)).sum).sum

theorem dsum13 : A1cols.all (fun c => intLeB (colDsum tables13 c) 32768) = true := by decide +kernel
theorem dsum14 : A2cols.all (fun c => intLeB (colDsum tables14 c) 32768) = true := by decide +kernel

end TM.Arith
