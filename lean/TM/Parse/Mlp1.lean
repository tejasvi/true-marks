/-
TM.Parse.Mlp1: the MLP of a reading layer (layer 1) at a MARK, in the integer model.  A reading layer's MLP has two kinds of
units: class units (their gate rows read head features; up row 2^-11 at the anchor 1; down entries 2^-14 at code columns) and
feature erasures (gate 8 at the anchor 1; up row 2^-11 at a feature column c0; one down entry -1 at c0).  The data checks
(`gRow1`, `uRow1`, `dnRow1`, with bit masks FM of the feature columns and CM of the class units) fix that shape.  Then, at a MARK
whose normalised row after the attention is 16 at the anchors, 16 y1 at the feature columns and 0 elsewhere, and whose class gates
are 128 when the unit fires and at most -128 otherwise:
* every hidden value is 1 or 0 for a class unit, y1 at c0 for an erasure (`hid1`);
* the MLP output is -y1 at a feature column and 2^-14 times the number of fired class units of the column's down row elsewhere
  (`mlp1`).
-/
import TM.Parse.MarkOut
import TM.Parse.IntFast
import TM.Parse.Rows1

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-! ## Bit masks -/

/-- the bit mask of a list of indices -/
def maskOf : List Nat → Nat
  | [] => 0
  | i :: l => maskOf l ||| (1 <<< i)

theorem testBit_maskOf : ∀ (l : List Nat) (c : Nat), (maskOf l).testBit c = true ↔ c ∈ l
  | [], c => by simp [maskOf]
  | i :: l, c => by
    have ih := testBit_maskOf l c
    unfold maskOf
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

/-! ## The data checks of a reading layer's MLP -/

/-- a gate row reads a feature column exactly when its unit is a class unit; every other gate row is 8 at the anchor 1 -/
def gRow1 (FM CM : Nat) (r : RowSpec) : Bool :=
  (r.rest.any (fun e => FM.testBit e.1) == CM.testBit r.i) && (CM.testBit r.i || r.rest == [(1, 16640)])

/-- a class unit's up row is 2^-11 at the anchor 1; every other up row is 2^-11 at a feature column that is no anchor -/
def uRow1 (FM CM : Nat) (r : RowSpec) : Bool :=
  r.vexp.isNone && (if CM.testBit r.i then r.rest == [(1, 14848)]
    else (match r.rest with
      | [(c0, bu)] => bu == 14848 && FM.testBit c0 && !(anc.contains c0)
      | _ => false))

/-- every unit that is no class unit and has an up row has a gate row -/
def ugRow1 (B : BlockData) (CM : Nat) (r : RowSpec) : Bool := CM.testBit r.i || (restOf B.g r.i).isSome

/-- a down row: off the anchors and the veto; at a feature column the single entry -1 of an erasure whose up row reads that
column; elsewhere at most 22 entries 2^-14 of class units -/
def dnRow1 (B : BlockData) (vq FM CM : Nat) (r : RowSpec) : Bool :=
  r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 && sortedE r.rest &&
  (if FM.testBit r.i then
    (match r.rest with
     | [(j, w)] => w == 49024 && !CM.testBit j && decide (j < 9728) && restOf B.u j == some [(r.i, 14848)]
     | _ => false)
   else r.rest.all (fun e => CM.testBit e.1 && e.2 == 14464 && decide (e.1 < 9728)) && decide (r.rest.length ≤ 22))

/-- **the data checks of a reading layer's MLP** -/
structure Read1OK (B : BlockData) (vq FM CM : Nat) : Prop where
  g : B.g.all (gRow1 FM CM) = true
  u : B.u.all (uRow1 FM CM) = true
  ug : B.u.all (ugRow1 B CM) = true
  dn : B.dn.all (dnRow1 B vq FM CM) = true
  sg : sortedI B.g = true
  su : sortedI B.u = true
  sd : sortedI B.dn = true
  gv : B.g.all (fun r => r.rest.all (fun e => decide (e.1 < 2560))) = true
  fv : ∀ c, FM.testBit c = true → fld vq c % 32768 = 0 ∧ c ∉ anc ∧ c < 2560
  cu : ∀ j, CM.testBit j = true → (restOf B.u j).isSome = true
  cg : ∀ j, CM.testBit j = true → (restOf B.g j).isSome = true
  fd : ∀ c, FM.testBit c = true → (restOf B.dn c).isSome = true

/-! ## Small facts -/

theorem isRound_of_eq {t : ℝ} {r : B16} (hr : r.fin) (h : r.val = t) : IsRound t r :=
  ⟨hr, fun b _ => by rw [h, sub_self, abs_zero]; exact abs_nonneg _⟩

theorem restOf_isSome {rows : List RowSpec} {i : Nat} (h : (restOf rows i).isSome = true) :
    ∃ r, rows.find? (fun r => r.i == i) = some r := by
  unfold restOf at h
  cases hf : rows.find? (fun r => r.i == i) with
  | none => rw [hf] at h; simp at h
  | some r => exact ⟨r, rfl⟩

theorem find_i {rows : List RowSpec} {i : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == i) = some r) : r.i = i := by
  simpa using List.find?_some h

/-- a single up entry 2^-11 at a column holding a normal number of exponent field at least 19, or 0: the up value is 2^-11 times
that entry, exactly -/
theorem up_any (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) {B : BlockData} {vq : Nat}
    (hun : B.u.all noVeto = true) {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (hbf : ∀ c, (b p c).fin)
    (j : Fin 9728) {r : RowSpec} (hfind : B.u.find? (fun r => r.i == j.val) = some r)
    (c0 : Fin 2560) (hrest : r.rest = [(c0.val, 14848)]) (hex : (b p c0).val = 0 ∨ (19 ≤ (b p c0).ex ∧ (b p c0).ex ≤ 200)) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).fin ∧
      (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).val = (2:ℝ) ^ (-11:ℤ) * (b p c0).val := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hent : ∀ c : Fin 2560, A.u j c = bv (if c.val = c0.val then 14848 else 0) := by
    intro c
    show bentry B.u vq j.val c.val = _
    rw [bentry_found hun hfind, hrest]
    by_cases hc : c.val = c0.val
    · rw [if_pos hc]; simp [restAt, hc]
    · rw [if_neg hc]; simp [restAt, Ne.symm hc]
  have hfin : ∀ c, (A.u j c).fin := by
    intro c; rw [hent c]; split_ifs
    · decide
    · decide
  have hz : ∀ c, c ≠ c0 → (A.u j c).val * (b p c).val = 0 := by
    intro c hc
    rw [hent c, if_neg (fun h => hc (Fin.ext h)), bv_zero, val_zero16, zero_mul]
  rcases hex with h0 | ⟨h19, h200⟩
  · have hall : ∀ c, (A.u j c).val * (b p c).val = 0 := by
      intro c
      by_cases hc : c = c0
      · rw [hc, h0, mul_zero]
      · exact hz c hc
    obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 A.u b p j hsg hfin hbf hall
    exact ⟨h1, by rw [h2, h0, mul_zero]⟩
  · obtain ⟨hsf, hsex, hsv⟩ := TM.Parse.Rows1.scale_down (b p c0) 11 (by omega) (hbf c0)
    have hprod : (A.u j c0).val * (b p c0).val = (TM.Parse.Rows1.scaled (b p c0) 11).val := by
      rw [hent c0, if_pos rfl, val_14848, hsv]; norm_num
    have hnu : Nrm (A.u j c0) := by
      right; rw [hent c0, if_pos rfl, val_14848, abs_of_pos (by positivity)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h := M3.lin_single hK A.u b p j hsg hfin hbf c0 hz hsf (by rw [hsex]; omega) (by rw [hsex]; omega) hprod
      ⟨hnu, M3.nrm_of_ex (by omega)⟩
    refine ⟨h.1, ?_⟩
    rw [h.2, hsv]; norm_num

/-- the exponent field of a bf16 number of value 16 -/
theorem ex_of_16 {a : B16} (h : a.val = 16) : a.ex = 131 := by
  have h1 := TM.Parse.Rows1.ex_ge_of_abs a 4 (by rw [h]; norm_num)
  have h2 := TM.Parse.Rows1.ex_le_of_abs a 4 (by norm_num) (by rw [h]; norm_num)
  omega

theorem up_noVeto {FM CM : Nat} {B : BlockData} (h : B.u.all (uRow1 FM CM) = true) : B.u.all noVeto = true :=
  List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp h r hr
    unfold uRow1 at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1

/-- **the hidden value of a class unit at a MARK**: 1 when it fires, 0 otherwise -/
theorem hid1_class (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T)
    (hbf : ∀ c, (b p c).fin) (hb1 : (b p ⟨1, by norm_num⟩).val = 16)
    (j : Fin 9728) (hj : CM.testBit j.val = true) {fired : ℕ → Bool}
    (hg : (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ∧ fired j.val = true ∨
       (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val ≤ -128 ∧ fired j.val = false)) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).fin ∧
      (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).val = if fired j.val then 1 else 0 := by
  have hun := up_noVeto hR.u
  obtain ⟨ru, hfu⟩ := restOf_isSome (hR.cu j.val hj)
  have hru := List.all_eq_true.mp hR.u ru (find_mem hfu)
  unfold uRow1 at hru
  rw [find_i hfu, if_pos hj] at hru
  simp only [Bool.and_eq_true, beq_iff_eq] at hru
  have hex1 := ex_of_16 hb1
  have hup := up_any (vq := vq) hK hsg hun b p hbf j hfu ⟨1, by norm_num⟩ hru.2 (Or.inr ⟨by omega, by omega⟩)
  have huv : (K.lin (layerOf B vq 2560 32 8 64 9728).u b p j).val = (2:ℝ) ^ (-7:ℤ) := by
    rw [hup.2, hb1, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
  rcases hg.2 with ⟨h128, hf⟩ | ⟨hle, hf⟩
  · have hG : IsRound ((128 * 1 : ℤ) : ℝ) (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j) :=
      isRound_of_eq hg.1 (by rw [h128]; norm_num)
    have h := hidden_of hK b p j (n := 1) (by norm_num) (by norm_num) hG hup.1 huv bv_one.1
      (by rw [bv_one.2, show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; norm_num)
      (by rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; norm_num)
    refine ⟨h.1, ?_⟩
    rw [h.2, bv_one.2, hf]; rfl
  · have h := M3.hidden_off hK.toOk2 b p j hg.1 (Or.inr hle) hup.1
    refine ⟨h.1, ?_⟩
    rw [h.2, hf]; rfl

/-- the gate row of a unit that is no class unit is 8 at the anchor 1 -/
theorem gRow1_erase {FM CM : Nat} {B : BlockData} (hg : B.g.all (gRow1 FM CM) = true) {j : Nat} {rg : RowSpec}
    (hfg : B.g.find? (fun r => r.i == j) = some rg) (hj : CM.testBit j = false) : rg.rest = [(1, 16640)] := by
  have hrg := List.all_eq_true.mp hg rg (find_mem hfg)
  unfold gRow1 at hrg
  rw [find_i hfg, hj] at hrg
  simp only [Bool.and_eq_true, Bool.false_or, beq_iff_eq] at hrg
  exact hrg.2

/-- the up row of a unit that is no class unit is 2^-11 at a feature column that is no anchor -/
theorem uRow1_erase {FM CM : Nat} {r : RowSpec} (h : uRow1 FM CM r = true) (hj : CM.testBit r.i = false) :
    ∃ c0, r.rest = [(c0, 14848)] ∧ FM.testBit c0 = true ∧ c0 ∉ anc := by
  unfold uRow1 at h
  rw [hj] at h
  simp only [Bool.and_eq_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨-, h2⟩ := h
  match hr : r.rest, h2 with
  | [(c0, bu)], h2 =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
    obtain ⟨⟨hbu, hF⟩, hna⟩ := h2
    refine ⟨c0, by rw [hbu], hF, fun hc => ?_⟩
    have : anc.contains c0 = true := List.contains_iff_mem.mpr hc
    rw [this] at hna; exact Bool.false_ne_true hna.symm
  | [], h2 => simp at h2
  | _ :: _ :: _, h2 => simp at h2

/-- **the gate of a unit whose gate row is 8 at the anchor 1**: 128 at a MARK, exactly -/
theorem gate1_erase (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (hbf : ∀ c, (b p c).fin)
    (hbA : ∀ c : Fin 2560, c.val ∈ anc → (b p c).val = 16)
    (hb0 : ∀ c : Fin 2560, c.val ∉ anc → FM.testBit c.val = false → (b p c).val = 0)
    (j : Fin 9728) {rg : RowSpec} (hfg : B.g.find? (fun r => r.i == j.val) = some rg) (hrgr : rg.rest = [(1, 16640)]) :
    IsRound ((128 * 1 : ℤ) : ℝ) (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  let c1 : Fin 2560 := ⟨1, by norm_num⟩
  have hb1 : (b p c1).val = 16 := hbA c1 (by decide)
  let zg : Fin 2560 → ℤ := fun c => if c = c1 then 128 else 0
  have hprod : ∀ c, (A.g j c).val * (b p c).val = zg c := by
    intro c
    by_cases hv0 : fld vq c.val % 32768 = 0
    · have he : A.g j c = bv (restAt rg.rest c.val) := by
        show bentry B.g vq j.val c.val = _
        unfold bentry
        rw [entry_rest hfg hv0]
      rw [he, hrgr]
      by_cases hc : c = c1
      · subst hc
        simp only [zg, ite_true]
        rw [show restAt [(1, 16640)] (c1 : Fin 2560).val = 16640 by rfl, hb1]
        rw [show (bv 16640).val = 8 by rw [M3.val_iv, show M3.iv 16640 = 2 ^ 136 by decide]; norm_num [zpow_neg]]
        norm_num
      · have hc' : (c : Fin 2560).val ≠ 1 := fun h => hc (Fin.ext h)
        simp only [zg, hc, ite_false, Int.cast_zero]
        rw [show restAt [(1, 16640)] c.val = 0 by simp [restAt, Ne.symm hc'], bv_zero, val_zero16, zero_mul]
    · have hca : c.val ∉ anc := fun h => hv0 (hvanc c.val h)
      have hcF : FM.testBit c.val = false := by
        cases h : FM.testBit c.val with
        | false => rfl
        | true => exact absurd (hR.fv c.val h).1 hv0
      have hc : c ≠ c1 := fun h => hca (by rw [h]; decide)
      simp only [zg, hc, ite_false, Int.cast_zero]
      rw [hb0 c hca hcF, mul_zero]
  have hnrm : ∀ c, zg c = 0 ∨ (Nrm (A.g j c) ∧ Nrm (b p c)) := by
    intro c
    by_cases hc : c = c1
    · right
      subst hc
      have he : A.g j c1 = bv 16640 := by
        show bentry B.g vq j.val 1 = _
        unfold bentry
        rw [entry_rest hfg (hvanc 1 (by decide)), hrgr]; rfl
      rw [he]
      exact ⟨M3.nrm_of_ex (by decide), M3.nrm_of_ex (by rw [ex_of_16 hb1]; norm_num)⟩
    · left; simp only [zg, hc, ite_false]
  have hs1 : ∑ c, zg c = 128 := by simp [zg]
  have hsz : ∑ c, |zg c| ≤ 2 ^ 24 := by
    have : ∑ c, |zg c| = 128 := by simp [zg, apply_ite]
    rw [this]; norm_num
  have hG0 := M3.gate_exact hK A.g b p j hsg (hgf j) hbf zg hprod hnrm hsz
  rw [hs1] at hG0
  simpa using hG0

/-- **the hidden value of a feature erasure at a MARK**: the feature v at its column (the normalised entry there is 16 v) -/
theorem hid1_erase (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    {T : ℕ} (b : Fin T → Fin 2560 → B16) (p : Fin T) (hbf : ∀ c, (b p c).fin)
    (hbA : ∀ c : Fin 2560, c.val ∈ anc → (b p c).val = 16)
    (hb0 : ∀ c : Fin 2560, c.val ∉ anc → FM.testBit c.val = false → (b p c).val = 0)
    (j : Fin 9728) (hj : CM.testBit j.val = false) {ru : RowSpec} (hfu : B.u.find? (fun r => r.i == j.val) = some ru)
    {c0 : Fin 2560} (hrest : ru.rest = [(c0.val, 14848)])
    (hex : (b p c0).val = 0 ∨ (19 ≤ (b p c0).ex ∧ (b p c0).ex ≤ 200)) {v : B16} (hv : v.fin) (hvv : (b p c0).val = 16 * v.val)
    (hvs : |v.val| ≤ 1) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).fin ∧
      (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).val = v.val := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hun := up_noVeto hR.u
  obtain ⟨rg, hfg⟩ := restOf_isSome (by
    have h := List.all_eq_true.mp hR.ug ru (find_mem hfu)
    unfold ugRow1 at h
    rw [find_i hfu, hj, Bool.false_or] at h
    exact h)
  have hG := gate1_erase hK hsg hR hvanc hgf b p hbf hbA hb0 j hfg (gRow1_erase hR.g hfg hj)
  -- the up value: 2^-11 * 16 v = 2^-7 v
  have hup := up_any (vq := vq) hK hsg hun b p hbf j hfu c0 hrest hex
  have huv : (K.lin A.u b p j).val = (2:ℝ) ^ (-7:ℤ) * v.val := by
    rw [hup.2, hvv, ← mul_assoc, show (16:ℝ) = (2:ℝ) ^ (4:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
  have h := hidden_of hK b p j (n := 1) (by norm_num) (by norm_num) hG hup.1 huv hv
    (by rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]; ring)
    (by
      rw [show (2:ℝ) ^ (-7:ℤ) = 1 / 128 by norm_num]
      have e : (128:ℝ) * ((1:ℤ):ℝ) * (1 / 128 * v.val) = v.val := by push_cast; ring
      rw [e]; linarith [show (1:ℝ) ≤ 2 ^ 100 by norm_num])
  exact h

/-! ## The down rows -/

/-- a bf16 number with the sign bit flipped: the same exponent field, the negated value -/
theorem exists_neg (a : B16) (ha : a.fin) : ∃ b : B16, b.fin ∧ b.ex = a.ex ∧ b.val = -a.val := by
  have hlt : a.toNat < 65536 := by have h := a.isLt; norm_num at h; exact h
  let n : ℕ := if a.toNat < 32768 then a.toNat + 32768 else a.toNat - 32768
  have hn : n < 65536 := by simp only [n]; split_ifs <;> omega
  let b : B16 := BitVec.ofNat 16 n
  have hbt : b.toNat = n := by simp only [b]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hex : b.ex = a.ex := by
    show b.toNat / 128 % 256 = a.toNat / 128 % 256
    rw [hbt]; simp only [n]; split_ifs <;> omega
  have hfr : b.fr = a.fr := by
    show b.toNat % 128 = a.toNat % 128
    rw [hbt]; simp only [n]; split_ifs <;> omega
  have hiff : (32768 ≤ n) ↔ ¬ (32768 ≤ a.toNat) := by simp only [n]; split_ifs <;> omega
  have hneg : b.neg = !a.neg := by
    unfold B16.neg
    rw [hbt]
    by_cases h : 32768 ≤ a.toNat
    · rw [decide_eq_true h, decide_eq_false (fun h' => (hiff.mp h') h)]; rfl
    · rw [decide_eq_false h, decide_eq_true (hiff.mpr h)]; rfl
  have hmag : b.mag = a.mag := by unfold B16.mag; rw [hex, hfr]
  refine ⟨b, ?_, hex, ?_⟩
  · unfold B16.fin at ha ⊢; rw [hex]; exact ha
  · unfold B16.val B16.ival
    rw [hneg, hmag]
    cases a.neg <;> simp

/-- a down row entry of a reading layer is its rest entry (down rows carry no veto) -/
theorem dn_entry {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) {c : Nat} {rd : RowSpec}
    (hfd : B.dn.find? (fun r => r.i == c) = some rd) (j : Nat) : bentry B.dn vq c j = bv (restAt rd.rest j) := by
  have hnv : B.dn.all noVeto = true := List.all_eq_true.mpr fun r hr => by
    have h1 := List.all_eq_true.mp hR.dn r hr
    unfold dnRow1 at h1
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1.1.1
  exact bentry_found hnv hfd j

/-- a normalised feature 16 v with v = 0 or 2^-100 <= |v| <= 2^-30: 0, or of exponent field 31 .. 101 -/
theorem b_ex {T : ℕ} {b y1 : Fin T → Fin 2560 → B16} {p : Fin T} {c : Fin 2560}
    (hv : (b p c).val = 16 * (y1 p c).val)
    (hy : (y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ))) :
    (b p c).val = 0 ∨ (19 ≤ (b p c).ex ∧ (b p c).ex ≤ 200) := by
  rcases hy with h0 | ⟨hlo, hhi⟩
  · left; rw [hv, h0, mul_zero]
  · right
    have h1 : (2:ℝ) ^ (-96:ℤ) ≤ |(b p c).val| := by
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
      calc (2:ℝ) ^ (-96:ℤ) = 16 * (2:ℝ) ^ (-100:ℤ) := by norm_num
        _ ≤ 16 * |(y1 p c).val| := by gcongr
    have h2 : |(b p c).val| ≤ (2:ℝ) ^ (-26:ℤ) := by
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
      calc 16 * |(y1 p c).val| ≤ 16 * (2:ℝ) ^ (-30:ℤ) := by gcongr
        _ = (2:ℝ) ^ (-26:ℤ) := by norm_num
    have e1 := TM.Parse.Rows1.ex_ge_of_abs (b p c) (-96) h1
    have e2 := TM.Parse.Rows1.ex_le_of_abs (b p c) (-26) (by norm_num) h2
    constructor <;> omega

/-- the normalised row at a MARK after the attention of a reading layer: 16 at the anchors, 16 y1 at the feature columns (y1 = 0
or between 2^-100 and 2^-30 in size), 0 elsewhere -/
structure NormRow1 {T : ℕ} (FM : Nat) (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) : Prop where
  fin : ∀ c, (b p c).fin
  atAnc : ∀ c : Fin 2560, c.val ∈ anc → (b p c).val = 16
  feat : ∀ c : Fin 2560, FM.testBit c.val = true → (b p c).val = 16 * (y1 p c).val ∧ (y1 p c).fin ∧
    ((y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ)))
  zero : ∀ c : Fin 2560, c.val ∉ anc → FM.testBit c.val = false → (b p c).val = 0

/-- every hidden value of a reading layer at a MARK is finite -/
theorem hid1_fin (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) (hN : NormRow1 FM b y1 p) {fired : ℕ → Bool}
    (hg : ∀ j : Fin 9728, CM.testBit j.val = true →
      (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ∧ fired j.val = true ∨
       (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val ≤ -128 ∧ fired j.val = false)) (j : Fin 9728) :
    (K.hidden (layerOf B vq 2560 32 8 64 9728) b p j).fin := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  have hun := up_noVeto hR.u
  by_cases hj : CM.testBit j.val = true
  · exact (hid1_class hK hsg hR b p hN.fin (hN.atAnc ⟨1, by norm_num⟩ (by decide)) j hj (hg j hj)).1
  · have hj' : CM.testBit j.val = false := by simpa using hj
    cases hfu : B.u.find? (fun r => r.i == j.val) with
    | none =>
      -- no up row: the up value is 0; the gate is finite (no gate row, or 8 at the anchor 1)
      have hent : ∀ c : Fin 2560, A.u j c = 0#16 := by
        intro c; show bentry B.u vq j.val c.val = _; exact bentry_none hun hfu c.val
      have hu := lin_zero2 hK.toOk2 A.u b p j hsg (fun c => by rw [hent c]; decide) hN.fin
        (fun c => by rw [hent c, val_zero16, zero_mul])
      have hGf : (K.lin A.g b p j).fin := by
        cases hfg : B.g.find? (fun r => r.i == j.val) with
        | none => exact (gate_none (vq := vq) hK hsg b p hN.fin j hfg).fin
        | some rg =>
          exact (gate1_erase hK hsg hR hvanc hgf b p hN.fin hN.atAnc hN.zero j hfg (gRow1_erase hR.g hfg hj')).fin
      have hs := hK.silu_bd (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j) hGf
      have hm := hK.mul_ok (K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2))
        (fun i : Fin T × Fin 9728 => K.lin A.u b i.1 i.2) (p, j) hs.1 hu.1 (by
          show |(K.silu (fun i : Fin T × Fin 9728 => K.lin A.g b i.1 i.2) (p, j)).val * (K.lin A.u b p j).val| ≤ _
          rw [hu.2, mul_zero, abs_zero]; positivity)
      exact hm.fin
    | some ru =>
      obtain ⟨c0, hrest, hF, hna⟩ := uRow1_erase (List.all_eq_true.mp hR.u ru (find_mem hfu)) (by rw [find_i hfu]; exact hj')
      have hc0 : c0 < 2560 := (hR.fv c0 hF).2.2
      obtain ⟨hv1, hv2, hv3⟩ := hN.feat ⟨c0, hc0⟩ hF
      have hvs : |(y1 p ⟨c0, hc0⟩).val| ≤ 1 := by
        rcases hv3 with h0 | ⟨-, hhi⟩
        · rw [h0, abs_zero]; norm_num
        · exact hhi.trans (by norm_num)
      exact (hid1_erase hK hsg hR hvanc hgf b p hN.fin hN.atAnc hN.zero j hj' hfu (c0 := ⟨c0, hc0⟩) hrest
        (b_ex hv1 hv3) hv2 hv1 hvs).1

/-- the number of fired class units in a down row -/
def firedCount (fired : ℕ → Bool) (rest : List (Nat × Nat)) : ℤ := (rest.map fun e => if fired e.1 then (1:ℤ) else 0).sum

theorem firedCount_le (fired : ℕ → Bool) : ∀ rest : List (Nat × Nat), 0 ≤ firedCount fired rest ∧
    firedCount fired rest ≤ rest.length
  | [] => by simp [firedCount]
  | e :: l => by
    have ih := firedCount_le fired l
    unfold firedCount at ih ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> constructor <;> push_cast <;> omega

/-- **the output of a reading layer's MLP at a MARK**: -y1 at a feature column, and 2^-14 times the number of fired class
units of the column's down row at every other column -/
theorem mlp1 (hK : K.Ok3 eps base m0 Tmax Pmax Ws Ns) (hsg : Sh2 Ws (Fin 9728) (Fin 2560))
    (hsd : Sh2 Ws (Fin 2560) (Fin 9728))
    {B : BlockData} {vq FM CM : Nat} (hR : Read1OK B vq FM CM) (hvanc : ∀ a ∈ anc, fld vq a % 32768 = 0)
    (hgf : ∀ (j : Fin 9728) (c : Fin 2560), ((layerOf B vq 2560 32 8 64 9728).g j c).fin)
    (hdnf : ∀ (c : Fin 2560) (j : Fin 9728), ((layerOf B vq 2560 32 8 64 9728).dn c j).fin)
    {T : ℕ} (b y1 : Fin T → Fin 2560 → B16) (p : Fin T) (hN : NormRow1 FM b y1 p) {fired : ℕ → Bool}
    (hg : ∀ j : Fin 9728, CM.testBit j.val = true →
      (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val = 128 ∧ fired j.val = true ∨
       (K.lin (layerOf B vq 2560 32 8 64 9728).g b p j).val ≤ -128 ∧ fired j.val = false)) (c : Fin 2560) :
    (K.lin (layerOf B vq 2560 32 8 64 9728).dn (K.hidden (layerOf B vq 2560 32 8 64 9728) b) p c).fin ∧
      (K.lin (layerOf B vq 2560 32 8 64 9728).dn (K.hidden (layerOf B vq 2560 32 8 64 9728) b) p c).val =
        if FM.testBit c.val then -(y1 p c).val
        else (match restOf B.dn c.val with
          | some rest => (firedCount fired rest : ℝ) * (2:ℝ) ^ (-14:ℤ)
          | none => 0) := by
  set A := layerOf B vq 2560 32 8 64 9728 with hA
  set h := K.hidden A b with hh
  have hhf : ∀ j, (h p j).fin := fun j => hid1_fin hK hsg hR hvanc hgf b y1 p hN hg j
  cases hfd : B.dn.find? (fun r => r.i == c.val) with
  | none =>
    -- no down row: the output is 0, and the column is no feature column
    have hcF : FM.testBit c.val = false := by
      cases hF : FM.testBit c.val with
      | false => rfl
      | true =>
        have := hR.fd c.val hF
        unfold restOf at this; rw [hfd] at this; simp at this
    have hent : ∀ j : Fin 9728, A.dn c j = 0#16 := by
      intro j
      show bentry B.dn vq c.val j.val = _
      unfold bentry entryBits
      rw [hfd]
      rfl
    have h0 := lin_zero2 hK.toOk2 A.dn h p c hsd (fun j => by rw [hent j]; decide) hhf
      (fun j => by rw [hent j, val_zero16, zero_mul])
    refine ⟨h0.1, ?_⟩
    rw [h0.2, hcF, restOf_none hfd]
    simp
  | some rd =>
    have hrd := List.all_eq_true.mp hR.dn rd (find_mem hfd)
    have hri := find_i hfd
    unfold dnRow1 at hrd
    rw [hri] at hrd
    simp only [Bool.and_eq_true] at hrd
    obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hsorted⟩, hif⟩ := hrd
    have hent : ∀ j : Fin 9728, A.dn c j = bv (restAt rd.rest j.val) := fun j => dn_entry hR hfd j.val
    by_cases hF : FM.testBit c.val = true
    · -- a feature column: the single entry -1 of its erasure
      rw [if_pos hF] at hif
      match hr : rd.rest, hif with
      | [(j0, w)], hif =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hif
        obtain ⟨⟨⟨hw, hj0⟩, hj0lt⟩, hu0⟩ := hif
        subst hw
        obtain ⟨ru, hfu⟩ := restOf_isSome (show (restOf B.u j0).isSome = true by rw [hu0]; rfl)
        have hrest : ru.rest = [(c.val, 14848)] := by
          have h1 := restOf_found hfu
          rw [hu0] at h1
          exact (Option.some.inj h1).symm
        obtain ⟨hv1, hv2, hv3⟩ := hN.feat c hF
        have hvs : |(y1 p c).val| ≤ 1 := by
          rcases hv3 with h0 | ⟨-, hhi⟩
          · rw [h0, abs_zero]; norm_num
          · exact hhi.trans (by norm_num)
        have hfu' : B.u.find? (fun r => r.i == (⟨j0, hj0lt⟩ : Fin 9728).val) = some ru := hfu
        have hhid := hid1_erase hK hsg hR hvanc hgf b p hN.fin hN.atAnc hN.zero ⟨j0, hj0lt⟩ hj0 hfu' (c0 := c) hrest
          (b_ex hv1 hv3) hv2 hv1 hvs
        have hw1 : (bv 49024).val = -1 := by
          rw [M3.val_iv, show M3.iv 49024 = -(2 ^ 133) by decide]; norm_num [zpow_neg]
        have hz : ∀ j : Fin 9728, j ≠ ⟨j0, hj0lt⟩ → (A.dn c j).val * (h p j).val = 0 := by
          intro j hj
          have hj' : j.val ≠ j0 := fun e => hj (Fin.ext e)
          rw [hent j, hr, show restAt [(j0, 49024)] j.val = 0 by simp [restAt, Ne.symm hj'], bv_zero, val_zero16,
            zero_mul]
        have hprod : (A.dn c ⟨j0, hj0lt⟩).val * (h p ⟨j0, hj0lt⟩).val = -(y1 p c).val := by
          rw [hent, hr, show restAt [(j0, 49024)] j0 = 49024 by simp [restAt], hw1, hhid.2]; ring
        rw [if_pos hF]
        rcases hv3 with h0 | ⟨hlo, hhi⟩
        · have hall : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = 0 := by
            intro j
            by_cases hj : j = ⟨j0, hj0lt⟩
            · rw [hj, hprod, h0, neg_zero]
            · exact hz j hj
          obtain ⟨h1, h2⟩ := lin_zero2 hK.toOk2 A.dn h p c hsd (hdnf c) hhf hall
          exact ⟨h1, by rw [h2, h0, neg_zero]⟩
        · obtain ⟨nb, hnbf, hnbex, hnbv⟩ := exists_neg (y1 p c) hv2
          have hex1 := TM.Parse.Rows1.ex_ge_of_abs (y1 p c) (-100) hlo
          have hex2 := TM.Parse.Rows1.ex_le_of_abs (y1 p c) (-30) (by norm_num) hhi
          have hnrm1 : Nrm (A.dn c ⟨j0, hj0lt⟩) := by
            rw [hent, hr, show restAt [(j0, 49024)] j0 = 49024 by simp [restAt]]
            exact M3.nrm_of_ex (by decide)
          have hnrm2 : Nrm (h p ⟨j0, hj0lt⟩) := by
            right; rw [hhid.2]
            exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hlo
          have hres := M3.lin_single hK A.dn h p c hsd (hdnf c) hhf ⟨j0, hj0lt⟩ hz hnbf (by rw [hnbex]; omega)
            (by rw [hnbex]; omega) (by rw [hprod, hnbv]) ⟨hnrm1, hnrm2⟩
          exact ⟨hres.1, by rw [hres.2, hnbv]⟩
      | [], hif => simp at hif
      | _ :: _ :: _, hif => simp at hif
    · -- another column: entries 2^-14 of class units, at most 22
      have hF' : FM.testBit c.val = false := by simpa using hF
      rw [if_neg hF] at hif
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
      obtain ⟨hall, hlen⟩ := hif
      rw [List.all_eq_true] at hall
      have hnd : colsNodup rd.rest := sortedE_nodup hsorted
      let Fz : ℕ → ℕ → ℤ := fun j w => if w = 0 then 0 else (if fired j then 1 else 0)
      have hFz : ∀ j, Fz j 0 = 0 := fun j => by simp [Fz]
      let z : Fin 9728 → ℤ := fun j => Fz j.val (restAt rd.rest j.val)
      have hw14 : (bv 14464).val = (2:ℝ) ^ (-14:ℤ) := by
        rw [M3.val_iv, show M3.iv 14464 = 2 ^ 119 by decide]; norm_num [zpow_neg]
      have hrest_at : ∀ j : Fin 9728, restAt rd.rest j.val = 0 ∨
          (restAt rd.rest j.val = 14464 ∧ CM.testBit j.val = true) := by
        intro j
        by_cases hm : ∃ e ∈ rd.rest, e.1 = j.val
        · right
          obtain ⟨e, he, hej⟩ := hm
          have he2 := hall e he
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he2
          obtain ⟨⟨hcm, hw⟩, -⟩ := he2
          have hmem : (j.val, e.2) ∈ rd.rest := by rw [← hej]; exact he
          refine ⟨?_, by rw [← hej]; exact hcm⟩
          rw [restAt_eq_of_mem hnd hmem, hw]
        · left
          exact restAt_eq_zero (fun e he hej => hm ⟨e, he, hej⟩)
      have hzv : ∀ j : Fin 9728, (A.dn c j).val * (h p j).val = (z j : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
        intro j
        rw [hent j]
        rcases hrest_at j with h0 | ⟨h14, hcm⟩
        · simp only [z, Fz, h0, ite_true, Int.cast_zero, zero_mul]
          rw [bv_zero, val_zero16, zero_mul]
        · have hcl := hid1_class hK hsg hR b p hN.fin (hN.atAnc ⟨1, by norm_num⟩ (by decide)) j hcm (hg j hcm)
          have hne : (14464 : ℕ) ≠ 0 := by norm_num
          simp only [z, Fz, h14, hne, ite_false]
          rw [hw14, hcl.2]
          split_ifs <;> simp
      have hnrm : ∀ j : Fin 9728, z j = 0 ∨ (Nrm (A.dn c j) ∧ Nrm (h p j)) := by
        intro j
        rcases hrest_at j with h0 | ⟨h14, hcm⟩
        · left; simp only [z, Fz, h0, ite_true]
        · have hcl := hid1_class hK hsg hR b p hN.fin (hN.atAnc ⟨1, by norm_num⟩ (by decide)) j hcm (hg j hcm)
          by_cases hfj : fired j.val = true
          · right
            refine ⟨by rw [hent j, h14]; exact M3.nrm_of_ex (by decide), ?_⟩
            right; rw [hcl.2, if_pos hfj]; norm_num
          · left
            have hne : (14464 : ℕ) ≠ 0 := by norm_num
            simp only [z, Fz, h14, hne, ite_false]
            simp [hfj]
      have hsum : ∑ j, z j = firedCount fired rd.rest := by
        have h1 := sum_restAt_gen (d := 9728) Fz hFz rd.rest hnd (fun e he => by
          have he2 := hall e he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he2
          exact he2.2)
        rw [h1]
        unfold firedCount
        congr 1
        apply List.map_congr_left
        intro e he
        have he2 := hall e he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he2
        simp only [Fz, he2.1.2]
        rfl
      have hcnt := firedCount_le fired rd.rest
      have hsz : ∑ j, |z j| ≤ 2 ^ 24 := by
        have h1 : ∀ j, |z j| = z j := fun j => abs_of_nonneg (by
          simp only [z, Fz]; split_ifs <;> norm_num)
        simp only [h1]
        rw [hsum]
        have : (rd.rest.length : ℤ) ≤ 22 := by exact_mod_cast hlen
        linarith [hcnt.2]
      have hres := M3.lin_exact_val hK A.dn h p c hsd (hdnf c) hhf (-14) (by norm_num) (by norm_num) z hzv hnrm hsz (by
        rw [hsum, abs_of_nonneg hcnt.1]
        have : (rd.rest.length : ℤ) ≤ 22 := by exact_mod_cast hlen
        linarith [hcnt.2])
      refine ⟨hres.1, ?_⟩
      rw [hres.2, hsum, if_neg hF, restOf_found hfd]

end TM.Parse
