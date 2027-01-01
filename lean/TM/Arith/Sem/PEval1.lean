/-
TM.Arith.Sem.PEval1: what layer 13 (TM.Arith.Spec: a1list, z1) leaves at the MARK of a held line, and at a line not held
(part of lemma G's semantic chain).
* `zHeld_of_ifaceZ`: Spec's `IfaceZ` is the `ZHeld` of TM.Arith.Sem.Codes.
* `fldVal`: the value a field holds; `fld_bcd`, `fldVal_lt`.
* Held line: `p1_xB`, `p1_xX`, `p1_xL`, `p1_zs`, `p1_t`, `p1_zB`, `p1_lt`, `p1_eq`; `p1_iface`: interface columns unchanged.
* wf != 1: `z1_wf0`: layer 13 adds nothing.
-/
import TM.Arith.Sem.PWrite

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-- Spec's integer codes of a held line are those of `ZHeld` -/
theorem zHeld_of_ifaceZ {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ} (hz : IfaceZ L lk z) : ZHeld L lk z where
  wf := hz.wf
  form f := by rw [hz.form f]; by_cases h : lineForm L = f <;> simp [zb, h]
  name s := hz.name s
  number s := hz.number s
  found s := hz.found s
  minus s hs := hz.minus s hs
  bit s j k := by
    rw [hz.bit s j k]
    unfold slotVal
    rcases lineSlot L s with _ | ⟨n | k'⟩
    · simp [bcd, zb]
    · rfl
    · rfl
  v1 j k := hz.v1 j k
  v2 j k := hz.v2 j k

/-- the value of a field -/
def fldVal (L : Line Nm) (lk : Fin 14 → Option ℕ) : Fld → ℕ
  | .slot s => slotVal L lk s
  | .v1 => lineV1 L
  | .v2 => lineV2 L

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem fld_bcd (hz : ZHeld L lk z) (F : Fld) : BCDOf F.bitCol (fldVal L lk F) z := by
  cases F with
  | slot s => exact bcdOf_slot hz s
  | v1 => exact bcdOf_v1 hz
  | v2 => exact bcdOf_v2 hz

theorem fldVal_lt (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (F : Fld) :
    fldVal L lk F < 10 ^ 9 := by
  cases F with
  | slot s => exact slotVal_lt hok hsm s
  | v1 => exact lineV1_lt hok
  | v2 => exact lineV2_lt hok

theorem valZ_held (hz : ZHeld L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (F : Fld) :
    valZ z F = (fldVal L lk F : ℤ) := by
  rw [valZ_eq]
  exact fval_of_bcd (fld_bcd hz F) (fldVal_lt hok hsm F)

theorem wfZ_held (hz : ZHeld L lk z) : wfZ z = 1 := hz.wf

theorem z1_arith0 (har : ∀ c ∈ Q4.colArith, z c = 0) {c : ℕ} {v : ℤ} (h : (c, v) ∈ a1list z) : z1 z c = v := by
  rw [z1_at h, har c (a1cols_arith c (mem_a1cols h)), zero_add]

theorem p1_xB (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) {b : ℕ} (hb : b < (colXB.getD i []).length) :
    z1 z ((colXB.getD i []).getD b 0) =
      if (balZ (mods.getD i 0) (slotVal L lk 2 : ℤ) + hM (mods.getD i 0)).toNat.testBit b then 1 else 0 := by
  rw [z1_arith0 har (mem_a1_xB z hi hb)]
  unfold a1xB
  rw [wfZ_held hz, one_mul, valZ_held hz hok hsm]
  rfl

theorem p1_xX (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    z1 z (colXX.getD i 0) =
      zb (decide (lineForm L = .product)) * balZ (mods.getD i 0) (slotVal L lk 1 : ℤ) +
      (zb (decide (lineForm L = .exact)) + zb (decide (lineForm L = .quot))) * balZ (mods.getD i 0) (lineV1 L : ℤ) +
      zb (decide (lineForm L = .rem)) * balZ (mods.getD i 0) (lineV2 L : ℤ) := by
  rw [z1_arith0 har (mem_a1_xX z hi)]
  unfold a1xX formZ
  rw [wfZ_held hz, one_mul, valZ_held hz hok hsm, valZ_held hz hok hsm, valZ_held hz hok hsm,
    hz.form, hz.form, hz.form, hz.form]
  rfl

theorem p1_xL (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    z1 z (colXL.getD i 0) =
      (-zb (decide (lineForm L = .exact)) - zb (decide (lineForm L = .quot)) - zb (decide (lineForm L = .rem))) *
        balZ (mods.getD i 0) (slotVal L lk 1 : ℤ) +
      (zb (decide (lineForm L = .rem)) - zb (decide (lineForm L = .product))) * balZ (mods.getD i 0) (lineV1 L : ℤ) +
      zb (decide (lineForm L = .quot)) * balZ (mods.getD i 0) (lineV2 L : ℤ) := by
  rw [z1_arith0 har (mem_a1_xL z hi)]
  unfold a1xL formZ
  rw [wfZ_held hz, one_mul, valZ_held hz hok hsm, valZ_held hz hok hsm, valZ_held hz hok hsm,
    hz.form, hz.form, hz.form, hz.form]
  rfl

theorem p1_zs (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ} (hi : i < 8) :
    z1 z (colZS.getD i 0) = (zb (isName L 1) + zb (isNum L 1)) * balZ (mods.getD i 0) (slotVal L lk 1 : ℤ) +
      ∑ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val),
        (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)) * balZ (mods.getD i 0) (slotVal L lk s : ℤ) -
      balZ (mods.getD i 0) (lineV1 L : ℤ) := by
  rw [z1_arith0 har (mem_a1_zs z hi)]
  unfold a1zs usedZ
  rw [wfZ_held hz, one_mul, valZ_held hz hok hsm, valZ_held hz hok hsm, hz.name, hz.number]
  congr 2
  apply Finset.sum_congr rfl
  intro s hs
  have hs2 : 2 ≤ s.val := (Finset.mem_filter.mp hs).2
  rw [hz.name, hz.number, hz.minus s hs2, valZ_held hz hok hsm]
  rfl

theorem p1_t (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {c : ℕ} {F : Fld} (hmem : (c, a1t z F) ∈ a1list z) :
    z1 z c = (tl (fldVal L lk F) : ℤ) := by
  rw [z1_arith0 har hmem]
  unfold a1t
  rw [wfZ_held hz, one_mul, tZ_eq, tlz_of_bcd (fld_bcd hz F) (fldVal_lt hok hsm F)]

theorem p1_zB (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) : z1 z colZB = if slotVal L lk 2 = 0 then 1 else 0 := by
  rw [z1_arith0 har (mem_a1_zB z)]
  unfold a1zB
  rw [wfZ_held hz, one_mul, digsum_eq]
  have h := digsum_zero_iff (fld_bcd hz (.slot 2)) (fldVal_lt hok hsm (.slot 2))
  by_cases h0 : slotVal L lk 2 = 0
  · rw [ite_eq_left (h.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (fun h' => h0 (h.mp h')), ite_eq_right h0]

theorem p1_lt (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) {g : ℕ}
    (hg : g < 5) :
    z1 z (P.2.2.getD g (0, 0)).1 =
      if grp (dig (fldVal L lk P.1)) g < grp (dig (fldVal L lk P.2.1)) g then 1 else 0 := by
  rw [z1_arith0 har (mem_a1_lt z hP hg)]
  unfold a1lt
  rw [wfZ_held hz, one_mul, grpZ_eq, grpZ_eq, grpz_of_bcd (fld_bcd hz _) (fldVal_lt hok hsm _) hg,
    grpz_of_bcd (fld_bcd hz _) (fldVal_lt hok hsm _) hg]
  by_cases h : grp (dig (fldVal L lk P.1)) g < grp (dig (fldVal L lk P.2.1)) g
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem p1_eq (hz : ZHeld L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {P : Fld × Fld × List (ℕ × ℕ)} (hP : P ∈ cmpPairs) {g : ℕ}
    (hg : g < 5) :
    z1 z (P.2.2.getD g (0, 0)).2 =
      if grp (dig (fldVal L lk P.1)) g = grp (dig (fldVal L lk P.2.1)) g then 1 else 0 := by
  rw [z1_arith0 har (mem_a1_eq z hP hg)]
  unfold a1eq
  rw [wfZ_held hz, one_mul, grpZ_eq, grpZ_eq, grpz_of_bcd (fld_bcd hz _) (fldVal_lt hok hsm _) hg,
    grpz_of_bcd (fld_bcd hz _) (fldVal_lt hok hsm _) hg]
  by_cases h : grp (dig (fldVal L lk P.1)) g = grp (dig (fldVal L lk P.2.1)) g
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

end held

theorem p1_iface (z : ℕ → ℤ) {c : ℕ} (hc : c ∈ ifaceCols) : z1 z c = z c := z1_off (iface_not_a1 c hc)

/-! ### wf != 1 -/

theorem a1list_zero {z : ℕ → ℤ} (h : wfZ z = 0) : ∀ w ∈ a1list z, w.2 = 0 := by
  intro w hw
  unfold a1list at hw
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff,
    or_false] at hw
  rcases hw with ((((⟨i, _, b, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | hw) | ⟨P, _, g, _, hw⟩
  · simp [a1xB, h]
  · simp [a1xX, h]
  · simp [a1xL, h]
  · simp [a1zs, h]
  · rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [a1t, a1zB, h]
  · rcases hw with rfl | rfl <;> simp [a1lt, a1eq, h]

theorem coef_zero : ∀ {l : LinZ}, (∀ w ∈ l, w.2 = 0) → ∀ c, LinZ.coef l c = 0
  | [], _, _ => rfl
  | w :: ws, h, c => by
    simp only [LinZ.coef]
    split_ifs
    · exact h w List.mem_cons_self
    · exact coef_zero (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) c

/-- **at wf = 0 layer 13 adds nothing** -/
theorem z1_wf0 {z : ℕ → ℤ} (h : z cWF = 0) : z1 z = z := by
  funext c
  unfold z1
  rw [coef_zero (a1list_zero h) c, add_zero]

end TM.Arith.Sem
