/-
TM.Arith.Sem.PRange: the ranges of the codes that layers 13 and 14 (TM.Arith.Spec) write, for G's norm budget and A2's
domain (the requests R-held / R-mal of lemma G's assembly; part of lemma G's semantic chain).
At a held line (IfaceZ, lineOk, look-ups below 10^9, the arithmetic's columns 0), for every modulus m = mods.getD i 0:
* `r1_xB`: the x_B bits are 0 or 1;  `r1_xX`: |x_X| ≤ h;  `r1_xL`: |x_L| ≤ 2h;  `r1_zs`: |zs| ≤ 14h;
* `r1_t`: 0 ≤ t ≤ 8 for every field;  `r1_zB`, `r1_lt`, `r1_eq`: 0 or 1;
* `r2_held`: every entry of a2list (z1 z) is 0 or 1.
At a line not held (MalZ, the arithmetic's columns 0): `r2_mal`: every entry of a2list (z1 z) is 0 or 1 (and every A1 output is
0: `z1_wf0`).
-/
import TM.Arith.Sem.PChainA

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-! ### Slots -/

theorem name_num_excl (L : Line Nm) (s : Fin 14) : ¬ (isName L s = true ∧ isNum L s = true) := by
  unfold isName isNum
  rcases lineSlot L s with _ | ⟨n | k⟩ <;> simp

/-- a minus sign stands only in front of a part that is there -/
theorem lineMinus_used (L : Line Nm) (s : Fin 14) (h : lineMinus L s = true) :
    isName L s = true ∨ isNum L s = true := by
  cases L with
  | sum x p more v =>
    simp only [lineMinus, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hm⟩ := h
    cases e : more[s.val - 2]? with
    | none => simp [e] at hm
    | some sq =>
      have hslot : lineSlot (.sum x p more v) s = some sq.2 := by
        unfold lineSlot
        rw [ite_eq_right (by omega)]
        have e1 : s.val - 1 = (s.val - 2) + 1 := by omega
        simp only [lineOps]
        rw [e1, List.getElem?_cons_succ, List.getElem?_map, e]
        rfl
      unfold isName isNum
      rw [hslot]
      rcases sq with ⟨sg, o⟩
      cases o <;> simp
  | given => simp [lineMinus] at h
  | product => simp [lineMinus] at h
  | exactDiv => simp [lineMinus] at h
  | divRem => simp [lineMinus] at h
  | remDiv => simp [lineMinus] at h
  | less => simp [lineMinus] at h
  | greater => simp [lineMinus] at h
  | equal => simp [lineMinus] at h

/-- the selector of a sum table at a held line: -1, 0 or 1 -/
theorem zs_coef_bound (L : Line Nm) (s : Fin 14) :
    |zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s)| ≤ 1 := by
  have h1 := name_num_excl L s
  have h2 := lineMinus_used L s
  cases hn : isName L s <;> cases hu : isNum L s <;> cases hm : lineMinus L s <;> simp_all

/-! ### Balanced residues of the moduli -/

theorem balZ_le_hM {i : ℕ} (hi : i < 8) (v : ℤ) : |balZ (mods.getD i 0) v| ≤ hM (mods.getD i 0) := by
  have hb := balZ_bounds (mods_pos i hi) (mods_odd i hi) v
  unfold hM
  rw [abs_le]
  exact ⟨hb.1, hb.2⟩

theorem hM_nonneg {i : ℕ} (hi : i < 8) : 0 ≤ hM (mods.getD i 0) := by
  have := hM_two i hi
  have := mods_pos i hi
  omega

/-! ### Layer 13 at a held line -/

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

theorem zb01' (b : Bool) : zb b = 0 ∨ zb b = 1 := by cases b <;> simp

theorem r1_xB (hz : IfaceZ L lk z) (m b : ℕ) : a1xB z m b = 0 ∨ a1xB z m b = 1 := by
  unfold a1xB wfZ
  rw [hz.wf, one_mul]
  split_ifs <;> simp

theorem r1_xX (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ}
    (hi : i < 8) : |a1xX z (mods.getD i 0)| ≤ hM (mods.getD i 0) := by
  have hZ := zHeld_of_ifaceZ hz
  unfold a1xX formZ
  rw [wfZ_held hZ, one_mul, valZ_held hZ hok hsm, valZ_held hZ hok hsm, valZ_held hZ hok hsm,
    hZ.form, hZ.form, hZ.form, hZ.form]
  have hA := balZ_le_hM hi (fldVal L lk (.slot 1) : ℤ)
  have hV1 := balZ_le_hM hi (fldVal L lk .v1 : ℤ)
  have hV2 := balZ_le_hM hi (fldVal L lk .v2 : ℤ)
  have h0 := hM_nonneg hi
  cases h : lineForm L <;> simp [zb, h] <;> assumption

theorem r1_xL (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ}
    (hi : i < 8) : |a1xL z (mods.getD i 0)| ≤ 2 * hM (mods.getD i 0) := by
  have hZ := zHeld_of_ifaceZ hz
  unfold a1xL formZ
  rw [wfZ_held hZ, one_mul, valZ_held hZ hok hsm, valZ_held hZ hok hsm, valZ_held hZ hok hsm,
    hZ.form, hZ.form, hZ.form, hZ.form]
  have hA := balZ_le_hM hi (fldVal L lk (.slot 1) : ℤ)
  have hV1 := balZ_le_hM hi (fldVal L lk .v1 : ℤ)
  have hV2 := balZ_le_hM hi (fldVal L lk .v2 : ℤ)
  have h0 := hM_nonneg hi
  rw [abs_le] at hA hV1 hV2
  rw [abs_le]
  generalize balZ (mods.getD i 0) (fldVal L lk (.slot 1) : ℤ) = a at hA ⊢
  generalize balZ (mods.getD i 0) (fldVal L lk .v1 : ℤ) = b at hV1 ⊢
  generalize balZ (mods.getD i 0) (fldVal L lk .v2 : ℤ) = c at hV2 ⊢
  generalize hM (mods.getD i 0) = hh at *
  obtain ⟨ha1, ha2⟩ := hA
  obtain ⟨hb1, hb2⟩ := hV1
  obtain ⟨hc1, hc2⟩ := hV2
  cases h : lineForm L <;> simp [zb, h] <;> (try constructor) <;> linarith

theorem slots2_card : (Finset.univ.filter fun s : Fin 14 => 2 ≤ s.val).card = 12 := by decide

theorem r1_zs (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) {i : ℕ}
    (hi : i < 8) : |a1zs z (mods.getD i 0)| ≤ 14 * hM (mods.getD i 0) := by
  have hZ := zHeld_of_ifaceZ hz
  unfold a1zs usedZ
  rw [wfZ_held hZ, one_mul, valZ_held hZ hok hsm, valZ_held hZ hok hsm, hZ.name, hZ.number]
  have hsum : |∑ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val),
      (z (cName s) + z (cNumber s) - 2 * z (cMinus s)) * balZ (mods.getD i 0) (valZ z (.slot s))| ≤
      12 * hM (mods.getD i 0) := by
    have h1 := Finset.abs_sum_le_sum_abs (fun s : Fin 14 =>
      (z (cName s) + z (cNumber s) - 2 * z (cMinus s)) * balZ (mods.getD i 0) (valZ z (.slot s)))
      (Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val))
    have h2 : ∀ s ∈ Finset.univ.filter (fun s : Fin 14 => 2 ≤ s.val),
        |(z (cName s) + z (cNumber s) - 2 * z (cMinus s)) * balZ (mods.getD i 0) (valZ z (.slot s))| ≤
          hM (mods.getD i 0) := by
      intro s hs
      have hs2 : 2 ≤ s.val := (Finset.mem_filter.mp hs).2
      rw [hZ.name, hZ.number, hZ.minus s hs2, abs_mul]
      have hc := zs_coef_bound L s
      have hb := balZ_le_hM hi (valZ z (.slot s))
      have hb0 : 0 ≤ |balZ (mods.getD i 0) (valZ z (.slot s))| := abs_nonneg _
      nlinarith [abs_nonneg (zb (isName L s) + zb (isNum L s) - 2 * zb (lineMinus L s))]
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, slots2_card] at h3
    simp only [nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have hA := balZ_le_hM hi (fldVal L lk (.slot 1) : ℤ)
  have hV1 := balZ_le_hM hi (fldVal L lk .v1 : ℤ)
  have hu : |zb (isName L 1) + zb (isNum L 1)| ≤ 1 := by
    have := name_num_excl L 1
    cases hn : isName L 1 <;> cases hu : isNum L 1 <;> simp_all
  have h1 : |(zb (isName L 1) + zb (isNum L 1)) * balZ (mods.getD i 0) (fldVal L lk (.slot 1) : ℤ)| ≤
      hM (mods.getD i 0) := by
    rw [abs_mul]
    nlinarith [abs_nonneg (zb (isName L 1) + zb (isNum L 1)), abs_nonneg (balZ (mods.getD i 0) (fldVal L lk (.slot 1) : ℤ))]
  rw [abs_le] at hsum hV1 h1
  rw [abs_le]
  constructor <;> linarith [hsum.1, hsum.2, hV1.1, hV1.2, h1.1, h1.2]

theorem r1_t (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (F : Fld) :
    0 ≤ a1t z F ∧ a1t z F ≤ 8 := by
  have hZ := zHeld_of_ifaceZ hz
  unfold a1t
  rw [wfZ_held hZ, one_mul, tZ_eq, tlz_of_bcd (fld_bcd hZ F) (fldVal_lt hok hsm F)]
  have := tl_le (fldVal_lt hok hsm F)
  constructor
  · positivity
  · exact_mod_cast this

theorem r1_zB (hz : IfaceZ L lk z) : a1zB z = 0 ∨ a1zB z = 1 := by
  unfold a1zB wfZ
  rw [hz.wf, one_mul]
  split_ifs <;> simp

theorem r1_lt (hz : IfaceZ L lk z) (U W : Fld) (g : ℕ) : a1lt z U W g = 0 ∨ a1lt z U W g = 1 := by
  unfold a1lt wfZ
  rw [hz.wf, one_mul]
  split_ifs <;> simp

theorem r1_eq (hz : IfaceZ L lk z) (U W : Fld) (g : ℕ) : a1eq z U W g = 0 ∨ a1eq z U W g = 1 := by
  unfold a1eq wfZ
  rw [hz.wf, one_mul]
  split_ifs <;> simp

/-! ### Layer 14 at a held line -/

/-- **every code layer 14 writes at a held line is 0 or 1** -/
theorem r2_held (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9)
    (har : ∀ c ∈ Q4.colArith, z c = 0) : ∀ w ∈ a2list (z1 z), w.2 = 0 ∨ w.2 = 1 := by
  have hZ := zHeld_of_ifaceZ hz
  intro w hw
  have hval : ∀ c v, (c, v) ∈ a2list (z1 z) → v = z2 z c := fun c v h => (z2_a2 har h).symm
  have hv := hval w.1 w.2 hw
  rw [hv]
  unfold a2list at hw
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with ((⟨i, hi, hwi⟩ | ⟨i, hi, hwi⟩) | hw)
  · rw [← hwi]; simp only
    rw [p2_tp hZ har hok hsm hi]; exact ite01' _
  · rw [← hwi]; simp only
    rw [p2_ts har hi]; exact ite01' _
  · rcases hw with h | h | h | h | h | h | h | h <;> rw [h] <;> simp only
    · rw [z2_LTV2 hZ har hok hsm]; exact ite01' _
    · rw [z2_LTV1 hZ har hok hsm]; exact ite01' _
    · rw [z2_LTs0 hZ har hok hsm]; exact ite01' _
    · rw [z2_GT hZ har hok hsm]; exact ite01' _
    · rw [z2_EQ hZ har hok hsm]; exact ite01' _
    · rw [z2_cutP hZ har hok hsm]; exact ite01' _
    · rw [z2_cutE hZ har hok hsm]; exact ite01' _
    · rw [z2_cutR hZ har hok hsm]; exact ite01' _

end held

/-! ### Layer 14 at a line not held -/

/-- **every code layer 14 writes at a line not held is 0 or 1** -/
theorem r2_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) :
    ∀ w ∈ a2list (z1 z), w.2 = 0 ∨ w.2 = 1 := by
  have hm := malP_of hz har
  intro w hw
  have hv : w.2 = z2 z w.1 := (q2_at hz.wf har hw).symm
  rw [hv]
  unfold a2list at hw
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with ((⟨i, hi, hwi⟩ | ⟨i, hi, hwi⟩) | hw)
  · rw [← hwi]; simp only
    rw [q2_tp hz.wf har hi]; simp
  · rw [← hwi]; simp only
    rw [q2_ts hz.wf har hi]; simp
  · rcases hw with h | h | h | h | h | h | h | h <;> rw [h] <;> simp only
    · rw [hm.ltV2]; simp
    · rw [hm.ltV1]; simp
    · rw [hm.lts0]; simp
    · rw [hm.gt]; simp
    · rw [hm.eq]; simp
    · rw [hm.cutP]; simp
    · rw [hm.cutE]; simp
    · rw [hm.cutR]; simp

end TM.Arith.Sem
