/-
TM.Arith.Sem.Codes: the interface codes at a MARK as whole numbers (units of 2^-14), and the bounds of a held line (part of
lemma G's semantic chain).
* `slotVal L lk s`: the value of slot s (verdict1's `val`): the number, the looked-up value of the name (0 without one), 0 for
  an unused slot.  The BCD bits of slot s are those of `slotVal` (`bits_slotVal`).
* `ZHeld L lk z`: the whole-number reading of `IfaceCodes L lk r`: z is 1 exactly at the set flags and bits
  (`zHeld_of_iface`, for codes z with at' r c = z c 2^-14 on the interface columns).
* `ZMal z`: the reading of `MalformedCodes r`: wf = 0, every interface code 0 or 1 (`zMal_of_malformed`).
* `slotVal_lt`, `lineV1_lt`, `lineV2_lt`, `ops_le13`: on a line the interface holds, with look-ups below 10^9, every slot
  value, V1 and V2 are below 10^9, and there are at most 13 operands.
-/
import TM.Interface
import TM.Arith.Sem.Digits

open TM.System1

namespace TM.Arith.Sem

/-! ### Bits as whole numbers -/

/-- a bit as a whole number -/
def zb (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem zb_true : zb true = 1 := rfl
@[simp] theorem zb_false : zb false = 0 := rfl

theorem zb_01 (b : Bool) : zb b = 0 ∨ zb b = 1 := by cases b <;> simp

/-- reading a code: z 2^-14 = cv b gives z = [b] -/
theorem zb_of_cv {z : ℤ} {b : Bool} (h : (z : ℝ) * (2:ℝ) ^ (-14:ℤ) = cv b) : z = zb b := by
  have hp : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
  cases b
  · have h0 : (z : ℝ) * (2:ℝ) ^ (-14:ℤ) = 0 := by simpa [cv] using h
    have : (z:ℝ) = 0 := by
      rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · exact absurd h1 (ne_of_gt hp)
    simp only [zb_false]
    exact_mod_cast this
  · have h1 : (z : ℝ) * (2:ℝ) ^ (-14:ℤ) = 1 * (2:ℝ) ^ (-14:ℤ) := by simpa [cv] using h
    have : (z:ℝ) = 1 := mul_right_cancel₀ (ne_of_gt hp) h1
    simp only [zb_true]
    exact_mod_cast this

/-- reading a malformed code: z 2^-14 = 0 or 2^-14 gives z = 0 or 1 -/
theorem z01_of_cv {z : ℤ} (h : (z : ℝ) * (2:ℝ) ^ (-14:ℤ) = 0 ∨ (z : ℝ) * (2:ℝ) ^ (-14:ℤ) = cv true) : z = 0 ∨ z = 1 := by
  rcases h with h | h
  · left; have := zb_of_cv (b := false) (by simpa [cv] using h); simpa using this
  · right; have := zb_of_cv (b := true) h; simpa using this

/-! ### Slots -/

/-- the value of slot s of the line L with the look-ups lk (verdict1's `val`) -/
def slotVal (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) : ℕ :=
  match lineSlot L s with
  | some (.num k) => k
  | some (.name _) => (lk s).getD 0
  | none => 0

/-- the name flag of slot s -/
def isName (L : Line Nm) (s : Fin 14) : Bool := match lineSlot L s with | some (.name _) => true | _ => false

/-- the number flag of slot s -/
def isNum (L : Line Nm) (s : Fin 14) : Bool := match lineSlot L s with | some (.num _) => true | _ => false

/-- the found flag of slot s -/
def isFound (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) : Bool :=
  match lineSlot L s with | some (.name _) => (lk s).isSome | _ => false

/-- the BCD bits of slot s, as the interface writes them, are those of its value -/
theorem bits_slotVal (L : Line Nm) (lk : Fin 14 → Option ℕ) (s : Fin 14) (j : Fin 9) (k : Fin 4) :
    (match lineSlot L s with
      | some (.num n) => bcd n j k
      | some (.name _) => bcd ((lk s).getD 0) j k
      | none => false) = bcd (slotVal L lk s) j k := by
  unfold slotVal
  rcases lineSlot L s with _ | ⟨n | k'⟩
  · simp [bcd]
  · rfl
  · rfl

/-! ### The codes of a held line and of a line not held -/

/-- **the codes of a line the interface holds, as whole numbers** -/
structure ZHeld (L : Line Nm) (lk : Fin 14 → Option ℕ) (z : ℕ → ℤ) : Prop where
  wf : z cWF = 1
  form : ∀ f, z (cForm f) = zb (decide (lineForm L = f))
  name : ∀ s, z (cName s) = zb (isName L s)
  number : ∀ s, z (cNumber s) = zb (isNum L s)
  found : ∀ s, z (cFound s) = zb (isFound L lk s)
  minus : ∀ s : Fin 14, 2 ≤ s.val → z (cMinus s) = zb (lineMinus L s)
  bit : ∀ s j k, z (cBit s j k) = zb (bcd (slotVal L lk s) j k)
  v1 : ∀ j k, z (cV1 j k) = zb (bcd (lineV1 L) j k)
  v2 : ∀ j k, z (cV2 j k) = zb (bcd (lineV2 L) j k)

/-- **the codes of a line the interface does not hold, as whole numbers** -/
structure ZMal (z : ℕ → ℤ) : Prop where
  wf : z cWF = 0
  bits : ∀ c ∈ ifaceCols, z c = 0 ∨ z c = 1

theorem mem_wf : cWF ∈ ifaceCols := by decide +kernel
theorem mem_form : ∀ f : Form, cForm f ∈ ifaceCols := by intro f; cases f <;> decide +kernel
theorem mem_name : ∀ s : Fin 14, cName s ∈ ifaceCols := by decide +kernel
theorem mem_number : ∀ s : Fin 14, cNumber s ∈ ifaceCols := by decide +kernel
theorem mem_found : ∀ s : Fin 14, cFound s ∈ ifaceCols := by decide +kernel
theorem mem_minus : ∀ s : Fin 14, 2 ≤ s.val → cMinus s ∈ ifaceCols := by decide +kernel
theorem mem_bit : ∀ (s : Fin 14) (j : Fin 9) (k : Fin 4), cBit s j k ∈ ifaceCols := by decide +kernel
theorem mem_v1 : ∀ (j : Fin 9) (k : Fin 4), cV1 j k ∈ ifaceCols := by decide +kernel
theorem mem_v2 : ∀ (j : Fin 9) (k : Fin 4), cV2 j k ∈ ifaceCols := by decide +kernel

/-- **IfaceCodes as whole numbers** -/
theorem zHeld_of_iface {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} {z : ℕ → ℤ}
    (hc : IfaceCodes L lk r) (hz : ∀ c ∈ ifaceCols, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)) : ZHeld L lk z where
  wf := by have h := hc.wf; rw [hz _ mem_wf] at h; exact zb_of_cv h
  form f := by have h := hc.form f; rw [hz _ (mem_form f)] at h; exact zb_of_cv h
  name s := by have h := hc.name s; rw [hz _ (mem_name s)] at h; exact zb_of_cv h
  number s := by have h := hc.number s; rw [hz _ (mem_number s)] at h; exact zb_of_cv h
  found s := by have h := hc.found s; rw [hz _ (mem_found s)] at h; exact zb_of_cv h
  minus s hs := by have h := hc.minus s hs; rw [hz _ (mem_minus s hs)] at h; exact zb_of_cv h
  bit s j k := by
    have h := hc.bit s j k
    rw [hz _ (mem_bit s j k)] at h
    rw [zb_of_cv h]
    unfold slotVal
    rcases lineSlot L s with _ | ⟨n | k'⟩
    · simp [bcd]
    · rfl
    · rfl
  v1 j k := by have h := hc.v1 j k; rw [hz _ (mem_v1 j k)] at h; exact zb_of_cv h
  v2 j k := by have h := hc.v2 j k; rw [hz _ (mem_v2 j k)] at h; exact zb_of_cv h

/-- **MalformedCodes as whole numbers** -/
theorem zMal_of_malformed {r : Fin dq → B16} {z : ℕ → ℤ} (hc : MalformedCodes r)
    (hz : ∀ c ∈ ifaceCols, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)) : ZMal z where
  wf := by
    have h := hc.wf
    rw [hz _ mem_wf] at h
    have := zb_of_cv (b := false) (by simpa [cv] using h)
    simpa using this
  bits c hc' := by
    have h := hc.bits c hc'
    rw [hz _ hc'] at h
    exact z01_of_cv h

/-! ### Bounds of a held line -/

/-- what `lineOk` asks of a line (as TM.System1.Iface.lineOk_parts) -/
theorem lineOk_parts' {L : Line Nm} (hok : lineOk L = true) :
    (∀ o ∈ lineOps L, ∀ k, o = .num k → k < 10 ^ 9) ∧ lineV1 L < 10 ^ 9 ∧ lineV2 L < 10 ^ 9 ∧
      (lineForm L ≠ .sum ∨ 2 ≤ (lineOps L).length) ∧ (lineOps L).length ≤ 13 := by
  simp only [lineOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hn, h1⟩, h2⟩, h3⟩, h4⟩ := hok
  refine ⟨fun o ho k hk => ?_, h1, h2, h3, h4⟩
  have h5 := hn o ho
  subst hk
  simpa using h5

theorem lineV1_lt {L : Line Nm} (hok : lineOk L = true) : lineV1 L < 10 ^ 9 := (lineOk_parts' hok).2.1
theorem lineV2_lt {L : Line Nm} (hok : lineOk L = true) : lineV2 L < 10 ^ 9 := (lineOk_parts' hok).2.2.1
theorem ops_le13 {L : Line Nm} (hok : lineOk L = true) : (lineOps L).length ≤ 13 := (lineOk_parts' hok).2.2.2.2

/-- **every slot value of a held line is below 10^9** -/
theorem slotVal_lt {L : Line Nm} {lk : Fin 14 → Option ℕ} (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) (s : Fin 14) : slotVal L lk s < 10 ^ 9 := by
  unfold slotVal
  rcases h : lineSlot L s with _ | ⟨n | k⟩
  · simp
  · cases hl : lk s with
    | none => simp
    | some v => simpa using hsm s v hl
  · have hmem : Operand.num k ∈ lineOps L := by
      unfold lineSlot at h
      split_ifs at h with h0
      · simp at h
      · exact List.mem_of_getElem? h
    exact (lineOk_parts' hok).1 _ hmem k rfl

end TM.Arith.Sem
