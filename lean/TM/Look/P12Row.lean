/-
TM.Look.P12Row: the row of a MARK at layer 12's input (after layer 11), in integer form with the shifts s12
(TM.Look.MarkE1.IntRowE), and the input conditions of TM.Look.P12Step (`InOK`), from the row after the parse (`ParseRow`, with
Interface 1.3's clause that every other column holds 0), after layer 10 (`Mark10`) and after layer 11 (`Mark11`, with the
look-up results at the weights of layer 11's output rows, TM.Look.Inner.llW).
-/
import TM.Look.P12Step
import TM.Look.Inner

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P12

open Cert TM.Parse

/-! ## 1. Columns -/

theorem getD_of_mem {l : List ℕ} {c : ℕ} (h : c ∈ l) : ∃ i, i < l.length ∧ l.getD i 0 = c := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]⟩

theorem cv_bin (b : Bool) : cv b = 0 ∨ cv b = cv true := by cases b <;> simp [cv]

theorem cv_true : cv true = (2:ℝ) ^ (-14:ℤ) := by simp [cv]

theorem at'_eq (r : Fin dq → B16) (c : Fin dq) : at' r c.val = (r c).val := by
  unfold at'; rw [dif_pos c.isLt]

theorem lens_chk : Q4.colForm.length = 9 ∧ Q4.colName.length = 14 ∧ Q4.colNumber.length = 14 ∧ Q4.colFound.length = 14 ∧
    Q4.colMinus.length = 14 ∧ Q4.colBit.length = 14 ∧ Q4.colBit.all (·.length == 36) = true ∧ Q4.colV1.length = 36 ∧
    Q4.colV2.length = 36 ∧ Q4.colSlotCode.length = 14 ∧ Q4.colSlotCode.all (·.length == 22) = true ∧
    Q4.colHasName.length = 14 ∧ Q4.colPoolA.length = 518 := by decide

theorem form_of_lt {i : ℕ} (hi : i < 9) : ∃ f : Form, f.idx = i := by
  interval_cases i
  exacts [⟨.given, rfl⟩, ⟨.product, rfl⟩, ⟨.exact, rfl⟩, ⟨.quot, rfl⟩, ⟨.rem, rfl⟩, ⟨.sum, rfl⟩, ⟨.lt, rfl⟩, ⟨.gt, rfl⟩,
    ⟨.eq, rfl⟩]

/-- a column of a list of lists of length n each: an index pair -/
theorem getD2_of_mem {L : List (List ℕ)} {n : ℕ} (hn : L.all (·.length == n) = true) {c : ℕ} (h : c ∈ L.flatten) :
    ∃ s i, s < L.length ∧ i < n ∧ (L.getD s []).getD i 0 = c := by
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨i, hi, hc⟩ := getD_of_mem hcl
  have hlen := List.all_eq_true.mp hn _ hl
  simp only [beq_iff_eq] at hlen
  refine ⟨s, i, hs, hlen ▸ hi, ?_⟩
  have e : L.getD s [] = L[s] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
  rw [e]; exact hc

/-- **the interface codes of a held line are 0 or 2^-14** -/
theorem iface_bin_codes {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} (h : IfaceCodes L lk r) :
    ∀ c ∈ ifaceCols, at' r c = 0 ∨ at' r c = cv true := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -, -⟩ := lens_chk
  intro c hc
  unfold ifaceCols at hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with ((((((((rfl | hf) | hn) | hnu) | hfo) | hmi) | hb) | hv1) | hv2)
  · right; exact h.wf
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hf
    rw [l1] at hi
    obtain ⟨f, rfl⟩ := form_of_lt hi
    rw [show Q4.colForm.getD f.idx 0 = cForm f from rfl, h.form f]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hn
    rw [l2] at hi
    rw [show Q4.colName.getD i 0 = cName ⟨i, hi⟩ from rfl, h.name _]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hnu
    rw [l3] at hi
    rw [show Q4.colNumber.getD i 0 = cNumber ⟨i, hi⟩ from rfl, h.number _]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hfo
    rw [l4] at hi
    rw [show Q4.colFound.getD i 0 = cFound ⟨i, hi⟩ from rfl, h.found _]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hmi
    rw [List.length_drop, l5] at hi
    have e : (Q4.colMinus.drop 2).getD i 0 = cMinus ⟨i + 2, by omega⟩ := by
      unfold cMinus
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2 <;> simp <;> omega
    rw [e, h.minus _ (by show 2 ≤ i + 2; omega)]; exact cv_bin _
  · obtain ⟨s, i, hs, hi, rfl⟩ := getD2_of_mem l7 hb
    rw [l6] at hs
    have e : (Q4.colBit.getD s []).getD i 0 = cBit ⟨s, hs⟩ ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩ := by
      unfold cBit; congr 1; simp only; omega
    rw [e, h.bit _ _ _]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hv1
    rw [l8] at hi
    have e : Q4.colV1.getD i 0 = cV1 ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩ := by
      unfold cV1; congr 1; simp only; omega
    rw [e, h.v1 _ _]; exact cv_bin _
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hv2
    rw [l9] at hi
    have e : Q4.colV2.getD i 0 = cV2 ⟨i / 4, by omega⟩ ⟨i % 4, by omega⟩ := by
      unfold cV2; congr 1; simp only; omega
    rw [e, h.v2 _ _]; exact cv_bin _

/-! ## 2. The values of a MARK row after the parse -/

/-- the value of an entry that is a code: 0, 2^-14 or -2^-14 -/
def IsCode (v : ℝ) : Prop := v = 0 ∨ v = (2:ℝ) ^ (-14:ℤ) ∨ v = -(2:ℝ) ^ (-14:ℤ)

theorem sv_code (b : Bool) : IsCode (sv b) := by cases b <;> simp [sv, IsCode]

theorem cvt_code : IsCode (cv true) := by right; left; exact cv_true

theorem zero_code : IsCode 0 := Or.inl rfl

theorem bin_code {v : ℝ} (h : v = 0 ∨ v = cv true) : IsCode v := by
  rcases h with h | h
  · rw [h]; exact zero_code
  · rw [h]; exact cvt_code

/-- the interface and HASNAME of a MARK row after the parse hold 0 or 2^-14 -/
theorem parse_bin {pl : Option (Line Nm)} {r : Fin dq → B16} (h : ParseRow pl r) :
    ∀ c ∈ binCols, at' r c = 0 ∨ at' r c = cv true := by
  intro c hc
  unfold binCols at hc
  rcases List.mem_append.mp hc with hi | hh
  · have hcodes := h.codes
    cases pl with
    | some L => exact iface_bin_codes hcodes.1 c hi
    | none => exact hcodes.bits c hi
  · obtain ⟨i, hi, rfl⟩ := getD_of_mem hh
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12, -⟩ := lens_chk
    rw [List.length_drop, l12] at hi
    have e : (Q4.colHasName.drop 1).getD i 0 = cHas ⟨i + 1, by omega⟩ := by
      unfold cHas
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2 <;> simp <;> omega
    rw [e]
    have hcodes := h.codes
    cases pl with
    | some L => rw [hcodes.2 _ (by show 1 ≤ i + 1; omega)]; exact cv_bin _
    | none => exact hcodes.has _ (by show 1 ≤ i + 1; omega)

/-- every entry of a MARK row after the parse off the anchors and the payload is a code -/
theorem parse_code {pl : Option (Line Nm)} {r : Fin dq → B16} (h : ParseRow pl r) (c : Fin dq)
    (hanc : c.val ∉ Q4.anchors) (hpay : c.val ∉ payloadCols) : IsCode (r c).val := by
  rw [← at'_eq]
  by_cases hb : c.val ∈ binCols
  · exact bin_code (parse_bin h c.val hb)
  by_cases hsc : c.val ∈ Q4.colSlotCode.flatten
  · obtain ⟨-, -, -, -, -, -, -, -, -, l10, l11, -, -⟩ := lens_chk
    obtain ⟨s, b, hs, hb', he⟩ := getD2_of_mem l11 hsc
    rw [l10] at hs
    have e : c.val = cCode ⟨s, hs⟩ ⟨b, hb'⟩ := he.symm
    rw [e]
    have hsl := h.slotCode ⟨s, hs⟩
    cases pl with
    | some L =>
      rw [hsl ⟨b, hb'⟩]
      split
      · exact sv_code _
      · exact zero_code
    | none =>
      rcases hsl with ⟨-, h0⟩ | ⟨-, n, hn⟩
      · rw [h0]; exact zero_code
      · rw [hn]; exact sv_code _
  -- every other column: 0 by the rest clause (the anchors, the interface, the parse's own columns aside)
  have hi : c.val ∉ ifaceCols := fun hm => hb (List.mem_append_left _ hm)
  have hp : c.val ∉ parseOnlyCols := by
    intro hm
    unfold parseOnlyCols at hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (((h1 | h2) | h3) | h4) | h5
    · exact hsc h1
    · exact hpay (by unfold payloadCols; simp [h2])
    · exact hpay (by unfold payloadCols; simp [h3])
    · exact hpay (by unfold payloadCols; simp [h4])
    · exact hb (List.mem_append_right _ h5)
  rw [at'_eq, h.rest c hanc hi hp]; exact zero_code

/-! ## 3. Column facts (kernel checks) -/

/-- the bit masks of the column lists (computed by the kernel where a check needs them) -/
def poolM : ℕ := maskOf Q4.colPoolA
def copyM : ℕ := maskOf Q4.colCopy
def payM : ℕ := maskOf payloadCols
def ancM : ℕ := maskOf anc
def vetoM : ℕ := maskOf Q4.vetoSupport

theorem mem_of_mask {l : List ℕ} {c : ℕ} (h : (maskOf l).testBit c = true) : c ∈ l := (testBit_maskOf l c).mp h

theorem not_mem_of_mask {l : List ℕ} {c : ℕ} (h : (!(maskOf l).testBit c) = true) : c ∉ l := by
  intro hm; rw [(testBit_maskOf l c).mpr hm] at h; exact Bool.noConfusion h

theorem rc_pool : Q4.colPoolA.all (fun c => decide (c < 2560) && !ancM.testBit c && !copyM.testBit c &&
    !payM.testBit c && (s12 c == 44 || s12 c == 45)) = true := by decide +kernel

theorem rc_ll : (ll44 ++ ll45).all (fun c => poolM.testBit c) = true := by decide +kernel

theorem rc_anc : anc.all (fun c => !copyM.testBit c && !payM.testBit c && !poolM.testBit c) = true := by decide +kernel

theorem rc_bin : binCols.all (fun c => !poolM.testBit c && !copyM.testBit c && !payM.testBit c && !ancM.testBit c) = true := by
  decide +kernel

theorem rc_veto : Q4.vetoSupport.all (fun c => !poolM.testBit c && !ancM.testBit c) = true := by decide +kernel

theorem rc_vetoM : (List.range 2560).all (fun c => (fld Models.Qwen3_4B.vq c % 32768 != 0) == vetoM.testBit c) = true := by
  decide +kernel

theorem anc_eq : anc = Q4.anchors := rfl

theorem pool_facts {c : ℕ} (hc : c ∈ Q4.colPoolA) : c < 2560 ∧ c ∉ anc ∧ c ∉ Q4.colCopy ∧ c ∉ payloadCols ∧
    (s12 c = 44 ∨ s12 c = 45) := by
  have h1 := List.all_eq_true.mp rc_pool c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
  exact ⟨a1, not_mem_of_mask a2, not_mem_of_mask a3, not_mem_of_mask a4, a5⟩

theorem s12_zero {c : ℕ} (hc : c ∉ Q4.colPoolA) : s12 c = 0 := by
  have h2 := List.all_eq_true.mp rc_ll
  unfold s12
  split_ifs with h44 h45
  · rw [m44_eq, testBit_maskOf] at h44
    exact absurd (mem_of_mask (h2 c (List.mem_append_left _ h44))) hc
  · rw [m45_eq, testBit_maskOf] at h45
    exact absurd (mem_of_mask (h2 c (List.mem_append_right _ h45))) hc
  · rfl

theorem anc_facts {c : ℕ} (hc : c ∈ anc) : c ∉ Q4.colCopy ∧ c ∉ payloadCols ∧ c ∉ Q4.colPoolA := by
  have h1 := List.all_eq_true.mp rc_anc c hc
  simp only [Bool.and_eq_true] at h1
  exact ⟨not_mem_of_mask h1.1.1, not_mem_of_mask h1.1.2, not_mem_of_mask h1.2⟩

theorem bin_facts {c : ℕ} (hc : c ∈ binCols) : c ∉ Q4.colPoolA ∧ c ∉ Q4.colCopy ∧ c ∉ payloadCols ∧ c ∉ anc := by
  have h1 := List.all_eq_true.mp rc_bin c hc
  simp only [Bool.and_eq_true] at h1
  exact ⟨not_mem_of_mask h1.1.1.1, not_mem_of_mask h1.1.1.2, not_mem_of_mask h1.1.2, not_mem_of_mask h1.2⟩

theorem veto_facts {c : ℕ} (hc : c ∈ Q4.vetoSupport) : c ∉ Q4.colPoolA ∧ c ∉ anc := by
  have h1 := List.all_eq_true.mp rc_veto c hc
  simp only [Bool.and_eq_true] at h1
  exact ⟨not_mem_of_mask h1.1, not_mem_of_mask h1.2⟩

theorem veto_iff {c : ℕ} (hc : c < 2560) : fld Models.Qwen3_4B.vq c % 32768 ≠ 0 ↔ c ∈ Q4.vetoSupport := by
  have h1 := List.all_eq_true.mp rc_vetoM c (List.mem_range.mpr hc)
  simp only [beq_iff_eq] at h1
  rw [← testBit_maskOf, show maskOf Q4.vetoSupport = vetoM from rfl, ← h1]
  simp

/-! ## 4. The weights of layer 11 and the look-up results -/

theorem bv_10240 : (bv 10240).val = (2:ℝ) ^ (-47:ℤ) := by
  rw [val_ivb, show ivb 10240 = 2 ^ 86 by decide]
  rw [show ((2 ^ 86 : ℤ) : ℝ) = (2:ℝ) ^ (86:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num

theorem bv_10112 : (bv 10112).val = (2:ℝ) ^ (-48:ℤ) := by
  rw [val_ivb, show ivb 10112 = 2 ^ 85 by decide]
  rw [show ((2 ^ 85 : ℤ) : ℝ) = (2:ℝ) ^ (85:ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num

theorem cLL_mem (f : Fin 14) (k : Fin 37) : cLL f k ∈ Q4.colPoolA := by
  unfold cLL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, l13⟩ := lens_chk
  have hi : 37 * f.val + k.val < Q4.colPoolA.length := by rw [l13]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem ll_w_at (f : Fin 14) (k : Fin 37) :
    entryBits TM.Look.Data.L11.B.o TM.Look.vq40 (cLL f k) (f.val * 128 + k.val) =
      if s12 (cLL f k) = 44 then 10240 else 10112 := by
  have h := List.all_eq_true.mp ll_w f.val (List.mem_range.mpr f.isLt)
  have h2 := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  simp only [beq_iff_eq] at h2
  exact h2

/-- layer 11 of the file -/
abbrev A11f : Layer dq Hq Gq mq Fq := layerOf TM.Look.Data.L11.B TM.Look.vq40 2560 32 8 64 9728

theorem llW_eq (f : Fin 14) (k : Fin 37) : llW A11f f k = (2:ℝ) ^ (-3 - (s12 (cLL f k) : ℤ)) := by
  have hp := pool_facts (cLL_mem f k)
  unfold llW
  rw [dif_pos hp.1]
  show (bentry TM.Look.Data.L11.B.o TM.Look.vq40 (cLL f k) (f.val * (2 * 64) + 0 * 64 + k.val)).val = _
  unfold bentry
  rw [show f.val * (2 * 64) + 0 * 64 + k.val = f.val * 128 + k.val by ring, ll_w_at]
  rcases hp.2.2.2.2 with h | h
  · rw [if_pos h, bv_10240, h]; norm_num
  · rw [if_neg (by omega), bv_10112, h]; norm_num

theorem llTarget_vals (lk : Fin 14 → Option ℕ) (f : Fin 14) (k : Fin 37) :
    llTarget (llW A11f) lk f k = 0 ∨ llTarget (llW A11f) lk f k = 127 * (2:ℝ) ^ (-14 - (s12 (cLL f k) : ℤ)) := by
  unfold llTarget
  have e : llW A11f f k * (127 / 2048) = 127 * (2:ℝ) ^ (-14 - (s12 (cLL f k) : ℤ)) := by
    rw [llW_eq, show (-14 - (s12 (cLL f k) : ℤ)) = (-3 - (s12 (cLL f k) : ℤ)) + (-11) by ring, zpow_add₀ two_ne_zero]
    norm_num; ring
  cases lk f with
  | none => left; rfl
  | some v =>
    dsimp only
    split_ifs
    · right; exact e
    · left; rfl

/-- the index of a column of POOL_A: it is LL_temp[f][k] -/
theorem pool_index {c : ℕ} (hc : c ∈ Q4.colPoolA) : ∃ f : Fin 14, ∃ k : Fin 37, cLL f k = c := by
  obtain ⟨i, hi, he⟩ := getD_of_mem hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, l13⟩ := lens_chk
  rw [l13] at hi
  refine ⟨⟨i / 37, by omega⟩, ⟨i % 37, by omega⟩, ?_⟩
  unfold cLL; simp only; rw [show 37 * (i / 37) + i % 37 = i by omega]; exact he

/-! ## 5. The row at layer 12's input in integer form -/

/-- the whole number of an entry (shifts s12): 127 or 0 in POOL_A, 1, -1 or 0 elsewhere -/
noncomputable def codeOf (c : ℕ) (v : ℝ) : ℤ :=
  if c ∈ Q4.colPoolA then (if v = 0 then 0 else 127)
  else if v = (2:ℝ) ^ (-14:ℤ) then 1 else if v = -(2:ℝ) ^ (-14:ℤ) then -1 else 0

/-- the integer row of a MARK row at layer 12's input -/
noncomputable def zOf (z0 : Fin dq → B16) (c : ℕ) : ℤ := if h : c < 2560 then codeOf c (z0 ⟨c, h⟩).val else 0

theorem code_val {c : ℕ} (hc : c ∉ Q4.colPoolA) {v : ℝ} (hv : IsCode v) : v = (codeOf c v : ℝ) * (2:ℝ) ^ (-14 - (s12 c : ℤ)) := by
  rw [s12_zero hc]
  unfold codeOf
  rw [if_neg hc]
  have hp : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
  rcases hv with h | h | h
  · rw [h]; simp
  · rw [if_pos h, h]; norm_num
  · rw [if_neg (by rw [h]; linarith), if_pos h, h]; norm_num

theorem code_small {c : ℕ} {v : ℝ} : codeOf c v = 0 ∨ codeOf c v = 127 ∨ codeOf c v = 1 ∨ codeOf c v = -1 := by
  unfold codeOf; split_ifs <;> simp

theorem bin_lt0 : binCols.all (fun c => decide (c < 2560)) = true := by decide +kernel

/-- **the row of a MARK at layer 12's input**, in integer form with the shifts s12, meets the input conditions -/
theorem in_row {pl : Option (Line Nm)} {x0 y0 z0 : Fin dq → B16} {lk : Fin 14 → Option ℕ}
    (hx : ParseRow pl x0) (h10 : Mark10 x0 y0) (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk)) :
    IntRowE z0 (fun c => zOf z0 c.val) s12 ∧ InOK (zOf z0) := by
  -- the value of z0 off POOL_A, the copy columns and the payload: the parse's
  have hkeep : ∀ c : Fin dq, c.val ∉ Q4.colPoolA → c.val ∉ Q4.colCopy → c.val ∉ payloadCols → (z0 c).val = (x0 c).val :=
    fun c h1 h2 h3 => by rw [h11.keep c h1, h10.keep c h2 h3]
  have herased : ∀ c : Fin dq, c.val ∉ Q4.colPoolA → (c.val ∈ Q4.colCopy ∨ c.val ∈ payloadCols) → (z0 c).val = 0 :=
    fun c h1 h2 => by rw [h11.keep c h1, h10.erased c h2]
  -- in POOL_A: the look-up results
  have hpool : ∀ c : Fin dq, c.val ∈ Q4.colPoolA →
      (z0 c).val = 0 ∨ (z0 c).val = 127 * (2:ℝ) ^ (-14 - (s12 c.val : ℤ)) := by
    intro c hc
    obtain ⟨f, k, hfk⟩ := pool_index hc
    have h := h11.ll f k
    rw [hfk, at'_eq] at h
    rw [h]
    have := llTarget_vals lk f k
    rwa [hfk] at this
  -- every entry off the anchors is its code times its unit
  have hcode : ∀ c : Fin dq, c.val ∉ anc → (z0 c).val = (zOf z0 c.val : ℝ) * (2:ℝ) ^ (-14 - (s12 c.val : ℤ)) := by
    intro c hca
    unfold zOf
    rw [dif_pos c.isLt]
    by_cases hp : c.val ∈ Q4.colPoolA
    · unfold codeOf
      rw [if_pos hp]
      rcases hpool c hp with h | h
      · rw [if_pos h, h]; simp
      · have hne : (z0 c).val ≠ 0 := by rw [h]; positivity
        rw [if_neg hne, h]; push_cast; ring
    · apply code_val hp
      by_cases hcp : c.val ∈ Q4.colCopy ∨ c.val ∈ payloadCols
      · rw [herased c hp hcp]; exact zero_code
      · push Not at hcp
        rw [hkeep c hp hcp.1 hcp.2]
        exact parse_code hx c (by rw [← anc_eq]; exact hca) hcp.2
  have hsmall : ∀ c : Fin 2560, |zOf z0 c.val| ≤ 256 := by
    intro c
    unfold zOf; rw [dif_pos c.isLt]
    rcases (code_small : codeOf c.val (z0 ⟨c.val, c.isLt⟩).val = 0 ∨ _ ∨ _ ∨ _) with h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨⟨h11.fin, fun c hc => ?_, hcode, hsmall, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · -- the anchors
    obtain ⟨a1, a2, a3⟩ := anc_facts hc
    rw [hkeep c a3 a1 a2, ← at'_eq]
    exact hx.anchors c.val (by rw [← anc_eq]; exact hc)
  · -- the norm budget
    rw [restSq_intE (z' := zOf z0) (s := s12) (fun c hc => hcode c hc)]
    have hb : sqIE s12 (zOf z0) ≤ 2560 := by
      unfold sqIE
      have hle : ∀ x ∈ (List.range 2560).map (fun c => if c ∈ anc then (0:ℚ) else ((zOf z0 c : ℤ) : ℚ) ^ 2 / 4 ^ s12 c),
          x ≤ 1 := by
        intro x hx'
        rw [List.mem_map] at hx'
        obtain ⟨c, hcr, rfl⟩ := hx'
        split_ifs
        · norm_num
        · have hc' := List.mem_range.mp hcr
          unfold zOf; rw [dif_pos hc']
          by_cases hp : c ∈ Q4.colPoolA
          · have hs := (pool_facts hp).2.2.2.2
            have h4 : (4:ℚ) ^ 44 ≤ 4 ^ s12 c := by
              rcases hs with h | h <;> rw [h] <;> norm_num
            have hsq : ((codeOf c (z0 ⟨c, hc'⟩).val : ℤ) : ℚ) ^ 2 ≤ 127 ^ 2 := by
              rcases (code_small : codeOf c (z0 ⟨c, hc'⟩).val = 0 ∨ _ ∨ _ ∨ _) with h | h | h | h <;> rw [h] <;> norm_num
            rw [div_le_one (by positivity)]
            calc ((codeOf c (z0 ⟨c, hc'⟩).val : ℤ) : ℚ) ^ 2 ≤ 127 ^ 2 := hsq
              _ ≤ 4 ^ 44 := by norm_num
              _ ≤ 4 ^ s12 c := h4
          · rw [s12_zero hp, pow_zero, div_one]
            unfold codeOf; rw [if_neg hp]
            split_ifs <;> norm_num
      have hs := List.sum_le_card_nsmul _ 1 hle
      rw [List.length_map, List.length_range] at hs
      calc _ ≤ (2560 : ℕ) • (1 : ℚ) := hs
        _ = 2560 := by norm_num
    have hbR : ((sqIE s12 (zOf z0) : ℚ) : ℝ) ≤ 2560 := by exact_mod_cast hb
    calc ((sqIE s12 (zOf z0) : ℚ) : ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 2560 * (2:ℝ) ^ (-28:ℤ) := by gcongr
      _ ≤ 356 / 10000 := by norm_num
  · intro c hc; unfold zOf; rw [dif_neg (by omega)]
  · intro c hc
    have hlt := (pool_facts hc).1
    unfold zOf; rw [dif_pos hlt]; unfold codeOf; rw [if_pos hc]
    split_ifs <;> simp
  · intro c hc
    unfold zOf
    split_ifs
    · unfold codeOf; rw [if_neg hc]; split_ifs <;> simp
    · simp
  · intro c hc
    obtain ⟨b1, b2, b3, b4⟩ := bin_facts hc
    have hlt : c < 2560 := of_decide_eq_true (List.all_eq_true.mp bin_lt0 c hc)
    unfold zOf; rw [dif_pos hlt]
    have hv := parse_bin hx c hc
    rw [show at' x0 c = (x0 ⟨c, hlt⟩).val by unfold at'; rw [dif_pos hlt]] at hv
    rw [hkeep ⟨c, hlt⟩ b1 b2 b3]
    unfold codeOf; rw [if_neg b1]
    have hp : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
    rcases hv with h | h
    · rw [h]; left
      rw [if_neg (ne_of_lt hp), if_neg (by intro h'; linarith)]
    · rw [h, cv_true, if_pos rfl]; right; rfl
  · intro c hv
    by_cases hlt : c < 2560
    · have hm := (veto_iff hlt).mp hv
      obtain ⟨v1, v2⟩ := veto_facts hm
      unfold zOf; rw [dif_pos hlt]
      have h0 := hx.veto c hm
      rw [show at' x0 c = (x0 ⟨c, hlt⟩).val by unfold at'; rw [dif_pos hlt]] at h0
      have hz : (z0 ⟨c, hlt⟩).val = 0 := by
        by_cases hcp : c ∈ Q4.colCopy ∨ c ∈ payloadCols
        · exact herased ⟨c, hlt⟩ v1 hcp
        · push Not at hcp
          rw [hkeep ⟨c, hlt⟩ v1 hcp.1 hcp.2, h0]
      unfold codeOf; rw [if_neg v1, hz]
      have : (0:ℝ) ≠ (2:ℝ) ^ (-14:ℤ) := by positivity
      rw [if_neg this, if_neg (by have := (show (0:ℝ) < (2:ℝ) ^ (-14:ℤ) by positivity); linarith)]
    · unfold zOf; rw [dif_neg hlt]

end TM.Look.P12
