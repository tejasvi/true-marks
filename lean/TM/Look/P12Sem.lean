/-
TM.Look.P12Sem: layer 12's output at a MARK is the `LookRow` of its line (Interface 1.3).  From the new row `outZ` of
TM.Look.P12Step, column by column:
* the found flag and the value bits of slot f gain 1 exactly where the look-up of slot f found a value (and the bit is 1): the
  found flag was 0 and the value bits of a name slot were 0 after the parse, so they now hold the look-up; a slot without a
  look-up keeps its codes;
* wf stays 2^-14 on a line the interface holds (its count is 15), and becomes 0 on every other line;
* minus_s stays on a held line (HASNAME_s = name_s there);
* LL_temp, the slot codes and HASNAME become 0; every other column keeps its value.
-/
import TM.Look.P12Row

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2 TM.System1

namespace TM.Look.P12

open Cert TM.Parse

/-! ## 1. Column facts (kernel checks) -/

def allDM : ℕ := maskOf allD
def ifaceM : ℕ := maskOf ifaceCols
def parseOnlyM : ℕ := maskOf parseOnlyCols
def anchorsM : ℕ := maskOf Q4.anchors

theorem sc_untouched : (Q4.colForm ++ Q4.colName ++ Q4.colNumber ++ Q4.colV1 ++ Q4.colV2).all (fun c => !allDM.testBit c) = true := by
  decide +kernel

theorem sc_conv : (List.range 14).all (fun f => (List.range 37).all (fun k =>
    (convU.getD (37 * f + k) (0, 0, 0)).2.1 == Q4.colPoolA.getD (37 * f + k) 0 &&
    (convU.getD (37 * f + k) (0, 0, 0)).2.2 ==
      (if k = 0 then Q4.colFound.getD f 0 else (Q4.colBit.getD f []).getD (k - 1) 0))) = true := by decide +kernel

theorem sc_minus : (List.range 12).all (fun i => (minusU.getD i (0, 0, 0, 0)).2 ==
    (Q4.colHasName.getD (i + 2) 0, Q4.colName.getD (i + 2) 0, Q4.colMinus.getD (i + 2) 0)) = true := by decide +kernel

theorem sc_lens : convU.length = 518 ∧ minusU.length = 12 := by decide +kernel

theorem sc_lt : Q4.vetoSupport.all (fun c => decide (c < 2560)) && binCols.all (fun c => decide (c < 2560)) = true := by
  decide +kernel

theorem sc_arith : Q4.colArith.all (fun c => poolM.testBit c || (!allDM.testBit c && decide (c < 2560) &&
    (copyM.testBit c || payM.testBit c ||
      (!anchorsM.testBit c && !ifaceM.testBit c && !parseOnlyM.testBit c)))) = true := by decide +kernel

theorem getD_mem' {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]; exact List.getElem_mem h

/-- the conversion of LL_temp[f][k] -/
theorem conv_at (f : Fin 14) (k : Fin 37) : ∃ e ∈ convU, e.2.1 = cLL f k ∧
    e.2.2 = (if k.val = 0 then Q4.colFound.getD f.val 0 else (Q4.colBit.getD f.val []).getD (k.val - 1) 0) := by
  have hB := sc_conv
  have hD := sc_lens.1
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hB f.val (List.mem_range.mpr f.isLt)) k.val
    (List.mem_range.mpr k.isLt)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨convU.getD (37 * f.val + k.val) (0, 0, 0), getD_mem' (by rw [hD]; omega) _, h2.1, h2.2⟩

/-- the minus erasure of slot s (2 <= s) -/
theorem minus_at (s : Fin 14) (hs : 2 ≤ s.val) : ∃ e ∈ minusU, e.2 = (cHas s, cName s, cMinus s) := by
  have hC := sc_minus
  have hE := sc_lens.2
  have h2 := List.all_eq_true.mp hC (s.val - 2) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at h2
  refine ⟨minusU.getD (s.val - 2) (0, 0, 0, 0), getD_mem' (by rw [hE]; omega) _, ?_⟩
  rw [h2]; unfold cHas cName cMinus; rw [show s.val - 2 + 2 = s.val by omega]

theorem untouched {c : ℕ} (hc : c ∈ Q4.colForm ++ Q4.colName ++ Q4.colNumber ++ Q4.colV1 ++ Q4.colV2) : c ∉ allD := by
  exact not_mem_of_mask (List.all_eq_true.mp sc_untouched c hc)

theorem bin_lt {c : ℕ} (hc : c ∈ binCols) : c < 2560 := by
  have h := sc_lt
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 c hc)

theorem iface_bin {c : ℕ} (hc : c ∈ ifaceCols) : c ∈ binCols := List.mem_append_left _ hc

/-! ## 2. The input row and the output row, at the interface's columns -/

theorem z_bin {pl : Option (Line Nm)} {x0 y0 z0 : Fin dq → B16} {lk : Fin 14 → Option ℕ}
    (hx : ParseRow pl x0) (h10 : Mark10 x0 y0) (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk)) {c : ℕ} (hc : c ∈ binCols) :
    at' x0 c = (zOf z0 c : ℝ) * (2:ℝ) ^ (-14:ℤ) ∧ (zOf z0 c = 0 ∨ zOf z0 c = 1) := by
  have hlt := bin_lt hc
  obtain ⟨b1, b2, b3, b4⟩ := bin_facts hc
  have hv := parse_bin hx c hc
  have hx0 : at' x0 c = (x0 ⟨c, hlt⟩).val := by unfold at'; rw [dif_pos hlt]
  have hz : (z0 ⟨c, hlt⟩).val = (x0 ⟨c, hlt⟩).val := by rw [h11.keep ⟨c, hlt⟩ b1, h10.keep ⟨c, hlt⟩ b2 b3]
  unfold zOf; rw [dif_pos hlt, hz]
  unfold codeOf; rw [if_neg b1]
  rw [hx0] at hv ⊢
  rcases hv with h | h
  · rw [h]
    have : (0:ℝ) ≠ (2:ℝ) ^ (-14:ℤ) := by positivity
    rw [if_neg this, if_neg (by have := (show (0:ℝ) < (2:ℝ) ^ (-14:ℤ) by positivity); linarith)]
    simp
  · rw [h, cv_true, if_pos rfl]; simp

theorem z_ll {y0 z0 : Fin dq → B16} {lk : Fin 14 → Option ℕ} (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
    (f : Fin 14) (k : Fin 37) : zOf z0 (cLL f k) = if llTarget (llW A11f) lk f k = 0 then 0 else 127 := by
  have hp := pool_facts (cLL_mem f k)
  unfold zOf; rw [dif_pos hp.1]
  unfold codeOf; rw [if_pos (cLL_mem f k)]
  have h := h11.ll f k
  unfold at' at h; rw [dif_pos hp.1] at h
  rw [h]

theorem llW_pos (f : Fin 14) (k : Fin 37) : 0 < llW A11f f k := by rw [llW_eq]; positivity

theorem llT_found {lk : Fin 14 → Option ℕ} (f : Fin 14) : llTarget (llW A11f) lk f 0 = 0 ↔ lk f = none := by
  unfold llTarget
  cases h : lk f with
  | none => simp
  | some v =>
    simp only [Fin.val_zero, true_or, if_true]
    constructor
    · intro h0; have := llW_pos f 0; nlinarith
    · intro h0; exact absurd h0 (by simp)

theorem llT_bit {lk : Fin 14 → Option ℕ} (f : Fin 14) (j : Fin 9) (k : Fin 4) :
    llTarget (llW A11f) lk f ⟨1 + 4 * j.val + k.val, by omega⟩ = 0 ↔ ∀ v, lk f = some v → bcdN v j k = false := by
  unfold llTarget
  have e1 : (1 + 4 * j.val + k.val - 1) / 4 = j.val := by omega
  have e2 : (1 + 4 * j.val + k.val - 1) % 4 = k.val := by omega
  cases h : lk f with
  | none => simp
  | some v =>
    simp only [e1, e2, show (1 + 4 * j.val + k.val) ≠ 0 by omega, false_or, Option.some.injEq, forall_eq']
    by_cases hb : bcdN v j k = true
    · rw [if_pos hb]
      constructor
      · intro h0; have := llW_pos f ⟨1 + 4 * j.val + k.val, by omega⟩; nlinarith
      · intro h0; rw [h0] at hb; exact absurd hb (by simp)
    · rw [if_neg hb]; simp only [true_iff]; simpa using hb

theorem out_val {out : Fin dq → B16} {Z : ℕ → ℤ} (hout : IntRowE out (fun c => outZ Z c.val) s12) {c : ℕ} (hc : c < 2560)
    (hca : c ∉ anc) (hp : c ∉ Q4.colPoolA) : at' out c = (outZ Z c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  rw [show at' out c = (out ⟨c, hc⟩).val by unfold at'; rw [dif_pos hc], hout.at_code ⟨c, hc⟩ hca, s12_zero hp]
  simp

/-- the output at a column of the interface or HASNAME -/
theorem out_bin {out : Fin dq → B16} {Z : ℕ → ℤ} (hout : IntRowE out (fun c => outZ Z c.val) s12) {c : ℕ}
    (hc : c ∈ binCols) : at' out c = (outZ Z c : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
  obtain ⟨b1, -, -, b4⟩ := bin_facts hc
  exact out_val hout (bin_lt hc) b4 b1

theorem code_cv {v : ℤ} (h : v = 0 ∨ v = 1) : (v : ℝ) * (2:ℝ) ^ (-14:ℤ) = cv (decide (v = 1)) := by
  rcases h with h | h <;> rw [h] <;> simp [cv]

/-! ## 3. The count of the wf pair, slot by slot -/

theorem sum_map_sub' (l : List ℕ) (f g : ℕ → ℤ) : (l.map (fun i => f i - g i)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_mul' (l : List ℕ) (a : ℤ) (f : ℕ → ℤ) : (l.map (fun i => a * f i)).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem wfC_split (Z : ℕ → ℤ) : wfC Z = 16 * Z Q4.colWF - Z (Q4.colName.getD 0 0) +
    ((List.range 13).map (fun i => Z (Q4.colHasName.getD (i + 1) 0) - Z (Q4.colName.getD (i + 1) 0))).sum := by
  have h14 : (List.range 14).map (fun s => Z (Q4.colName.getD s 0)) =
      Z (Q4.colName.getD 0 0) :: (List.range 13).map (fun i => Z (Q4.colName.getD (i + 1) 0)) := by
    rw [show (14 : ℕ) = 13 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  unfold wfC wfTerms
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e1 : ((List.range 14).map ((fun p : ℕ × ℤ => p.2 * Z p.1) ∘ fun s => (Q4.colName.getD s 0, (-1 : ℤ)))) =
      (List.range 14).map (fun s => -1 * Z (Q4.colName.getD s 0)) := rfl
  have e2 : ((List.range 13).map ((fun p : ℕ × ℤ => p.2 * Z p.1) ∘ fun i => (Q4.colHasName.getD (i + 1) 0, (1 : ℤ)))) =
      (List.range 13).map (fun i => 1 * Z (Q4.colHasName.getD (i + 1) 0)) := rfl
  rw [e1, e2, sum_map_mul', sum_map_mul', h14, List.sum_cons, sum_map_sub']
  show 16 * Z Q4.colWF + (-1 * (Z (Q4.colName.getD 0 0) + _) + 1 * _) = _
  ring

/-! ## 4. The lookup results in the integer row -/

theorem z_ll_found {y0 z0 : Fin dq → B16} {lk : Fin 14 → Option ℕ} (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
    (f : Fin 14) : zOf z0 (cLL f 0) = if lk f = none then 0 else 127 := by
  rw [z_ll h11]
  by_cases h : lk f = none
  · rw [if_pos ((llT_found f).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((llT_found f).mp h')), if_neg h]

theorem z_ll_bit {y0 z0 : Fin dq → B16} {lk : Fin 14 → Option ℕ} (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
    (f : Fin 14) (j : Fin 9) (k : Fin 4) :
    zOf z0 (cLL f ⟨1 + 4 * j.val + k.val, by omega⟩) = if (∀ v, lk f = some v → bcdN v j k = false) then 0 else 127 := by
  rw [z_ll h11]
  by_cases h : ∀ v, lk f = some v → bcdN v j k = false
  · rw [if_pos ((llT_bit f j k).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((llT_bit f j k).mp h')), if_neg h]

/-- the found flag's column is the destination of the conversion of LL_temp[f][0] -/
theorem found_conv (f : Fin 14) : ∃ e ∈ convU, e.2.1 = cLL f 0 ∧ e.2.2 = cFound f := by
  obtain ⟨e, he, h1, h2⟩ := conv_at f 0
  exact ⟨e, he, h1, by rw [h2]; rfl⟩

/-- the value bit's column is the destination of the conversion of LL_temp[f][1 + 4 j + k] -/
theorem bit_conv (f : Fin 14) (j : Fin 9) (k : Fin 4) :
    ∃ e ∈ convU, e.2.1 = cLL f ⟨1 + 4 * j.val + k.val, by omega⟩ ∧ e.2.2 = cBit f j k := by
  obtain ⟨e, he, h1, h2⟩ := conv_at f ⟨1 + 4 * j.val + k.val, by omega⟩
  refine ⟨e, he, h1, ?_⟩
  rw [h2, if_neg (by simp only; omega)]
  unfold cBit
  congr 1; simp only; omega

theorem mem_of_getD {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := getD_mem' h 0

/-- the columns of the interface's fields -/
theorem iface_mem_form (f : Form) : cForm f ∈ ifaceCols := by
  obtain ⟨l1, -⟩ := lens_chk
  have : cForm f ∈ Q4.colForm := by unfold cForm; apply mem_of_getD; rw [l1]; cases f <;> decide
  unfold ifaceCols; simp [this]

theorem iface_mem_name (s : Fin 14) : cName s ∈ ifaceCols := by
  obtain ⟨-, l2, -⟩ := lens_chk
  have : cName s ∈ Q4.colName := by unfold cName; apply mem_of_getD; rw [l2]; exact s.isLt
  unfold ifaceCols; simp [this]

theorem iface_mem_number (s : Fin 14) : cNumber s ∈ ifaceCols := by
  obtain ⟨-, -, l3, -⟩ := lens_chk
  have : cNumber s ∈ Q4.colNumber := by unfold cNumber; apply mem_of_getD; rw [l3]; exact s.isLt
  unfold ifaceCols; simp [this]

theorem iface_mem_found (s : Fin 14) : cFound s ∈ ifaceCols := by
  obtain ⟨-, -, -, l4, -⟩ := lens_chk
  have : cFound s ∈ Q4.colFound := by unfold cFound; apply mem_of_getD; rw [l4]; exact s.isLt
  unfold ifaceCols; simp [this]

theorem iface_mem_minus (s : Fin 14) (hs : 2 ≤ s.val) : cMinus s ∈ ifaceCols := by
  obtain ⟨-, -, -, -, l5, -⟩ := lens_chk
  have : cMinus s ∈ Q4.colMinus.drop 2 := by
    unfold cMinus
    rw [List.mem_drop_iff_getElem]
    refine ⟨s.val - 2, by rw [l5]; omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l5]; exact s.isLt), Option.getD_some]
    congr 1; omega
  unfold ifaceCols; simp [this]

theorem iface_mem_bit (s : Fin 14) (j : Fin 9) (k : Fin 4) : cBit s j k ∈ ifaceCols := by
  obtain ⟨-, -, -, -, -, l6, l7, -⟩ := lens_chk
  have hs : s.val < Q4.colBit.length := by rw [l6]; exact s.isLt
  have hl := getD_mem' hs []
  have hlen := List.all_eq_true.mp l7 _ hl
  simp only [beq_iff_eq] at hlen
  have : cBit s j k ∈ Q4.colBit.flatten := by
    unfold cBit
    apply List.mem_flatten.mpr
    exact ⟨Q4.colBit.getD s.val [], hl, mem_of_getD (by rw [hlen]; omega)⟩
  unfold ifaceCols; simp [this]

theorem iface_mem_v1 (j : Fin 9) (k : Fin 4) : cV1 j k ∈ ifaceCols := by
  obtain ⟨-, -, -, -, -, -, -, l8, -⟩ := lens_chk
  have : cV1 j k ∈ Q4.colV1 := by unfold cV1; apply mem_of_getD; rw [l8]; omega
  unfold ifaceCols; simp [this]

theorem iface_mem_v2 (j : Fin 9) (k : Fin 4) : cV2 j k ∈ ifaceCols := by
  obtain ⟨-, -, -, -, -, -, -, -, l9, -⟩ := lens_chk
  have : cV2 j k ∈ Q4.colV2 := by unfold cV2; apply mem_of_getD; rw [l9]; omega
  unfold ifaceCols; simp [this]

theorem has_bin (s : Fin 14) (hs : 1 ≤ s.val) : cHas s ∈ binCols := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12, -⟩ := lens_chk
  unfold binCols; apply List.mem_append_right
  unfold cHas
  rw [List.mem_drop_iff_getElem]
  refine ⟨s.val - 1, by rw [l12]; omega, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [l12]; exact s.isLt), Option.getD_some]
  congr 1; omega

theorem untouched' {c : ℕ} (h : c ∈ Q4.colForm ∨ c ∈ Q4.colName ∨ c ∈ Q4.colNumber ∨ c ∈ Q4.colV1 ∨ c ∈ Q4.colV2) :
    c ∉ allD := by
  apply untouched
  simp only [List.mem_append]
  tauto

/-! ## 5. The interface after layer 12 on a line the interface holds -/

section held

variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {x0 y0 z0 out : Fin dq → B16}
  (hx : ParseRow (some L) x0) (h10 : Mark10 x0 y0) (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
  (hout : IntRowE out (fun c => outZ (zOf z0) c.val) s12)
include hx h10 h11 hout

theorem held_z_eq {c : ℕ} (hc : c ∈ binCols) {b : Bool} (hv : at' x0 c = cv b) : zOf z0 c = if b then 1 else 0 := by
  obtain ⟨h1, h2⟩ := z_bin hx h10 h11 hc
  rw [hv] at h1
  have hp : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
  cases b <;> rcases h2 with h | h <;> rw [h] at h1 ⊢ <;> simp [cv] at h1 ⊢ <;> linarith

/-- a column that layer 12 does not write keeps its value -/
theorem held_keep {c : ℕ} (hb : c ∈ binCols) (hD : c ∉ allD) : at' out c = at' x0 c := by
  rw [out_bin hout hb, outZ_other _ hD, (z_bin hx h10 h11 hb).1]

theorem held_codes (hlk : ∀ s, (match lineSlot L s with | some (.name _) => True | _ => lk s = none)) :
    IfaceCodes L lk out := by
  have hc0 := hx.codes
  obtain ⟨hic, hhas⟩ := hc0
  have hwfb : Q4.colWF ∈ binCols := iface_bin (by unfold ifaceCols; simp)
  refine ⟨?_, fun f => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s hs => ?_, fun s j k => ?_, fun j k => ?_,
    fun j k => ?_⟩
  · -- wf: the count is 15
    have hz1 : zOf z0 Q4.colWF = 1 := by
      have := held_z_eq hx h10 h11 hout hwfb (b := true) hic.wf; simpa using this
    have hn0 : zOf z0 (cName 0) = 1 := by
      have := held_z_eq hx h10 h11 hout (iface_bin (iface_mem_name 0)) (hic.name 0)
      simpa [lineSlot] using this
    have hC : wfC (zOf z0) = 15 := by
      rw [wfC_split]
      have hsum : ((List.range 13).map (fun i => zOf z0 (Q4.colHasName.getD (i + 1) 0) -
          zOf z0 (Q4.colName.getD (i + 1) 0))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx'
        rw [List.mem_map] at hx'
        obtain ⟨i, hi, rfl⟩ := hx'
        have hi' := List.mem_range.mp hi
        let s : Fin 14 := ⟨i + 1, by omega⟩
        have ha := held_z_eq hx h10 h11 hout (has_bin s (by show 1 ≤ i + 1; omega)) (hhas s (by show 1 ≤ i + 1; omega))
        have hn := held_z_eq hx h10 h11 hout (iface_bin (iface_mem_name s)) (hic.name s)
        have e1 : Q4.colHasName.getD (i + 1) 0 = cHas s := rfl
        have e2 : Q4.colName.getD (i + 1) 0 = cName s := rfl
        rw [e1, e2, ha, hn]; simp
      rw [hsum, hz1, show Q4.colName.getD 0 0 = cName 0 from rfl, hn0]; norm_num
    show at' out Q4.colWF = cv true
    rw [out_bin hout hwfb, outZ_wf, hC, if_neg (by norm_num), hz1]
    simp [cv]
  · rw [held_keep hx h10 h11 hout (iface_bin (iface_mem_form f)) (untouched' (Or.inl (by
      obtain ⟨l1, -⟩ := lens_chk; unfold cForm; apply mem_of_getD; rw [l1]; cases f <;> decide))), hic.form f]
  · rw [held_keep hx h10 h11 hout (iface_bin (iface_mem_name s)) (untouched' (Or.inr (Or.inl (by
      obtain ⟨-, l2, -⟩ := lens_chk; unfold cName; apply mem_of_getD; rw [l2]; exact s.isLt)))), hic.name s]
  · rw [held_keep hx h10 h11 hout (iface_bin (iface_mem_number s)) (untouched' (Or.inr (Or.inr (Or.inl (by
      obtain ⟨-, -, l3, -⟩ := lens_chk; unfold cNumber; apply mem_of_getD; rw [l3]; exact s.isLt))))), hic.number s]
  · -- found: the look-up
    obtain ⟨e, he, h1, h2⟩ := found_conv s
    have hfb : cFound s ∈ binCols := iface_bin (iface_mem_found s)
    have hz := held_z_eq hx h10 h11 hout hfb (hic.found s)
    rw [out_bin hout hfb, ← h2, outZ_conv _ he, h1, z_ll_found h11, h2, hz]
    have hlks := hlk s
    cases hsl : lineSlot L s with
    | none => rw [hsl] at hlks; simp only at hlks; simp [hlks, hsl, cv]
    | some o =>
      cases o with
      | num n => rw [hsl] at hlks; simp only at hlks; simp [hlks, hsl, cv]
      | name n =>
        cases hl : lk s with
        | none => simp [hsl, cv]
        | some v => simp [hsl, cv]
  · -- minus: HASNAME_s = name_s on a held line, so the minus erasure stays off
    obtain ⟨e, he, he2⟩ := minus_at s hs
    have hmb : cMinus s ∈ binCols := iface_bin (iface_mem_minus s hs)
    have hha := held_z_eq hx h10 h11 hout (has_bin s (by omega)) (hhas s (by omega))
    have hna := held_z_eq hx h10 h11 hout (iface_bin (iface_mem_name s)) (hic.name s)
    have hm2 := (z_bin hx h10 h11 hmb).2
    have e3 : e.2.2.2 = cMinus s := by rw [he2]
    have e1 : e.2.1 = cHas s := by rw [he2]
    have e2 : e.2.2.1 = cName s := by rw [he2]
    rw [out_bin hout hmb, ← e3, outZ_minus _ he, e1, e2, e3, hha, hna, sub_self, zero_add]
    rcases hm2 with h | h
    · rw [if_neg (by rw [h]; norm_num), ← (z_bin hx h10 h11 hmb).1, hic.minus s hs]
    · rw [if_neg (by rw [h]; norm_num), ← (z_bin hx h10 h11 hmb).1, hic.minus s hs]
  · -- the value bits: the look-up's bits on a name slot
    obtain ⟨e, he, h1, h2⟩ := bit_conv s j k
    have hbb : cBit s j k ∈ binCols := iface_bin (iface_mem_bit s j k)
    have hz := held_z_eq hx h10 h11 hout hbb (hic.bit s j k)
    rw [out_bin hout hbb, ← h2, outZ_conv _ he, h1, z_ll_bit h11, h2, hz]
    have hlks := hlk s
    cases hsl : lineSlot L s with
    | none => rw [hsl] at hlks; simp only at hlks; simp [hlks, hsl, cv]
    | some o =>
      cases o with
      | num n => rw [hsl] at hlks; simp only at hlks; simp [hlks, hsl, cv]
      | name n =>
        have hb0 : bcd 0 j k = false := by simp [bcd]
        cases hl : lk s with
        | none => simp [hsl, hb0, cv]
        | some v =>
          have hbv : bcd v j k = bcdN v j.val k.val := rfl
          by_cases hb : bcdN v j.val k.val = true
          · simp [hsl, hb0, hbv, hb, cv]
          · simp [hsl, hb0, hbv, hb, cv]
  · rw [held_keep hx h10 h11 hout (iface_bin (iface_mem_v1 j k)) (untouched' (Or.inr (Or.inr (Or.inr (Or.inl (by
      obtain ⟨-, -, -, -, -, -, -, l8, -⟩ := lens_chk; unfold cV1; apply mem_of_getD; rw [l8]; omega)))))), hic.v1 j k]
  · rw [held_keep hx h10 h11 hout (iface_bin (iface_mem_v2 j k)) (untouched' (Or.inr (Or.inr (Or.inr (Or.inr (by
      obtain ⟨-, -, -, -, -, -, -, -, l9, -⟩ := lens_chk; unfold cV2; apply mem_of_getD; rw [l9]; omega)))))), hic.v2 j k]

end held

/-! ## 6. The interface after layer 12 on a line the interface does not hold -/

section malformed

variable {lk : Fin 14 → Option ℕ} {x0 y0 z0 out : Fin dq → B16}
  (hx : ParseRow none x0) (h10 : Mark10 x0 y0) (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
  (hout : IntRowE out (fun c => outZ (zOf z0) c.val) s12)
include hx h10 h11 hout

theorem z_zero {c : ℕ} (hc : c ∈ binCols) (h0 : at' x0 c = 0) : zOf z0 c = 0 := by
  obtain ⟨h1, h2⟩ := z_bin hx h10 h11 hc
  rw [h0] at h1
  rcases h2 with h | h
  · exact h
  · rw [h] at h1; have : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
    simp at h1; linarith

theorem z_nz {c : ℕ} (hc : c ∈ binCols) (h0 : at' x0 c ≠ 0) : zOf z0 c = 1 := by
  obtain ⟨h1, h2⟩ := z_bin hx h10 h11 hc
  rcases h2 with h | h
  · exfalso; apply h0; rw [h1, h]; simp
  · exact h

/-- the count of the wf pair reaches 16 exactly when the parse's WS stands (WS = 1) on a malformed line -/
theorem mal_wf : outZ (zOf z0) Q4.colWF = 0 := by
  have hmal := hx.codes
  obtain ⟨-, -, l3, l4, l5, l6, l7, l8, l9, -, -, l12, -⟩ := lens_chk
  obtain ⟨-, -, -, -, -, -, -, -, -, l2', -, -, -⟩ := lens_chk
  have hbin : ∀ c ∈ ifaceCols, c ∈ binCols := fun c hc => iface_bin hc
  have hwfb : Q4.colWF ∈ binCols := hbin _ (by unfold ifaceCols; simp)
  have hnameb : ∀ s : Fin 14, cName s ∈ binCols := fun s => iface_bin (iface_mem_name s)
  have hhasb : ∀ s : Fin 14, 1 ≤ s.val → cHas s ∈ binCols := fun s hs => has_bin s hs
  -- each term HASNAME_s - name_s is 0 or 1
  set t : ℕ → ℤ := fun i => zOf z0 (Q4.colHasName.getD (i + 1) 0) - zOf z0 (Q4.colName.getD (i + 1) 0) with ht
  have hterm : ∀ i < 13, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i hi
    let s : Fin 14 := ⟨i + 1, by omega⟩
    have e1 : Q4.colHasName.getD (i + 1) 0 = cHas s := rfl
    have e2 : Q4.colName.getD (i + 1) 0 = cName s := rfl
    simp only [ht, e1, e2]
    have hha := (z_bin hx h10 h11 (hhasb s (by show 1 ≤ i + 1; omega))).2
    have hna := (z_bin hx h10 h11 (hnameb s)).2
    have hnh := hmal.nameHas s (by show 1 ≤ i + 1; omega)
    rcases hna with hn | hn
    · rcases hha with ha | ha <;> rw [hn, ha] <;> norm_num
    · have : at' x0 (cName s) ≠ 0 := by
        intro h0; have := z_zero hx h10 h11 hout (hnameb s) h0; rw [this] at hn; exact absurd hn (by norm_num)
      have ha := z_nz hx h10 h11 hout (hhasb s (by show 1 ≤ i + 1; omega)) (hnh this)
      rw [hn, ha]; norm_num
  have hsum_nn : ∀ x ∈ (List.range 13).map t, 0 ≤ x := by
    intro x hx'; rw [List.mem_map] at hx'; obtain ⟨i, hi, rfl⟩ := hx'; exact (hterm i (List.mem_range.mp hi)).1
  have hsum_le : ((List.range 13).map t).sum ≤ 13 := by
    have := List.sum_le_card_nsmul ((List.range 13).map t) 1 (fun x hx' => by
      rw [List.mem_map] at hx'; obtain ⟨i, hi, rfl⟩ := hx'; exact (hterm i (List.mem_range.mp hi)).2)
    rw [List.length_map, List.length_range] at this
    simpa using this
  have hsum_ge : 0 ≤ ((List.range 13).map t).sum := List.sum_nonneg hsum_nn
  have hC := wfC_split (zOf z0)
  rw [show (fun i => zOf z0 (Q4.colHasName.getD (i + 1) 0) - zOf z0 (Q4.colName.getD (i + 1) 0)) = t from rfl] at hC
  have hws := (z_bin hx h10 h11 hwfb).2
  have hn0 := (z_bin hx h10 h11 (hnameb 0)).2
  have e0 : Q4.colName.getD 0 0 = cName 0 := rfl
  rw [e0] at hC
  rw [outZ_wf]
  rcases hws with hw | hw
  · -- WS = 0: the count stays below 16
    rw [if_neg (by rw [hC, hw]; rcases hn0 with h | h <;> rw [h] <;> omega), hw]
  · -- WS = 1: the parse's malformed state makes the count 16 or more
    have h16 : 16 ≤ wfC (zOf z0) := by
      rw [hC, hw]
      rcases hmal.wf with h | h | ⟨s, hs1, hs2, hs3⟩
      · exfalso; have := z_zero hx h10 h11 hout hwfb (by rw [show Q4.colWF = cWF from rfl]; exact h); rw [this] at hw
        exact absurd hw (by norm_num)
      · rw [z_zero hx h10 h11 hout (hnameb 0) h]; omega
      · have ha := z_nz hx h10 h11 hout (hhasb s hs1) hs2
        have hn := z_zero hx h10 h11 hout (hnameb s) hs3
        have hts : t (s.val - 1) = 1 := by
          simp only [ht]
          have e1 : Q4.colHasName.getD (s.val - 1 + 1) 0 = cHas s := by unfold cHas; congr 1; omega
          have e2 : Q4.colName.getD (s.val - 1 + 1) 0 = cName s := by unfold cName; congr 1; omega
          rw [e1, e2, ha, hn]; norm_num
        have hmem : t (s.val - 1) ∈ (List.range 13).map t := List.mem_map_of_mem (List.mem_range.mpr (by omega))
        have hle := List.single_le_sum hsum_nn _ hmem
        rw [hts] at hle
        rcases hn0 with h | h <;> rw [h] <;> omega
    rw [if_pos h16, hw]; norm_num

theorem mal_codes (hname : ∀ f, at' x0 (cName f) = 0 → lk f = none) : MalformedCodes out := by
  have hmal := hx.codes
  obtain ⟨-, -, -, l4, -, l6, l7, -, -, -, -, -, -⟩ := lens_chk
  obtain ⟨-, l2', -, -, -, -, -, -, -, -, -, -, -⟩ := lens_chk
  have hwfb : Q4.colWF ∈ binCols := iface_bin (by unfold ifaceCols; simp)
  refine ⟨?_, fun c hc => ?_⟩
  · rw [show cWF = Q4.colWF from rfl, out_bin hout hwfb, mal_wf hx h10 h11 hout]; simp
  · have hb := iface_bin hc
    rw [out_bin hout hb]
    have hz := (z_bin hx h10 h11 hb).2
    -- the new entry is 0 or 1
    suffices h01 : outZ (zOf z0) c = 0 ∨ outZ (zOf z0) c = 1 by
      rcases h01 with h | h <;> rw [h] <;> simp [cv]
    by_cases hD : c ∈ allD
    · unfold allD at hD
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hD
      rcases hD with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | rfl
      · -- a conversion's destination: the found flag or a value bit of slot f
        obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he
        have hB := sc_conv
        have hlen := sc_lens.1
        rw [hlen] at hi
        let f : Fin 14 := ⟨i / 37, by omega⟩
        let k : Fin 37 := ⟨i % 37, by omega⟩
        have h3 := List.all_eq_true.mp (List.all_eq_true.mp hB f.val (List.mem_range.mpr f.isLt)) k.val
          (List.mem_range.mpr k.isLt)
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        have hge : convU.getD (37 * f.val + k.val) (0, 0, 0) = e := by
          rw [show 37 * f.val + k.val = i by simp only [f, k]; omega, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlen]; exact hi), Option.getD_some, hei]
        rw [hge] at h3
        obtain ⟨h1, h2⟩ := h3
        have h1' : e.2.1 = cLL f k := h1
        have he' := he
        rw [outZ_conv _ he', h1']
        by_cases hk : k.val = 0
        · -- the found flag: 0 after the parse
          have hk0 : k = 0 := Fin.ext hk
          rw [if_pos hk] at h2
          have hf0 : zOf z0 e.2.2 = 0 := by
            rw [h2]
            exact z_zero hx h10 h11 hout (by rw [← h2]; exact hb) (by rw [show Q4.colFound.getD f.val 0 = cFound f from rfl]; exact hmal.found f)
          rw [hf0]; split_ifs <;> simp
        · -- a value bit: 0 after the parse on a slot with a name; no look-up on a slot without one
          rw [if_neg hk] at h2
          let j : Fin 9 := ⟨(k.val - 1) / 4, by omega⟩
          let kk : Fin 4 := ⟨(k.val - 1) % 4, by omega⟩
          have hcb : e.2.2 = cBit f j kk := by rw [h2]; unfold cBit; congr 1; simp only [j, kk]; omega
          by_cases hn : at' x0 (cName f) = 0
          · have hnone := hname f hn
            have hll : zOf z0 (cLL f k) = 0 := by
              rw [z_ll h11]; unfold llTarget; rw [hnone]; simp
            rw [hll, if_neg (by norm_num)]; exact hz
          · have hb0 : zOf z0 e.2.2 = 0 := by
              rw [hcb]; exact z_zero hx h10 h11 hout (by rw [← hcb]; exact hb) (hmal.nameBits f j kk hn)
            rw [hb0]; split_ifs <;> simp
      · -- an erased column
        left; exact outZ_erase _ (List.mem_map_of_mem he)
      · -- a minus flag
        rw [outZ_minus _ he]; split_ifs
        · left; rfl
        · exact hz
      · left; exact mal_wf hx h10 h11 hout
    · rw [outZ_other _ hD]; exact hz

end malformed

/-! ## 7. The row of a MARK after layer 12 -/

theorem normRest_eq (r : Fin dq → B16) : normRest r = restSq r := rfl

theorem anchors_lt : Q4.anchors.all (fun c => decide (c < 2560)) = true := by decide

theorem zOf_of_zero {z0 : Fin dq → B16} {c : ℕ} (hlt : c < 2560) (h : (z0 ⟨c, hlt⟩).val = 0) : zOf z0 c = 0 := by
  unfold zOf; rw [dif_pos hlt]; unfold codeOf; rw [h]
  have hp : (0:ℝ) < (2:ℝ) ^ (-14:ℤ) := by positivity
  by_cases hc : c ∈ Q4.colPoolA
  · rw [if_pos hc, if_pos rfl]
  · rw [if_neg hc, if_neg (ne_of_lt hp), if_neg (by intro h'; linarith)]

/-- what is known of the look-ups at a MARK: for a held line, the look-ups lk' of the interface are lk, none on a slot without a
name, each below 10^9; for any other line, lk is none on a slot whose name flag is 0, and lk' is none everywhere -/
abbrev LkOK (pl : Option (Line Nm)) (lk lk' : Fin 14 → Option ℕ) (x0 : Fin dq → B16) : Prop :=
  match pl with
  | some L => lk' = lk ∧ (∀ s, (match lineSlot L s with | some (.name _) => True | _ => lk s = none)) ∧
      ∀ s v, lk s = some v → v < 10 ^ 9
  | none => (∀ f, at' x0 (cName f) = 0 → lk f = none) ∧ ∀ s, lk' s = none

/-- **the row of a MARK after layer 12 is the LookRow of its line** -/
theorem look_row {pl : Option (Line Nm)} {lk lk' : Fin 14 → Option ℕ} {x0 y0 z0 out : Fin dq → B16}
    (hx : ParseRow pl x0) (h10 : Mark10 x0 y0) (h11 : Mark11 y0 z0 (llTarget (llW A11f) lk))
    (hlk : LkOK pl lk lk' x0)
    (hin : InOK (zOf z0)) (hout : IntRowE out (fun c => outZ (zOf z0) c.val) s12) : LookRow pl lk' out := by
  have hG : Q4.vetoSupport.all (fun c => decide (c < 2560)) = true := by
    have h := sc_lt; simp only [Bool.and_eq_true] at h; exact h.1
  have hI := sc_arith
  refine ⟨hout.fin, fun a ha => ?_, ?_, ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
  · have hlt : a < 2560 := of_decide_eq_true (List.all_eq_true.mp anchors_lt a ha)
    rw [show at' out a = (out ⟨a, hlt⟩).val by unfold at'; rw [dif_pos hlt]]
    exact hout.at_anc ⟨a, hlt⟩ (by rw [anc_eq]; exact ha)
  · cases pl with
    | some L => obtain ⟨rfl, h1, -⟩ := hlk; exact held_codes hx h10 h11 hout h1
    | none => exact mal_codes hx h10 h11 hout hlk.1
  · cases pl with
    | some L => obtain ⟨rfl, -, h2⟩ := hlk; exact h2
    | none => intro s v hs; rw [hlk.2 s] at hs; exact absurd hs (by simp)
  · -- the veto's support: 0
    have hlt : c < 2560 := of_decide_eq_true (List.all_eq_true.mp hG c hc)
    obtain ⟨v1, v2⟩ := veto_facts hc
    rw [out_val hout hlt v2 v1, regime_veto hin c ((veto_iff hlt).mpr hc)]; simp
  · -- the arithmetic's columns: erased, or 0 after the parse and untouched
    have ha := List.all_eq_true.mp hI c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with hp | ⟨⟨hD, hlt⟩, hrest⟩
    · have hp' := mem_of_mask hp
      obtain ⟨hlt, hca, -, -, -⟩ := pool_facts hp'
      rw [show at' out c = (out ⟨c, hlt⟩).val by unfold at'; rw [dif_pos hlt], hout.at_code ⟨c, hlt⟩ hca]
      simp only
      rw [outZ_erase _ (pool_erased' hp')]; simp
    · have hD' := not_mem_of_mask hD
      have hp : c ∉ Q4.colPoolA := by
        intro hm
        exact hD' (by unfold allD; simp only [List.mem_append]; left; left; right; exact pool_erased' hm)
      -- the value after layer 11 is 0
      have hz0 : (z0 ⟨c, hlt⟩).val = 0 := by
        rw [h11.keep ⟨c, hlt⟩ hp]
        rcases hrest with (hcp | hpay) | ⟨⟨hna, hni⟩, hnp⟩
        · exact h10.erased ⟨c, hlt⟩ (Or.inl (mem_of_mask hcp))
        · exact h10.erased ⟨c, hlt⟩ (Or.inr (mem_of_mask hpay))
        · have hna' := not_mem_of_mask hna
          have hni' := not_mem_of_mask hni
          have hnp' := not_mem_of_mask hnp
          by_cases hcp : c ∈ Q4.colCopy ∨ c ∈ payloadCols
          · exact h10.erased ⟨c, hlt⟩ hcp
          · push Not at hcp
            rw [h10.keep ⟨c, hlt⟩ hcp.1 hcp.2]
            exact hx.rest ⟨c, hlt⟩ hna' hni' hnp'
      have hca : c ∉ anc := by
        intro hm
        obtain ⟨a1, a2, a3⟩ := anc_facts hm
        rcases hrest with (hcp | hpay) | ⟨⟨hna, -⟩, -⟩
        · exact a1 (mem_of_mask hcp)
        · exact a2 (mem_of_mask hpay)
        · exact not_mem_of_mask hna (by rw [← anc_eq]; exact hm)
      rw [out_val hout hlt hca hp, outZ_other _ hD', zOf_of_zero hlt hz0]; simp
  · rw [normRest_eq]; exact hout.budget

end TM.Look.P12
