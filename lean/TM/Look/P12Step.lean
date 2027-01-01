/-
TM.Look.P12Step: the regime of the integer model of layer 12 at a MARK (TM.Look.MarkE2.RegimeE with the shifts s12), for every
integer row Z that meets the input conditions `InOK` (LL_temp 0 or 127; the interface and HASNAME 0 or 1; every other code -1,
0 or 1; 0 on the veto's support), with the new row `outZ Z`:
* an erased column (LL_temp, a slot code, HASNAME) becomes 0;
* minus_s (s = 2..13) becomes 0 when HASNAME_s - name_s + minus_s = 2 (a slot whose non-skeleton token is no name), else stays;
* the found flag and the value bits of slot f gain 1 where LL_temp[f] holds 127;
* wf loses 1 when the count 16 wf - name_0 + sum_s (HASNAME_s - name_s) is at least 16 (the clipped pair);
* every other column stays.
The unit tables and their ties to the block data are TM.Look.P12Data and the checks TM.Look.P12ChkA-E.
-/
import TM.Look.P12ChkB
import TM.Look.P12ChkC
import TM.Look.P12ChkD
import TM.Look.P12ChkE

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Look.P12

open Cert TM.Parse

local notation "B12" => TM.Look.Data.L12.B

/-! ## 1. The input conditions and the new row -/

/-- the columns whose codes are 0 or 1 at layer 12's input: the interface and HASNAME -/
def binCols : List ℕ := ifaceCols ++ Q4.colHasName.drop 1

/-- the erased columns -/
def eraseCols : List ℕ := eraseU.map (·.2)

/-- **the input conditions** of layer 12 at a MARK in integer form (shifts s12) -/
structure InOK (Z : ℕ → ℤ) : Prop where
  wide : ∀ c, 2560 ≤ c → Z c = 0
  ll : ∀ c ∈ Q4.colPoolA, Z c = 0 ∨ Z c = 127
  small : ∀ c, c ∉ Q4.colPoolA → Z c = -1 ∨ Z c = 0 ∨ Z c = 1
  bin : ∀ c ∈ binCols, Z c = 0 ∨ Z c = 1
  veto : ∀ c, fld Models.Qwen3_4B.vq c % 32768 ≠ 0 → Z c = 0

/-! ## 3. Facts from the checks -/

theorem not_mem_of_contains_false {l : List ℕ} {c : ℕ} (h : l.contains c = false) : c ∉ l := by
  intro hm; rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h

theorem conv_facts {e : ℕ × ℕ × ℕ} (he : e ∈ convU) :
    restOf TM.Look.Data.L12.B.g e.1 = some [(1, 49598), (e.2.1, wbits e.2.1)] ∧ restOf TM.Look.Data.L12.B.u e.1 = some [(1, 14848)] ∧
    restOf TM.Look.Data.L12.B.dn e.2.2 = some [(e.1, 14464)] ∧ (s12 e.2.1 = 44 ∨ s12 e.2.1 = 45) ∧ s12 e.2.2 = 0 ∧
    e.2.1 ∉ anc ∧ e.2.2 ∉ anc := by
  have h := List.all_eq_true.mp conv_chk e he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, not_mem_of_contains_false h6, not_mem_of_contains_false h7⟩

theorem erase_facts {e : ℕ × ℕ} (he : e ∈ eraseU) :
    restOf TM.Look.Data.L12.B.g e.1 = some [(1, 16640)] ∧ restOf TM.Look.Data.L12.B.u e.1 = some [(e.2, 14848)] ∧
    restOf TM.Look.Data.L12.B.dn e.2 = some [(e.1, 49024)] ∧ e.2 ∉ anc := by
  have h := List.all_eq_true.mp erase_chk e he
  unfold eraseOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, not_mem_of_contains_false h4⟩

theorem minus_facts {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ minusU) :
    (∃ l, restOf TM.Look.Data.L12.B.g e.1 = some l ∧ l.Perm [(1, 49600), (e.2.1, 18560), (e.2.2.1, 51328), (e.2.2.2, 18560)]) ∧
    restOf TM.Look.Data.L12.B.u e.1 = some [(e.2.2.2, 14848)] ∧ restOf TM.Look.Data.L12.B.dn e.2.2.2 = some [(e.1, 49024)] ∧
    s12 e.2.1 = 0 ∧ s12 e.2.2.1 = 0 ∧ s12 e.2.2.2 = 0 ∧ e.2.1 ∉ anc ∧ e.2.2.1 ∉ anc ∧ e.2.2.2 ∉ anc := by
  have h := List.all_eq_true.mp minus_chk e he
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨?_, h2, h3, h4, h5, h6, not_mem_of_contains_false h7, not_mem_of_contains_false h8, not_mem_of_contains_false h9⟩
  cases hg : restOf TM.Look.Data.L12.B.g e.1 with
  | none => rw [hg] at h1; exact absurd h1 (by simp)
  | some l =>
    rw [hg] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact ⟨l, rfl, List.isPerm_iff.mp h1⟩

theorem wf_facts : restOf TM.Look.Data.L12.B.g 518 = some wfRowA ∧ restOf TM.Look.Data.L12.B.g 519 = some wfRowB ∧
    restOf TM.Look.Data.L12.B.u 518 = some [(1, 14848)] ∧ restOf TM.Look.Data.L12.B.u 519 = some [(1, 14848)] ∧
    restOf TM.Look.Data.L12.B.dn 1559 = some [(518, 47104), (519, 14336)] := by
  have h := wf_chk
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem gate_cover' {j : ℕ} {rest : List (ℕ × ℕ)} (h : restOf TM.Look.Data.L12.B.g j = some rest) : j ∈ allU := by
  unfold restOf at h
  cases hf : TM.Look.Data.L12.B.g.find? (fun r => r.i == j) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some r =>
    have hr := List.all_eq_true.mp gate_cover r (List.mem_of_find?_eq_some hf)
    have hi : r.i = j := by simpa using List.find?_some hf
    rw [← hi]; exact List.contains_iff_mem.mp hr

theorem dn_cover' {c : ℕ} {rest : List (ℕ × ℕ)} (h : restOf TM.Look.Data.L12.B.dn c = some rest) : c ∈ allD := by
  unfold restOf at h
  cases hf : TM.Look.Data.L12.B.dn.find? (fun r => r.i == c) with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some r =>
    have hr := List.all_eq_true.mp dn_cover r (List.mem_of_find?_eq_some hf)
    have hi : r.i = c := by simpa using List.find?_some hf
    rw [← hi]; exact List.contains_iff_mem.mp hr

/-! ## 4. The gates -/

theorem gateZE_nil (s : ℕ → ℕ) (Z : ℕ → ℤ) : gateZE s [] Z = 0 := rfl

theorem gateZE_cons (s : ℕ → ℕ) (e : ℕ × ℕ) (rest : List (ℕ × ℕ)) (Z : ℕ → ℤ) :
    gateZE s (e :: rest) Z = coefAtE s e.1 e.2 * (if e.1 ∈ anc then 1 else Z e.1) + gateZE s rest Z := by
  simp [gateZE]

theorem gateZE_perm {s : ℕ → ℕ} {l l' : List (ℕ × ℕ)} (h : l.Perm l') (Z : ℕ → ℤ) : gateZE s l Z = gateZE s l' Z := by
  unfold gateZE; exact (h.map _).sum_eq

theorem one_anc : (1 : ℕ) ∈ anc := by decide

theorem coef_conv_anc : coefAtE s12 1 49598 = -380 := by decide
theorem coef_erase : coefAtE s12 1 16640 = 128 := by decide
theorem coef_minus_anc : coefAtE s12 1 49600 = -384 := by decide

theorem coef_w {c : ℕ} (hc : c ∉ anc) (hs : s12 c = 44 ∨ s12 c = 45) : coefAtE s12 c (wbits c) = 4 := by
  unfold coefAtE wbits
  rw [if_neg hc]
  rcases hs with h | h <;> rw [h] <;> decide

theorem coef_pos18 {c : ℕ} (hc : c ∉ anc) (hs : s12 c = 0) : coefAtE s12 c 18560 = 256 := by
  unfold coefAtE; rw [if_neg hc, hs]; decide

theorem coef_neg18 {c : ℕ} (hc : c ∉ anc) (hs : s12 c = 0) : coefAtE s12 c 51328 = -256 := by
  unfold coefAtE; rw [if_neg hc, hs]; decide

theorem gate_conv {j ll : ℕ} (Z : ℕ → ℤ) (hg : restOf TM.Look.Data.L12.B.g j = some [(1, 49598), (ll, wbits ll)]) (hll : ll ∉ anc)
    (hs : s12 ll = 44 ∨ s12 ll = 45) : gateIE s12 B12 Z j = -380 + 4 * Z ll := by
  unfold gateIE
  rw [hg]
  simp only [gateZE_cons, gateZE_nil, coef_conv_anc, coef_w hll hs]
  rw [if_pos one_anc, if_neg hll]
  ring

theorem gate_erase {j : ℕ} (Z : ℕ → ℤ) (hg : restOf TM.Look.Data.L12.B.g j = some [(1, 16640)]) : gateIE s12 B12 Z j = 128 := by
  unfold gateIE
  rw [hg]
  simp only [gateZE_cons, gateZE_nil, coef_erase]
  rw [if_pos one_anc]
  ring

theorem gate_minus {j h nm mi : ℕ} (Z : ℕ → ℤ) {l : List (ℕ × ℕ)} (hg : restOf TM.Look.Data.L12.B.g j = some l)
    (hp : l.Perm [(1, 49600), (h, 18560), (nm, 51328), (mi, 18560)]) (hh : h ∉ anc) (hn : nm ∉ anc) (hm : mi ∉ anc)
    (sh : s12 h = 0) (sn : s12 nm = 0) (sm : s12 mi = 0) :
    gateIE s12 B12 Z j = -384 + 256 * (Z h - Z nm + Z mi) := by
  unfold gateIE
  rw [hg]
  show gateZE s12 l Z = _
  rw [gateZE_perm hp]
  simp only [gateZE_cons, gateZE_nil, coef_minus_anc, coef_pos18 hh sh, coef_neg18 hn sn, coef_pos18 hm sm]
  rw [if_pos one_anc, if_neg hh, if_neg hn, if_neg hm]
  ring

/-! ## 5. The wf pair -/

/-- the wf pair's gate entries off the anchors, in the interface's terms (column, coefficient / 512) -/
def wfTerms : List (ℕ × ℤ) := (Q4.colWF, 16) :: (((List.range 14).map fun s => (Q4.colName.getD s 0, -1)) ++
  ((List.range 13).map fun i => (Q4.colHasName.getD (i + 1) 0, 1)))

/-- **the count of the wf pair**: 16 wf - the 14 name flags + the 13 HASNAME flags -/
def wfC (Z : ℕ → ℤ) : ℤ := (wfTerms.map fun p => p.2 * Z p.1).sum

theorem wfA_perm : (wfRowA.map (fun e => (e.1, coefAtE s12 e.1 e.2))).isPerm
    ((1, -7808) :: wfTerms.map (fun p => (p.1, 512 * p.2))) = true := by decide +kernel

theorem wfB_perm : (wfRowB.map (fun e => (e.1, coefAtE s12 e.1 e.2))).isPerm
    ((1, -8064) :: wfTerms.map (fun p => (p.1, 512 * p.2))) = true := by decide +kernel

theorem wfTerms_off : wfTerms.all (fun p => !anc.contains p.1) = true := by decide +kernel

theorem gateZE_of_coefs (s : ℕ → ℕ) (rest : List (ℕ × ℕ)) (Z : ℕ → ℤ) :
    gateZE s rest Z = ((rest.map (fun e => (e.1, coefAtE s e.1 e.2))).map
      fun p => p.2 * (if p.1 ∈ anc then 1 else Z p.1)).sum := by
  unfold gateZE; rw [List.map_map]; rfl

theorem wf_gate_sum (Z : ℕ → ℤ) (a : ℤ) :
    (((1, a) :: wfTerms.map (fun p => (p.1, 512 * p.2))).map fun p => p.2 * (if p.1 ∈ anc then 1 else Z p.1)).sum =
      a + 512 * wfC Z := by
  rw [List.map_cons, List.sum_cons, if_pos one_anc, mul_one, List.map_map]
  congr 1
  unfold wfC
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hoff := List.all_eq_true.mp wfTerms_off p hp
  simp only [Bool.not_eq_true'] at hoff
  simp only [Function.comp, if_neg (not_mem_of_contains_false hoff)]
  ring

theorem gate_wfA (Z : ℕ → ℤ) : gateIE s12 B12 Z 518 = -7808 + 512 * wfC Z := by
  unfold gateIE
  rw [wf_facts.1]
  show gateZE s12 wfRowA Z = _
  rw [gateZE_of_coefs, ((List.isPerm_iff.mp wfA_perm).map _).sum_eq, wf_gate_sum]

theorem gate_wfB (Z : ℕ → ℤ) : gateIE s12 B12 Z 519 = -8064 + 512 * wfC Z := by
  unfold gateIE
  rw [wf_facts.2.1]
  show gateZE s12 wfRowB Z = _
  rw [gateZE_of_coefs, ((List.isPerm_iff.mp wfB_perm).map _).sum_eq, wf_gate_sum]

/-- every flag the count reads is 0 or 1 -/
theorem wfTerms_bin : wfTerms.all (fun p => binCols.contains p.1 && (p.2 == 16 || p.2 == -1 || p.2 == 1)) = true := by
  decide +kernel

theorem sum_bounds (l : List ℤ) (h : ∀ x ∈ l, -1 ≤ x ∧ x ≤ 1) : -(l.length : ℤ) ≤ l.sum ∧ l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith [ha.1, ha.2, hl.1, hl.2]

theorem wfC_bounds {Z : ℕ → ℤ} (hZ : InOK Z) : -27 ≤ wfC Z ∧ wfC Z ≤ 43 := by
  have hb : ∀ p ∈ wfTerms, (Z p.1 = 0 ∨ Z p.1 = 1) ∧ (p.2 = 16 ∨ p.2 = -1 ∨ p.2 = 1) := by
    intro p hp
    have h := List.all_eq_true.mp wfTerms_bin p hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨hZ.bin p.1 (List.contains_iff_mem.mp h.1), by rcases h.2 with (h | h) | h <;> simp [h]⟩
  unfold wfC wfTerms
  rw [List.map_cons, List.sum_cons]
  have h0 := hb (Q4.colWF, 16) (List.mem_cons_self ..)
  have hrest : ∀ x ∈ ((((List.range 14).map fun s => (Q4.colName.getD s 0, (-1 : ℤ))) ++
      ((List.range 13).map fun i => (Q4.colHasName.getD (i + 1) 0, (1 : ℤ)))).map fun p => p.2 * Z p.1), -1 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have h1 := hb p (List.mem_cons_of_mem _ hp)
    have h2 : p.2 = -1 ∨ p.2 = 1 := by
      rcases List.mem_append.mp hp with hp | hp <;> (rw [List.mem_map] at hp; obtain ⟨i, -, rfl⟩ := hp; simp)
    rcases h1.1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
  have hlen : ((((List.range 14).map fun s => (Q4.colName.getD s 0, (-1 : ℤ))) ++
      ((List.range 13).map fun i => (Q4.colHasName.getD (i + 1) 0, (1 : ℤ)))).map fun p => p.2 * Z p.1).length = 27 := by
    simp
  have hs := sum_bounds _ hrest
  rw [hlen] at hs
  simp only at h0
  rcases h0.1 with h | h <;> rw [h] <;> constructor <;> push_cast at hs <;> linarith [hs.1, hs.2]

/-- **the new row** of layer 12 at a MARK -/
def outZ (Z : ℕ → ℤ) (c : ℕ) : ℤ :=
  if eraseCols.contains c then 0
  else match minusU.find? (fun e => e.2.2.2 == c) with
  | some e => if Z e.2.1 - Z e.2.2.1 + Z c = 2 then 0 else Z c
  | none => match convU.find? (fun e => e.2.2 == c) with
    | some e => if Z e.2.1 = 127 then Z c + 1 else Z c
    | none => if c = Q4.colWF then (if 16 ≤ wfC Z then Z c - 1 else Z c) else Z c

/-! ## 6. The hidden values -/

theorem xhat_one (Z : ℕ → ℤ) : xhatQE s12 Z 1 = 16 := by unfold xhatQE; rw [if_pos one_anc]

theorem hid_and {j : ℕ} (Z : ℕ → ℤ) (hu : restOf TM.Look.Data.L12.B.u j = some [(1, 14848)]) :
    hidIE s12 B12 Z j = if 128 ≤ gateIE s12 B12 Z j then (gateIE s12 B12 Z j : ℚ) / 128 else 0 := by
  simp only [hidIE, hu, valQ_14848, xhat_one]
  split_ifs <;> ring

theorem hid_copy {j c : ℕ} (Z : ℕ → ℤ) (hu : restOf TM.Look.Data.L12.B.u j = some [(c, 14848)]) (hc : c ∉ anc) :
    hidIE s12 B12 Z j = if 128 ≤ gateIE s12 B12 Z j then
      (gateIE s12 B12 Z j : ℚ) * ((Z c : ℚ) / (2097152 * 2 ^ s12 c)) else 0 := by
  simp only [hidIE, hu, valQ_14848, xhatQE, if_neg hc]
  split_ifs <;> ring

theorem valQ_m1 : valQ 49024 = -1 := by unfold valQ; rw [show ivb 49024 = -2 ^ 133 by decide]; push_cast; ring
theorem valQ_m14 : valQ 14464 = 1 / 16384 := by unfold valQ; rw [show ivb 14464 = 2 ^ 119 by decide]; push_cast; ring
theorem valQ_wfa : valQ 47104 = -1 / 32768 := by unfold valQ; rw [show ivb 47104 = -2 ^ 118 by decide]; push_cast; ring
theorem valQ_wfb : valQ 14336 = 1 / 32768 := by unfold valQ; rw [show ivb 14336 = 2 ^ 118 by decide]; push_cast; ring

theorem out_single {c j b : ℕ} (Z : ℕ → ℤ) (hd : restOf TM.Look.Data.L12.B.dn c = some [(j, b)]) :
    outIE s12 B12 Z c = valQ b * hidIE s12 B12 Z j := by
  simp [outIE, hd]

theorem out_wf (Z : ℕ → ℤ) :
    outIE s12 B12 Z 1559 = valQ 47104 * hidIE s12 B12 Z 518 + valQ 14336 * hidIE s12 B12 Z 519 := by
  simp [outIE, wf_facts.2.2.2.2]

/-! ## 7. The new row, column by column -/

theorem find_some_of_mem {α : Type} {p : α → Bool} {l : List α} {e : α} (he : e ∈ l) (hp : p e = true) :
    ∃ e', l.find? p = some e' := by
  cases h : l.find? p with
  | none => exact absurd (List.find?_eq_none.mp h e he) (by simp [hp])
  | some e' => exact ⟨e', rfl⟩

theorem find_none {α : Type} {key : α → ℕ} {l : List α} {c : ℕ} (hc : c ∉ l.map key) :
    l.find? (fun x => key x == c) = none := by
  rw [List.find?_eq_none]
  intro x hx h
  exact hc (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp h⟩)

/-- two conversions with one destination are one -/
theorem conv_unique {e e' : ℕ × ℕ × ℕ} (he : e ∈ convU) (he' : e' ∈ convU) (h : e'.2.2 = e.2.2) : e' = e := by
  obtain ⟨g1, -, d1, -⟩ := conv_facts he
  obtain ⟨g2, -, d2, -⟩ := conv_facts he'
  rw [h, d1] at d2
  simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at d2
  rw [← d2] at g2
  rw [g1] at g2
  simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at g2
  obtain ⟨a, b, c⟩ := e
  obtain ⟨a', b', c'⟩ := e'
  simp only at d2 g2 h
  rw [d2, g2.1, h]

theorem len_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') : l.length = l'.length := h.length_eq

/-- an erased column is no minus flag -/
theorem erase_not_minus {e : ℕ × ℕ} (he : e ∈ eraseU) {m : ℕ × ℕ × ℕ × ℕ} (hm : m ∈ minusU) : m.2.2.2 ≠ e.2 := by
  intro h
  obtain ⟨g1, -, d1, -⟩ := erase_facts he
  obtain ⟨⟨l, g2, hp⟩, -, d2, -⟩ := minus_facts hm
  rw [h, d1] at d2
  simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at d2
  rw [← d2, g1] at g2
  simp only [Option.some.injEq] at g2
  have := len_perm hp
  rw [← g2] at this
  simp at this

theorem erase_not_conv {e : ℕ × ℕ} (he : e ∈ eraseU) {c : ℕ × ℕ × ℕ} (hc : c ∈ convU) : c.2.2 ≠ e.2 := by
  intro h
  obtain ⟨-, -, d1, -⟩ := erase_facts he
  obtain ⟨-, -, d2, -⟩ := conv_facts hc
  rw [h, d1] at d2
  simp at d2

theorem erase_not_wf {e : ℕ × ℕ} (he : e ∈ eraseU) : e.2 ≠ Q4.colWF := by
  intro h
  obtain ⟨-, -, d1, -⟩ := erase_facts he
  have d2 := wf_facts.2.2.2.2
  rw [show (1559 : ℕ) = Q4.colWF from rfl, ← h, d1] at d2
  simp at d2

theorem minus_not_conv {m : ℕ × ℕ × ℕ × ℕ} (hm : m ∈ minusU) {c : ℕ × ℕ × ℕ} (hc : c ∈ convU) : c.2.2 ≠ m.2.2.2 := by
  intro h
  obtain ⟨-, -, d1, -⟩ := minus_facts hm
  obtain ⟨-, -, d2, -⟩ := conv_facts hc
  rw [h, d1] at d2
  simp at d2

theorem minus_not_wf {m : ℕ × ℕ × ℕ × ℕ} (hm : m ∈ minusU) : m.2.2.2 ≠ Q4.colWF := by
  intro h
  obtain ⟨-, -, d1, -⟩ := minus_facts hm
  have d2 := wf_facts.2.2.2.2
  rw [show (1559 : ℕ) = Q4.colWF from rfl, ← h, d1] at d2
  simp at d2

theorem conv_not_wf {c : ℕ × ℕ × ℕ} (hc : c ∈ convU) : c.2.2 ≠ Q4.colWF := by
  intro h
  obtain ⟨-, -, d1, -⟩ := conv_facts hc
  have d2 := wf_facts.2.2.2.2
  rw [show (1559 : ℕ) = Q4.colWF from rfl, ← h, d1] at d2
  simp at d2

theorem minus_nodup : (minusU.map (·.2.2.2)).Nodup := by decide

theorem outZ_erase (Z : ℕ → ℤ) {c : ℕ} (hc : c ∈ eraseCols) : outZ Z c = 0 := by
  unfold outZ; rw [if_pos (List.contains_iff_mem.mpr hc)]

theorem not_contains {l : List ℕ} {c : ℕ} (h : c ∉ l) : l.contains c = false := by
  cases hh : l.contains c
  · rfl
  · exact absurd (List.contains_iff_mem.mp hh) h

theorem not_erased_minus {m : ℕ × ℕ × ℕ × ℕ} (hm : m ∈ minusU) : m.2.2.2 ∉ eraseCols := by
  intro h
  obtain ⟨e, he, hee⟩ := List.mem_map.mp h
  exact erase_not_minus he hm hee.symm

theorem not_erased_conv {c : ℕ × ℕ × ℕ} (hc : c ∈ convU) : c.2.2 ∉ eraseCols := by
  intro h
  obtain ⟨e, he, hee⟩ := List.mem_map.mp h
  exact erase_not_conv he hc hee.symm

theorem find_key_minus {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ minusU) :
    minusU.find? (fun x => x.2.2.2 == e.2.2.2) = some e := by
  obtain ⟨e', hf⟩ := find_some_of_mem (p := fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 == e.2.2.2) he (by simp)
  have hm := List.mem_of_find?_eq_some hf
  have hk : e'.2.2.2 = e.2.2.2 := by simpa using List.find?_some hf
  rw [hf]
  congr 1
  have hnd := minus_nodup
  exact (List.inj_on_of_nodup_map hnd hm he hk)

theorem outZ_minus (Z : ℕ → ℤ) {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ minusU) :
    outZ Z e.2.2.2 = if Z e.2.1 - Z e.2.2.1 + Z e.2.2.2 = 2 then 0 else Z e.2.2.2 := by
  unfold outZ
  rw [if_neg (by rw [not_contains (not_erased_minus he)]; exact Bool.false_ne_true), find_key_minus he]

theorem outZ_conv (Z : ℕ → ℤ) {e : ℕ × ℕ × ℕ} (he : e ∈ convU) :
    outZ Z e.2.2 = if Z e.2.1 = 127 then Z e.2.2 + 1 else Z e.2.2 := by
  have hnm : e.2.2 ∉ minusU.map (·.2.2.2) := by
    intro hm
    obtain ⟨e', he', h'⟩ := List.mem_map.mp hm
    exact minus_not_conv he' he h'.symm
  obtain ⟨e', hf⟩ := find_some_of_mem (p := fun x : ℕ × ℕ × ℕ => x.2.2 == e.2.2) he (by simp)
  have hm := List.mem_of_find?_eq_some hf
  have hk : e'.2.2 = e.2.2 := by simpa using List.find?_some hf
  have hee := conv_unique he hm hk
  unfold outZ
  rw [if_neg (by rw [not_contains (not_erased_conv he)]; exact Bool.false_ne_true), find_none hnm, hf, hee]

theorem outZ_wf (Z : ℕ → ℤ) : outZ Z Q4.colWF = if 16 ≤ wfC Z then Z Q4.colWF - 1 else Z Q4.colWF := by
  have hne : Q4.colWF ∉ eraseCols := by
    intro h
    obtain ⟨e, he, hee⟩ := List.mem_map.mp h
    exact erase_not_wf he hee
  have hnm : Q4.colWF ∉ minusU.map (·.2.2.2) := by
    intro hm
    obtain ⟨e', he', h'⟩ := List.mem_map.mp hm
    exact minus_not_wf he' h'
  have hnc : Q4.colWF ∉ convU.map (·.2.2) := by
    intro hm
    obtain ⟨e', he', h'⟩ := List.mem_map.mp hm
    exact conv_not_wf he' h'
  unfold outZ
  rw [if_neg (by rw [not_contains hne]; exact Bool.false_ne_true), find_none hnm, find_none hnc, if_pos rfl]

theorem outZ_other (Z : ℕ → ℤ) {c : ℕ} (hc : c ∉ allD) : outZ Z c = Z c := by
  have h1 : c ∉ eraseCols := fun hm => hc (by unfold allD eraseCols at *; simp only [List.mem_append]; left; left; right; exact hm)
  have h2 : c ∉ minusU.map (·.2.2.2) := fun hm => hc (by unfold allD; simp only [List.mem_append]; left; right; exact hm)
  have h3 : c ∉ convU.map (·.2.2) := fun hm => hc (by unfold allD; simp only [List.mem_append]; left; left; left; exact hm)
  have h4 : c ≠ Q4.colWF := fun hm => hc (by unfold allD; simp only [List.mem_append, List.mem_singleton]; right; exact hm)
  unfold outZ
  rw [if_neg (by rw [not_contains h1]; exact Bool.false_ne_true), find_none h2, find_none h3, if_neg h4]

/-! ## 8. The regime -/

theorem minus_bin_chk : minusU.all (fun e => binCols.contains e.2.1 && binCols.contains e.2.2.1 && binCols.contains e.2.2.2) = true := by
  decide +kernel

theorem allD_veto : allD.all (fun c => fld Models.Qwen3_4B.vq c % 32768 == 0) = true := by decide +kernel

theorem pool_erased' {c : ℕ} (hc : c ∈ Q4.colPoolA) : c ∈ eraseCols := by
  have h := erase_cols
  simp only [Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h.2 c (List.mem_append_left _ (List.mem_append_left _ hc)))

theorem ll_mem {e : ℕ × ℕ × ℕ} (he : e ∈ convU) : e.2.1 ∈ Q4.colPoolA := by
  rw [← conv_cols.1]; exact List.mem_map_of_mem he

theorem minus_bin {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ minusU) : e.2.1 ∈ binCols ∧ e.2.2.1 ∈ binCols ∧ e.2.2.2 ∈ binCols := by
  have h := List.all_eq_true.mp minus_bin_chk e he
  simp only [Bool.and_eq_true] at h
  exact ⟨List.contains_iff_mem.mp h.1.1, List.contains_iff_mem.mp h.1.2, List.contains_iff_mem.mp h.2⟩

theorem reg_of (g : ℤ) (h : g ≤ -128 ∨ g = 128) : g = 0 ∨ g ≤ -128 ∨ ∃ n : ℤ, 1 ≤ n ∧ n ≤ 256 ∧ g = 128 * n := by
  rcases h with h | h
  · right; left; exact h
  · right; right; exact ⟨1, le_rfl, by norm_num, by rw [h]; norm_num⟩

theorem upCol_one {j : ℕ} (h : restOf TM.Look.Data.L12.B.u j = some [(1, 14848)]) : upCol B12 j = some 1 := by
  unfold upCol; rw [h]; rfl

theorem regime_gate {Z : ℕ → ℤ} (hZ : InOK Z) (j : ℕ) :
    gateIE s12 B12 Z j = 0 ∨ gateIE s12 B12 Z j ≤ -128 ∨ ∃ n : ℤ, 1 ≤ n ∧ n ≤ 256 ∧ gateIE s12 B12 Z j = 128 * n := by
  cases hg : restOf TM.Look.Data.L12.B.g j with
  | none => left; unfold gateIE; rw [hg]
  | some rest =>
    have hj := gate_cover' hg
    unfold allU at hj
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | rfl | rfl
    · obtain ⟨h1, -, -, h4, -, h6, -⟩ := conv_facts he
      rw [gate_conv Z h1 h6 h4]
      apply reg_of
      rcases hZ.ll _ (ll_mem he) with h0 | h127
      · left; rw [h0]; norm_num
      · right; rw [h127]; norm_num
    · obtain ⟨h1, -, -, -⟩ := erase_facts he
      rw [gate_erase Z h1]; exact reg_of _ (Or.inr rfl)
    · obtain ⟨⟨l, hl, hp⟩, -, -, s1, s2, s3, a1, a2, a3⟩ := minus_facts he
      rw [gate_minus Z hl hp a1 a2 a3 s1 s2 s3]
      apply reg_of
      obtain ⟨b1, b2, b3⟩ := minus_bin he
      rcases hZ.bin _ b1 with x | x <;> rcases hZ.bin _ b2 with y | y <;> rcases hZ.bin _ b3 with w | w <;>
        rw [x, y, w] <;> norm_num
    · rw [gate_wfA]
      obtain ⟨hb1, hb2⟩ := wfC_bounds hZ
      by_cases hc : 16 ≤ wfC Z
      · right; right; exact ⟨4 * wfC Z - 61, by omega, by omega, by ring⟩
      · right; left; omega
    · rw [gate_wfB]
      obtain ⟨hb1, hb2⟩ := wfC_bounds hZ
      by_cases hc : 16 ≤ wfC Z
      · right; right; exact ⟨4 * wfC Z - 63, by omega, by omega, by ring⟩
      · right; left; omega

theorem regime_copy {Z : ℕ → ℤ} (hZ : InOK Z) (j : ℕ) (hup : ∀ c0, upCol B12 j = some c0 → c0 ∉ anc) :
    gateIE s12 B12 Z j = 0 ∨ gateIE s12 B12 Z j ≤ -128 ∨ gateIE s12 B12 Z j = 128 := by
  cases hg : restOf TM.Look.Data.L12.B.g j with
  | none => left; unfold gateIE; rw [hg]
  | some rest =>
    have hj := gate_cover' hg
    unfold allU at hj
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | rfl | rfl
    · exact absurd one_anc (hup 1 (upCol_one (conv_facts he).2.1))
    · rw [gate_erase Z (erase_facts he).1]; right; right; rfl
    · obtain ⟨⟨l, hl, hp⟩, -, -, s1, s2, s3, a1, a2, a3⟩ := minus_facts he
      rw [gate_minus Z hl hp a1 a2 a3 s1 s2 s3]
      right
      obtain ⟨b1, b2, b3⟩ := minus_bin he
      rcases hZ.bin _ b1 with x | x <;> rcases hZ.bin _ b2 with y | y <;> rcases hZ.bin _ b3 with w | w <;>
        rw [x, y, w] <;> norm_num
    · exact absurd one_anc (hup 1 (upCol_one wf_facts.2.2.1))
    · exact absurd one_anc (hup 1 (upCol_one wf_facts.2.2.2.1))

theorem pow_s0 {c : ℕ} (h : s12 c = 0) : ((2:ℚ) ^ (14 + s12 c)) = 16384 := by rw [h]; norm_num

theorem outZ_wf' (Z : ℕ → ℤ) : outZ Z 1559 = if 16 ≤ wfC Z then Z 1559 - 1 else Z 1559 := outZ_wf Z

theorem regime_step {Z : ℕ → ℤ} (hZ : InOK Z) (c : ℕ) : ((outZ Z c : ℤ) : ℚ) = stepIE s12 B12 Z c := by
  unfold stepIE
  cases hd : restOf TM.Look.Data.L12.B.dn c with
  | none =>
    have h0 : outIE s12 B12 Z c = 0 := by unfold outIE; rw [hd]
    rw [h0, mul_zero, add_zero]
    have hnot : c ∉ allD := by
      intro hm
      unfold allD at hm
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | rfl
      · rw [(conv_facts he).2.2.1] at hd; exact absurd hd (by simp)
      · rw [(erase_facts he).2.2.1] at hd; exact absurd hd (by simp)
      · rw [(minus_facts he).2.2.1] at hd; exact absurd hd (by simp)
      · rw [wf_facts.2.2.2.2] at hd; exact absurd hd (by simp)
    rw [outZ_other Z hnot]
  | some rest =>
    have hm := dn_cover' hd
    unfold allD at hm
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := conv_facts he
      rw [out_single Z h3, valQ_m14, hid_and Z h2, gate_conv Z h1 h6 h4, pow_s0 h5, outZ_conv Z he]
      rcases hZ.ll _ (ll_mem he) with h0 | h127
      · rw [h0]; norm_num
      · rw [h127]; norm_num
    · obtain ⟨h1, h2, h3, h4⟩ := erase_facts he
      rw [out_single Z h3, valQ_m1, hid_copy Z h2 h4, gate_erase Z h1, outZ_erase Z (List.mem_map_of_mem he)]
      rw [if_pos (by norm_num), pow_add]
      push_cast
      field_simp
      ring
    · obtain ⟨⟨l, hl, hp⟩, h2, h3, s1, s2, s3, a1, a2, a3⟩ := minus_facts he
      rw [out_single Z h3, valQ_m1, hid_copy Z h2 a3, gate_minus Z hl hp a1 a2 a3 s1 s2 s3, outZ_minus Z he, s3]
      obtain ⟨b1, b2, b3⟩ := minus_bin he
      rcases hZ.bin _ b1 with x | x <;> rcases hZ.bin _ b2 with y | y <;> rcases hZ.bin _ b3 with w | w <;>
        rw [x, y, w] <;> norm_num
    · have hs : s12 1559 = 0 := by decide
      rw [out_wf, hid_and Z wf_facts.2.2.1, hid_and Z wf_facts.2.2.2.1, gate_wfA, gate_wfB, valQ_wfa, valQ_wfb, hs,
        outZ_wf']
      obtain ⟨hb1, hb2⟩ := wfC_bounds hZ
      by_cases hc : 16 ≤ wfC Z
      · rw [if_pos hc, if_pos (show (128:ℤ) ≤ -7808 + 512 * wfC Z by omega),
          if_pos (show (128:ℤ) ≤ -8064 + 512 * wfC Z by omega)]
        push_cast; ring
      · rw [if_neg hc, if_neg (show ¬ (128:ℤ) ≤ -7808 + 512 * wfC Z by omega),
          if_neg (show ¬ (128:ℤ) ≤ -8064 + 512 * wfC Z by omega)]
        push_cast; ring

theorem outZ_cases (Z : ℕ → ℤ) (c : ℕ) :
    outZ Z c = 0 ∨ outZ Z c = Z c ∨ outZ Z c = Z c + 1 ∨ outZ Z c = Z c - 1 := by
  unfold outZ
  by_cases h1 : eraseCols.contains c = true
  · rw [if_pos h1]; left; rfl
  · rw [if_neg h1]
    cases minusU.find? (fun e => e.2.2.2 == c) with
    | some e => simp only; split_ifs <;> simp
    | none =>
      simp only
      cases convU.find? (fun e => e.2.2 == c) with
      | some e => simp only; split_ifs <;> simp
      | none => simp only; split_ifs <;> simp

theorem Z_abs {Z : ℕ → ℤ} (hZ : InOK Z) (c : ℕ) : |Z c| ≤ 127 := by
  rw [abs_le]
  by_cases hc : c ∈ Q4.colPoolA
  · rcases hZ.ll c hc with h | h <;> rw [h] <;> norm_num
  · rcases hZ.small c hc with h | h | h <;> rw [h] <;> norm_num

theorem regime_small {Z : ℕ → ℤ} (hZ : InOK Z) (c : ℕ) : |outZ Z c| ≤ 256 ∧ |outZ Z c - Z c| ≤ 256 := by
  have h := Z_abs hZ c
  rw [abs_le] at h
  rw [abs_le, abs_le]
  rcases outZ_cases Z c with e | e | e | e <;> rw [e] <;> omega

theorem regime_veto {Z : ℕ → ℤ} (hZ : InOK Z) (c : ℕ) (hv : fld Models.Qwen3_4B.vq c % 32768 ≠ 0) : outZ Z c = 0 := by
  have hnot : c ∉ allD := by
    intro hm
    have := List.all_eq_true.mp allD_veto c hm
    simp only [beq_iff_eq] at this
    exact hv this
  rw [outZ_other Z hnot, hZ.veto c hv]

theorem outZ_le2 {Z : ℕ → ℤ} (hZ : InOK Z) (c : ℕ) : |outZ Z c| ≤ 2 := by
  by_cases hc : c ∈ Q4.colPoolA
  · rw [outZ_erase Z (pool_erased' hc)]; norm_num
  · have h := hZ.small c hc
    rw [abs_le]
    rcases outZ_cases Z c with e | e | e | e <;> rw [e] <;> omega

theorem regime_budget {Z : ℕ → ℤ} (hZ : InOK Z) : sqIE s12 (outZ Z) ≤ 9556302 := by
  unfold sqIE
  have hle : ∀ x ∈ (List.range 2560).map (fun c => if c ∈ anc then (0:ℚ) else ((outZ Z c : ℤ) : ℚ) ^ 2 / 4 ^ s12 c),
      x ≤ 4 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    split_ifs
    · norm_num
    · have h2 := outZ_le2 hZ c
      have hsq : ((outZ Z c : ℤ) : ℚ) ^ 2 ≤ 4 := by
        have : (outZ Z c) ^ 2 ≤ 4 := by
          rw [abs_le] at h2; nlinarith
        exact_mod_cast this
      have h4 : (1:ℚ) ≤ 4 ^ s12 c := one_le_pow₀ (by norm_num)
      have hnn : (0:ℚ) ≤ ((outZ Z c : ℤ) : ℚ) ^ 2 := sq_nonneg _
      calc ((outZ Z c : ℤ) : ℚ) ^ 2 / 4 ^ s12 c ≤ ((outZ Z c : ℤ) : ℚ) ^ 2 := div_le_self hnn h4
        _ ≤ 4 := hsq
  have hs := List.sum_le_card_nsmul _ 4 hle
  rw [List.length_map, List.length_range] at hs
  calc _ ≤ (2560 : ℕ) • (4 : ℚ) := hs
    _ ≤ 9556302 := by norm_num

/-- **the regime of layer 12 at a MARK** -/
theorem regime {Z : ℕ → ℤ} (hZ : InOK Z) : RegimeE s12 B12 Models.Qwen3_4B.vq Z (outZ Z) where
  gate := fun j _ => regime_gate hZ j
  copy := fun j _ hup => regime_copy hZ j hup
  step := fun c _ => regime_step hZ c
  small := fun c _ => regime_small hZ c
  veto := fun c _ hv => regime_veto hZ c hv
  budget := regime_budget hZ

end TM.Look.P12
