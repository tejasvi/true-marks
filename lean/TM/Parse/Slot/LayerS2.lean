/-
TM.Parse.Slot.LayerS2: **the normalised row after the attention of a slot layer at a MARK is NRowS** (`nrow_slot`), and
**the slot layer's output at a MARK row** (`layer_mark`): the MARK row in integer form with the next integer row.
-/
import TM.Parse.Slot.LayerS

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM TM.Parse NetSem2.M3 M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the facts of a feature of a slot layer: its source off the anchors with the table's threshold at least 2^-29, its output
exponent -48 or -47, its head below 7 -/
theorem feat_src {B : BlockData} (hC : CopyData B) {f : FeatC} (hf : f ∈ featsOf B) :
    f.src < 2560 ∧ f.src ∉ anc ∧ 98 ≤ fld TM.Parse.tqZ f.src / 128 % 256 ∧ -48 ≤ f.oe ∧ f.oe ≤ -47 ∧ f.head < 7 := by
  obtain ⟨r, hr, ii, b, src, v, hrr, hvs, hfe⟩ := mem_featsOf hf
  obtain ⟨ii', b', hrr', -, -, hh7, hb, -⟩ := orow_shape hC hr
  rw [hrr] at hrr'
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hrr'
  obtain ⟨hii, hbb⟩ := hrr'
  subst hii; subst hbb
  obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
    unfold restOf at hvs
    cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
    | none => rw [hf'] at hvs; simp at hvs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨s', hvrr, -, hsl, hsa', hth⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
  unfold restOf at hvs; rw [hfv] at hvs
  simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
  rw [hfe]
  simp only
  rw [← hvs.1]
  refine ⟨hsl, hsa', hth, ?_, ?_, hh7⟩
  · show -48 ≤ pexp b
    rcases hb with hb | hb <;> subst hb <;> decide
  · show pexp b ≤ -47
    rcases hb with hb | hb <;> subst hb <;> decide

/-- every selected place is at most 32 -/
theorem selPlace_le32 (z : ℕ → ℤ) (s : ℕ) : selPlace z s ≤ 32 := by
  have hlen : (selCols.getD s []).length ≤ 32 := by
    by_cases hs : s < selCols.length
    · have hm : selCols.getD s [] ∈ selCols := by rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem hs
      have hall : selCols.all (fun l => l.length ≤ 32) = true := by decide
      have := List.all_eq_true.mp hall _ hm
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  unfold selPlace
  cases h : (selCols.getD s []).findIdx? (fun c => z c == 1) with
  | none => simp
  | some k =>
    have hk : k < (selCols.getD s []).length := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
    simp only [Option.map_some, Option.getD_some]
    omega

set_option maxHeartbeats 8000000 in
/-- **the normalised row after the attention of a slot layer at a MARK is NRowS** -/
theorem nrow_slot (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) {B : BlockData} {b0 : ℕ} (hD : KeyData B) (hQ : QueryData B b0) (hC : CopyData B)
    (cqhat : (List.range 32).all (fun j => chkNorm1 (Q1.qraw.getD j []) (Q1.qhat.getD j []) (Q1.Rq.getD j 0)) = true)
    (cqy : (List.range 32).all (fun j => chkKey1 Q1.qnL (Q1.qhat.getD j []) (Q1.qy.getD j [])) = true) (hN : LibNums)
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOKX Ws Ns (AL B) β (vecV vq 2560) Kv0 thr0 24) (hβ : β ≤ 2 ^ 20)
    (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, (grp h).val = h.val / 4)
    {V : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop} {Kv : ℝ}
    (hT : TableOK E (fun t => ¬ isM t) eps (vecV vq 2560) Kv (rowE TM.Parse.tqZ 2560)) (hKv : 456 ≤ Kv)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax) {ts : Fin T → Fin V}
    {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16} (hx : StreamInv vq E isM ts Zr x)
    (p : Fin T) (hp : isM (ts p)) (h32 : 32 ≤ p.val)
    (hsel : ∀ s, b0 ≤ s → s < b0 + 7 → SelOK (Zr p) s) (hhc : ∀ c ∈ hcols B, Zr p c = 0) :
    NRowS (hcols B) (K.norm (fun _ => bv 16256) (K.res x (K.attnPart grp (AL B) x)))
      (K.res x (K.attnPart grp (AL B) x)) p (fun c => Zr p c.val) := by
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  set y1 := K.res x (K.attnPart grp (AL B) x) with hy1
  have hrow := fun c => attn_row hK heps hE hD hQ hC cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h32 hsel hhc c
  have hxp := hx.marks p hp
  -- the copies
  have hcpy : ∀ c : Fin 2560, c.val ∈ hcols B → (y1 p c).fin ∧
      ((y1 p c).val = 0 ∨ ((2:ℝ) ^ (-100:ℤ) ≤ |(y1 p c).val| ∧ |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ))) := by
    intro c hc
    refine ⟨(hrow c).1, ?_⟩
    obtain ⟨f, hf, hfc⟩ := feat_of_hcol hC hc
    obtain ⟨hsl, hsa, hthr, hoe1, hoe2, hh7⟩ := feat_src hC hf
    have hsp := selPlace_le32 (Zr p) (f.head + b0)
    set js : Fin T := ⟨p.val - selPlace (Zr p) (f.head + b0), by have := p.isLt; omega⟩ with hjs
    obtain ⟨hs, hv⟩ := (hrow c).2.2 f hf hfc js (by simp only [hjs]; omega)
    obtain ⟨-, h2, h3⟩ := src_entry hK heps2 hB.dsz hT hx js ⟨f.src, hs⟩ hsa hthr
    rw [hv]
    have hpe : (0:ℝ) < (2:ℝ) ^ f.oe := by positivity
    have hpe1 : (2:ℝ) ^ (-48:ℤ) ≤ (2:ℝ) ^ f.oe := zpow_le_zpow_right₀ (by norm_num) hoe1
    have hpe2 : (2:ℝ) ^ f.oe ≤ (2:ℝ) ^ (-47:ℤ) := zpow_le_zpow_right₀ (by norm_num) hoe2
    by_cases hm : isM (ts js)
    · obtain ⟨e, hz⟩ := h3 hm
      rw [e]
      by_cases hz0 : Zr js f.src = 0
      · left; rw [hz0]; simp
      · right
        rw [abs_mul, abs_mul, abs_of_pos hpe, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
        have hz1 : (1:ℝ) ≤ |(Zr js f.src : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
        have hz2 : |(Zr js f.src : ℝ)| ≤ 256 := by rw [← Int.cast_abs]; exact_mod_cast hz
        constructor
        · calc (2:ℝ) ^ (-100:ℤ) ≤ (2:ℝ) ^ (-48:ℤ) * (1 * (2:ℝ) ^ (-10:ℤ)) := by norm_num [zpow_neg]
            _ ≤ (2:ℝ) ^ f.oe * (|(Zr js f.src : ℝ)| * (2:ℝ) ^ (-10:ℤ)) := by gcongr
        · calc (2:ℝ) ^ f.oe * (|(Zr js f.src : ℝ)| * (2:ℝ) ^ (-10:ℤ))
              ≤ (2:ℝ) ^ (-47:ℤ) * (256 * (2:ℝ) ^ (-10:ℤ)) := by gcongr
            _ ≤ (2:ℝ) ^ (-30:ℤ) := by norm_num [zpow_neg]
    · obtain ⟨hlo, hhi⟩ := h2 hm
      right
      rw [abs_mul, abs_of_pos hpe]
      constructor
      · calc (2:ℝ) ^ (-100:ℤ) ≤ (2:ℝ) ^ (-48:ℤ) * (2:ℝ) ^ (-51:ℤ) := by norm_num [zpow_neg]
          _ ≤ (2:ℝ) ^ f.oe * |(K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val| := by gcongr
      · have hstep : (2:ℝ) ^ f.oe * |(K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val| ≤ (2:ℝ) ^ (-47:ℤ) * (2 * 2560) :=
          mul_le_mul hpe2 hhi (abs_nonneg _) (by positivity)
        exact hstep.trans (by norm_num [zpow_neg])
  -- the anchors and the budget
  have hanc : ∀ c : Fin 2560, c.val ∈ anc → (y1 p c).val = 1 := by
    intro c hc
    have hnc : c.val ∉ hcols B := by
      intro hcm
      obtain ⟨r, hr, hri⟩ := List.mem_map.mp hcm
      obtain ⟨-, -, -, -, hra, -⟩ := orow_shape hC hr
      exact hra (by rw [hri]; exact hc)
    rw [(hrow c).2.1 hnc]; exact hxp.at_anc c hc
  have hS : restSq (y1 p) ≤ 356 / 10000 := by
    have h1 : restSq (y1 p) ≤ restSq (x p) + ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-60:ℤ) else 0) := by
      unfold restSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hca : c.val ∈ anc
      · simp only [hca, if_true, zero_add]; split_ifs <;> norm_num
      · by_cases hch : c.val ∈ hcols B
        · have hx0 : (x p c).val = 0 := by rw [hxp.at_code c hca, hhc c.val hch]; simp
          simp only [hca, hch, if_false, if_true, hx0]
          have hb : |(y1 p c).val| ≤ (2:ℝ) ^ (-30:ℤ) := by
            rcases (hcpy c hch).2 with h0 | ⟨-, h⟩
            · rw [h0, abs_zero]; positivity
            · exact h
          have h2 : (y1 p c).val ^ 2 ≤ ((2:ℝ) ^ (-30:ℤ)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
          have e : ((2:ℝ) ^ (-30:ℤ)) ^ 2 = (2:ℝ) ^ (-60:ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
          rw [e] at h2
          linarith [sq_nonneg (0:ℝ)]
        · simp only [hca, hch, if_false, add_zero]
          rw [(hrow c).2.1 hch]
    have h2 : ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-60:ℤ) else 0) ≤ 2560 * (2:ℝ) ^ (-60:ℤ) := by
      calc ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-60:ℤ) else 0) ≤ ∑ _c : Fin 2560, (2:ℝ) ^ (-60:ℤ) :=
            Finset.sum_le_sum fun c _ => by split_ifs <;> norm_num
        _ = 2560 * (2:ℝ) ^ (-60:ℤ) := by simp
    have h3 := restSq_int hxp
    have h4 : 9556302 * (2:ℝ) ^ (-28:ℤ) + 2560 * (2:ℝ) ^ (-60:ℤ) ≤ 356 / 10000 := by norm_num [zpow_neg]
    calc restSq (y1 p) ≤ restSq (x p) + ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-60:ℤ) else 0) := h1
      _ ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) + 2560 * (2:ℝ) ^ (-60:ℤ) := add_le_add h3 h2
      _ ≤ 356 / 10000 := h4
  have hyf : ∀ c, (y1 p c).fin := fun c => (hrow c).1
  have hn16 := fun c => norm16 hK heps2 hB.dsz (fun _ => bv_one) y1 p hyf hanc hS c
  refine ⟨fun c => (hn16 c).1, fun c hch => ?_, fun c hch => ?_, fun c => hxp.small c, fun c hch => hhc c.val hch, hcpy⟩
  · -- off the head columns
    obtain ⟨h1, h2, h3⟩ := hn16 c
    by_cases hca : c.val ∈ anc
    · rw [if_pos hca]
      obtain ⟨b, hb1, hb2, hb3⟩ := exists_16
      rw [h3 b hb1 hb2 (by rw [hanc c hca, hb3]; norm_num), hb3]
    · rw [if_neg hca]
      have hyx : (y1 p c).val = (Zr p c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
        rw [(hrow c).2.1 hch]; exact hxp.at_code c hca
      by_cases hz : Zr p c.val = 0
      · rw [h2 (by rw [hyx, hz]; simp), hz]; simp
      · obtain ⟨b, hb1, hb2, hb3⟩ := exists_code (Zr p c.val) (hxp.small c) (-10) (by norm_num) (by norm_num) hz
        have e : (2:ℝ) ^ (-14:ℤ) * 16 = (2:ℝ) ^ (-10:ℤ) := by norm_num [zpow_neg]
        rw [h3 b hb1 hb2 (by rw [hyx, hb3, mul_assoc, e]), hb3]
  · -- on the head columns: 16 times the copy
    obtain ⟨h1, h2, h3⟩ := hn16 c
    rcases (hcpy c hch).2 with h0 | ⟨hlo, hhi⟩
    · rw [h2 h0, h0, mul_zero]
    · obtain ⟨w, hw1, hw2, hw3⟩ := scale_up16 (y1 p c) hlo (hhi.trans (by norm_num [zpow_neg]))
      rw [h3 w hw1 hw3 (by rw [hw2]; ring), hw2]

end TM.Parse.Slot

#print axioms TM.Parse.Slot.nrow_slot
