/-
TM.Parse.Slot.NormS: **the hand-over of a slot layer at a MARK** (`norm_slot`): the normalised row after the attention is
TM.Parse.NormInS, the hypothesis of the name gates (GateFactsS).  From attn_row: the row after the attention is the MARK row
off the head columns and the exact copies 2^oe n at the feature columns; its squares stay within the norm's budget (the integer
row's squares are a whole number of units 2^-28, so at most 9,556,302 of them, and the copies add less than 2^-50); so the norm
is exact (TM.Parse.norm16): 16 at the anchors, z 2^-10 at the codes, 16 times the copy at a feature column.  The copy of a row
that is no MARK's is at least 2^-95 after the norm; the copy of a MARK row is at most 4 2^oe (its code is at most 256).
-/
import TM.Parse.Slot.Resid2

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- every head output column is a feature column -/
theorem feat_of_hcol {B : BlockData} (hC : CopyData B) {c : ℕ} (hc : c ∈ hcols B) : ∃ f ∈ featsOf B, f.col = c := by
  obtain ⟨r, hr, hri⟩ := List.mem_map.mp hc
  obtain ⟨ii, b, hrr, -, -, -, -, hvs⟩ := orow_shape hC hr
  obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
    unfold restOf at hvs
    cases hf : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
    | none => rw [hf] at hvs; simp at hvs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨s, hvrr, -⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
  refine ⟨⟨r.i, s, pexp b, ii / 128⟩, ?_, hri⟩
  unfold featsOf
  rw [List.mem_filterMap]
  refine ⟨r, hr, ?_⟩
  simp only [hrr]
  have hro : restOf B.v ((ii / 128 / 4) * 128 + ii % 128) = some [(s, 16256)] := by
    unfold restOf; rw [hfv]; simp [hvrr]
  rw [hro]

/-- the squares of an integer-form MARK row are a whole number of units 2^-28, so at most 9,556,302 of them -/
theorem restSq_int {y : Fin 2560 → B16} {z : Fin 2560 → ℤ} (hy : IntRow y z) :
    restSq y ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) := by
  set N : ℤ := ∑ c : Fin 2560, (if c.val ∈ anc then 0 else z c ^ 2) with hN
  have hR : restSq y = (N : ℝ) * (2:ℝ) ^ (-28:ℤ) := by
    unfold restSq
    rw [hN]; push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · simp
    · have e : ((2:ℝ) ^ (-14:ℤ)) ^ 2 = (2:ℝ) ^ (-28:ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
      rw [hy.at_code c hc, mul_pow, e]
  have hB := hy.budget
  rw [hR] at hB ⊢
  have h28 : (0:ℝ) < (2:ℝ) ^ (-28:ℤ) := by positivity
  have hNr : (N : ℝ) ≤ 9556302.2336 := by
    have e : (356 / 10000 : ℝ) = 9556302.2336 * (2:ℝ) ^ (-28:ℤ) := by norm_num [zpow_neg]
    rw [e] at hB
    exact le_of_mul_le_mul_right hB h28
  have hNi : N ≤ 9556302 := by
    by_contra hlt
    push Not at hlt
    have : (9556303 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlt
    linarith
  have : (N : ℝ) ≤ 9556302 := by exact_mod_cast hNi
  exact mul_le_mul_of_nonneg_right this h28.le

set_option maxHeartbeats 8000000 in
/-- **the hand-over of a slot layer at a MARK**: the normalised row after the attention is NormInS -/
theorem norm_slot (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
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
    NormInS K x (K.norm (fun _ => bv 16256) (K.res x (K.attnPart grp (AL B) x)) p) p (featsOf B) b0
      (fun js => ¬ isM (ts js)) (Zr p) := by
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  set y1 := K.res x (K.attnPart grp (AL B) x) with hy1
  have hrow := fun c => attn_row hK heps hE hD hQ hC cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h32 hsel hhc c
  have hxp := hx.marks p hp
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  -- the copies are small
  have hcopy : ∀ c : Fin 2560, c.val ∈ hcols B → |(y1 p c).val| ≤ (2:ℝ) ^ (-34:ℤ) := by
    intro c hc
    obtain ⟨f, hf, hfc⟩ := feat_of_hcol hC hc
    obtain ⟨r, hr, ii, b, src, v, hrr, hvs, hfe⟩ := mem_featsOf hf
    obtain ⟨ii', b', hrr', -, -, hh7, hb, -⟩ := orow_shape hC hr
    rw [hrr] at hrr'
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hrr'
    obtain ⟨hii, hbb⟩ := hrr'
    subst hii; subst hbb
    have hqs := all_chk hQ.qs (show f.head < 7 by rw [hfe]; exact hh7)
    simp only [Bool.and_eq_true, beq_iff_eq] at hqs
    obtain ⟨hd1, hd32⟩ := selPlace_range (Zr p) (f.head + b0) hqs.1
    set js : Fin T := ⟨p.val - selPlace (Zr p) (f.head + b0), by have := p.isLt; omega⟩ with hjs
    obtain ⟨hs, hv⟩ := (hrow c).2.2 f hf hfc js (by simp only [hjs]; omega)
    rw [hv, abs_mul, abs_of_pos (by positivity)]
    have hoe : f.oe ≤ -47 := by
      rw [hfe]; show pexp b ≤ -47; rcases hb with hb | hb <;> subst hb <;> decide
    have hn := (ord_norm2 hK.toOk2 (by rw [heps2]; norm_num) (fun _ => bv_one) (by norm_num) hB.dsz x js (hxb js)
      ⟨f.src, hs⟩).2.1
    calc (2:ℝ) ^ f.oe * |(K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val| ≤ (2:ℝ) ^ (-47:ℤ) * (2 * 2560) :=
          mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hoe) hn (abs_nonneg _) (by positivity)
      _ ≤ (2:ℝ) ^ (-34:ℤ) := by norm_num [zpow_neg]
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
    have h1 : restSq (y1 p) ≤ restSq (x p) + ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-68:ℤ) else 0) := by
      unfold restSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hca : c.val ∈ anc
      · simp only [hca, if_true, zero_add]; split_ifs <;> norm_num
      · by_cases hch : c.val ∈ hcols B
        · have hx0 : (x p c).val = 0 := by rw [hxp.at_code c hca, hhc c.val hch]; simp
          simp only [hca, hch, if_false, if_true, hx0]
          have := hcopy c hch
          have h2 : (y1 p c).val ^ 2 ≤ ((2:ℝ) ^ (-34:ℤ)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have e : ((2:ℝ) ^ (-34:ℤ)) ^ 2 = (2:ℝ) ^ (-68:ℤ) := by rw [← zpow_natCast, ← zpow_mul]; norm_num
          rw [e] at h2
          linarith [sq_nonneg (0:ℝ)]
        · simp only [hca, hch, if_false, add_zero]
          rw [(hrow c).2.1 hch]
    have h2 : ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-68:ℤ) else 0) ≤ 2560 * (2:ℝ) ^ (-68:ℤ) := by
      calc ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-68:ℤ) else 0) ≤ ∑ _c : Fin 2560, (2:ℝ) ^ (-68:ℤ) :=
            Finset.sum_le_sum fun c _ => by split_ifs <;> norm_num
        _ = 2560 * (2:ℝ) ^ (-68:ℤ) := by simp
    have h3 := restSq_int hxp
    have h4 : 9556302 * (2:ℝ) ^ (-28:ℤ) + 2560 * (2:ℝ) ^ (-68:ℤ) ≤ 356 / 10000 := by norm_num [zpow_neg]
    calc restSq (y1 p) ≤ restSq (x p) + ∑ c : Fin 2560, (if c.val ∈ hcols B then (2:ℝ) ^ (-68:ℤ) else 0) := h1
      _ ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) + 2560 * (2:ℝ) ^ (-68:ℤ) := add_le_add h3 h2
      _ ≤ 356 / 10000 := h4
  have hyf : ∀ c, (y1 p c).fin := fun c => (hrow c).1
  have hn16 := fun c => norm16 hK heps2 hB.dsz (fun _ => bv_one) y1 p hyf hanc hS c
  refine ⟨fun c hc => ?_, fun c hc hnf => ?_, fun f hf c hfc js hjs => ?_⟩
  · -- the anchors
    obtain ⟨h1, -, h3⟩ := hn16 c
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_16
    exact ⟨h1, by rw [h3 b hb1 hb2 (by rw [hanc c hc, hb3]; norm_num), hb3]⟩
  · -- the codes
    have hnc : c.val ∉ hcols B := by
      intro hcm
      obtain ⟨f, hf, hfc⟩ := feat_of_hcol hC hcm
      exact hnf f hf hfc
    have hyx : (y1 p c).val = (Zr p c.val : ℝ) * (2:ℝ) ^ (-14:ℤ) := by
      rw [(hrow c).2.1 hnc]; exact hxp.at_code c hc
    obtain ⟨h1, h2, h3⟩ := hn16 c
    refine ⟨h1, ?_⟩
    by_cases hz : Zr p c.val = 0
    · rw [h2 (by rw [hyx, hz]; simp), hz]; simp
    · obtain ⟨b, hb1, hb2, hb3⟩ := exists_code (Zr p c.val) (hxp.small c) (-10) (by norm_num) (by norm_num) hz
      have e : (2:ℝ) ^ (-14:ℤ) * 16 = (2:ℝ) ^ (-10:ℤ) := by norm_num [zpow_neg]
      rw [h3 b hb1 hb2 (by rw [hyx, hb3, mul_assoc, e]), hb3]
  · -- the features
    obtain ⟨r, hr, ii, b, src, v, hrr, hvs, hfe⟩ := mem_featsOf hf
    obtain ⟨ii', b', hrr', -, -, hh7, hb, -⟩ := orow_shape hC hr
    rw [hrr] at hrr'
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hrr'
    obtain ⟨hii, hbb⟩ := hrr'
    subst hii; subst hbb
    obtain ⟨hs, hv⟩ := (hrow c).2.2 f hf hfc.symm js hjs
    have hoe1 : -48 ≤ f.oe ∧ f.oe ≤ -47 := by
      rw [hfe]; show -48 ≤ pexp b ∧ pexp b ≤ -47; rcases hb with hb | hb <;> subst hb <;> exact ⟨by decide, by decide⟩
    set n := K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩ with hndef
    obtain ⟨h1, h2, h3⟩ := hn16 c
    -- the normalised copy is 16 times the copy
    have hyn : (K.norm (fun _ => bv 16256) y1 p c).val = 16 * (2:ℝ) ^ f.oe * n.val := by
      by_cases hn0 : n.val = 0
      · rw [h2 (by rw [hv, hn0, mul_zero]), hn0, mul_zero]
      · -- the source entry is not tiny
        have hsa : f.src ∉ anc := by
          obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
            unfold restOf at hvs
            cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
            | none => rw [hf'] at hvs; simp at hvs
            | some rv => exact ⟨rv, rfl⟩
          obtain ⟨s', hvrr, -, -, hsa', -⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
          unfold restOf at hvs; rw [hfv] at hvs
          simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
          rw [hfe]; simp only; rw [← hvs.1]; exact hsa'
        have hthr : 98 ≤ fld TM.Parse.tqZ f.src / 128 % 256 := by
          obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
            unfold restOf at hvs
            cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
            | none => rw [hf'] at hvs; simp at hvs
            | some rv => exact ⟨rv, rfl⟩
          obtain ⟨s', hvrr, -, -, -, hth⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
          unfold restOf at hvs; rw [hfv] at hvs
          simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
          rw [hfe]; simp only; rw [← hvs.1]; exact hth
        have hsv := src_val hK heps2 hB.dsz hT hx js ⟨f.src, hs⟩ hsa hthr
        rcases hsv with h0 | ⟨hlo, hhi⟩
        · exact absurd h0 hn0
        · obtain ⟨w, hw1, hw2, hw3⟩ := scale_pow2 n hlo hhi (f.oe + 4) (by omega) (by omega)
          have e4 : (2:ℝ) ^ (f.oe + 4) = (2:ℝ) ^ f.oe * 16 := by rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
          have hmul : (y1 p c).val * 16 = w.val := by rw [hv, hw2, e4]; ring
          rw [h3 w hw1 (by omega) hmul, hw2, e4]; ring
    refine ⟨fun hord => ⟨hs, h1, hyn, ?_⟩, fun hm => ⟨h1, ?_⟩⟩
    · -- a row that is no MARK's: the copy is at least 2^-95
      have hsa : f.src ∉ anc := by
        obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
          unfold restOf at hvs
          cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
          | none => rw [hf'] at hvs; simp at hvs
          | some rv => exact ⟨rv, rfl⟩
        obtain ⟨s', hvrr, -, -, hsa', -⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
        unfold restOf at hvs; rw [hfv] at hvs
        simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
        rw [hfe]; simp only; rw [← hvs.1]; exact hsa'
      have hthr : 98 ≤ fld TM.Parse.tqZ f.src / 128 % 256 := by
        obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
          unfold restOf at hvs
          cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
          | none => rw [hf'] at hvs; simp at hvs
          | some rv => exact ⟨rv, rfl⟩
        obtain ⟨s', hvrr, -, -, -, hth⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
        unfold restOf at hvs; rw [hfv] at hvs
        simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
        rw [hfe]; simp only; rw [← hvs.1]; exact hth
      obtain ⟨-, h2', -⟩ := src_entry hK heps2 hB.dsz hT hx js ⟨f.src, hs⟩ hsa hthr
      obtain ⟨hlo, -⟩ := h2' hord
      rw [hyn, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16), abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ f.oe)]
      calc (2:ℝ) ^ (-120:ℤ) ≤ 16 * (2:ℝ) ^ (-48:ℤ) * (2:ℝ) ^ (-51:ℤ) := by norm_num [zpow_neg]
        _ ≤ 16 * (2:ℝ) ^ f.oe * |n.val| := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hoe1.1) (by norm_num)) hlo
              (by positivity) (by positivity)
    · -- a MARK row: the copy is at most 4 2^oe
      have hsa : f.src ∉ anc := by
        obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
          unfold restOf at hvs
          cases hf' : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
          | none => rw [hf'] at hvs; simp at hvs
          | some rv => exact ⟨rv, rfl⟩
        obtain ⟨s', hvrr, -, -, hsa', -⟩ := vrow_shape hC (List.mem_of_find?_eq_some hfv)
        unfold restOf at hvs; rw [hfv] at hvs
        simp only [Option.map_some, Option.some.injEq, hvrr, List.cons.injEq, Prod.mk.injEq, and_true] at hvs
        rw [hfe]; simp only; rw [← hvs.1]; exact hsa'
      have hm' : isM (ts js) := by simpa using hm
      have hnm := norm_int hK heps2 hB.dsz (fun _ => bv_one) x js (hx.marks js hm') ⟨f.src, hs⟩
      rw [if_neg hsa] at hnm
      have hzs := (hx.marks js hm').small ⟨f.src, hs⟩
      rw [hyn, hnm.2, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16),
        abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ f.oe), abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
      have hz' : |(Zr js f.src : ℝ)| ≤ 256 := by rw [← Int.cast_abs]; exact_mod_cast hzs
      have e : 16 * (2:ℝ) ^ f.oe * (256 * (2:ℝ) ^ (-10:ℤ)) = 4 * (2:ℝ) ^ f.oe := by norm_num [zpow_neg]; ring
      calc 16 * (2:ℝ) ^ f.oe * (|(Zr js f.src : ℝ)| * (2:ℝ) ^ (-10:ℤ))
          ≤ 16 * (2:ℝ) ^ f.oe * (256 * (2:ℝ) ^ (-10:ℤ)) := by gcongr
        _ = 4 * (2:ℝ) ^ f.oe := e

end TM.Parse.Slot

#print axioms TM.Parse.Slot.norm_slot
