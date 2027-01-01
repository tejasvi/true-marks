/-
TM.Parse.Slot.Resid2: **the row after the attention of a slot layer at a MARK** (`attn_row`), column by column (see
TM.Parse.Slot.Resid for the plan), and the normalised entries at the source columns (`src_entry`).
-/
import TM.Parse.Slot.Resid

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem

namespace TM.Parse.Slot

open NetSem NetSem2 NetSem2.M3 Cert M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the normalised entry at a source column**: at the row of a token that is no MARK it is at least 2^-51 and at most 5120
in size (the table's threshold there is at least 2^-29); at a MARK row it is the code times 2^-10, the code at most 256 -/
theorem src_entry {base : ℝ} (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hdsz : Sz2 Ns 2560)
    {V : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop} {Kv : ℝ}
    (hT : TableOK E (fun t => ¬ isM t) eps (vecV vq 2560) Kv (rowE TM.Parse.tqZ 2560))
    {T : ℕ} {ts : Fin T → Fin V} {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16}
    (hx : StreamInv vq E isM ts Zr x) (j : Fin T) (s : Fin 2560) (hsa : s.val ∉ anc)
    (hthr : 98 ≤ fld TM.Parse.tqZ s.val / 128 % 256) :
    (K.norm (fun _ => bv 16256) x j s).fin ∧
    (¬ isM (ts j) → (2:ℝ) ^ (-51:ℤ) ≤ |(K.norm (fun _ => bv 16256) x j s).val| ∧
      |(K.norm (fun _ => bv 16256) x j s).val| ≤ 2 * 2560) ∧
    (isM (ts j) → (K.norm (fun _ => bv 16256) x j s).val = (Zr j s.val : ℝ) * (2:ℝ) ^ (-10:ℤ) ∧ |Zr j s.val| ≤ 256) := by
  by_cases hm : isM (ts j)
  · have hn := norm_int hK heps hdsz (fun _ => bv_one) x j (hx.marks j hm) s
    rw [if_neg hsa] at hn
    exact ⟨hn.1, fun h => absurd hm h, fun _ => ⟨hn.2, (hx.marks j hm).small s⟩⟩
  · have hxj := hx.others j hm
    have hemb := fun c => hT.emb (ts j) hm c
    have hxb : ∀ c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun c => by rw [hxj]; exact ⟨(hemb c).1, (hemb c).2.2.1⟩
    have hlo : (2:ℝ) ^ (-29:ℤ) ≤ |(x j s).val| := by
      rw [hxj]; exact (thr_lo' s hthr).trans (hemb s).2.2.2
    obtain ⟨h1, h2, h3⟩ := norm_src_low hK.toOk2 heps hdsz x j hxb s hlo
    exact ⟨h1, fun _ => ⟨h2, h3⟩, fun h => absurd h hm⟩

/-- the same bounds in the form of vrow_val and orow_val: 0, or between 2^-58 and 2^20 -/
theorem src_val {base : ℝ} (hK : K.Ok3 eps base 64 Tmax Pmax Ws Ns) (heps : eps = 1 / 1000000) (hdsz : Sz2 Ns 2560)
    {V : ℕ} {E : Fin V → Fin 2560 → B16} {isM : Fin V → Prop} {Kv : ℝ}
    (hT : TableOK E (fun t => ¬ isM t) eps (vecV vq 2560) Kv (rowE TM.Parse.tqZ 2560))
    {T : ℕ} {ts : Fin T → Fin V} {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16}
    (hx : StreamInv vq E isM ts Zr x) (j : Fin T) (s : Fin 2560) (hsa : s.val ∉ anc)
    (hthr : 98 ≤ fld TM.Parse.tqZ s.val / 128 % 256) :
    (K.norm (fun _ => bv 16256) x j s).val = 0 ∨
      ((2:ℝ) ^ (-58:ℤ) ≤ |(K.norm (fun _ => bv 16256) x j s).val| ∧ |(K.norm (fun _ => bv 16256) x j s).val| ≤ 2 ^ 20) := by
  obtain ⟨-, h2, h3⟩ := src_entry hK heps hdsz hT hx j s hsa hthr
  by_cases hm : isM (ts j)
  · obtain ⟨e, hz⟩ := h3 hm
    by_cases h0 : Zr j s.val = 0
    · left; rw [e, h0]; simp
    · right
      rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-10:ℤ))]
      have h1 : (1:ℝ) ≤ |(Zr j s.val : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have h2' : |(Zr j s.val : ℝ)| ≤ 256 := by rw [← Int.cast_abs]; exact_mod_cast hz
      constructor
      · calc (2:ℝ) ^ (-58:ℤ) ≤ 1 * (2:ℝ) ^ (-10:ℤ) := by norm_num [zpow_neg]
          _ ≤ |(Zr j s.val : ℝ)| * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      · calc |(Zr j s.val : ℝ)| * (2:ℝ) ^ (-10:ℤ) ≤ 256 * (2:ℝ) ^ (-10:ℤ) := mul_le_mul_of_nonneg_right h2' (by positivity)
          _ ≤ 2 ^ 20 := by norm_num [zpow_neg]
  · obtain ⟨h4, h5⟩ := h2 hm
    right
    exact ⟨le_trans (by norm_num [zpow_neg]) h4, h5.trans (by norm_num)⟩

theorem pexp_val {b : ℕ} (hb : b = 10112 ∨ b = 10240) : (bv b).val = (2:ℝ) ^ (pexp b) := by
  rcases hb with hb | hb <;> subst hb
  · rw [val_10112]; rfl
  · rw [val_10240]; rfl


/-- the shape of an o row of a slot layer -/
theorem orow_shape {B : BlockData} (hC : CopyData B) {r : RowSpec} (hr : r ∈ B.o) :
    ∃ ii b, r.rest = [(ii, b)] ∧ r.vexp = none ∧ r.i ∉ anc ∧ ii / 128 < 7 ∧ (b = 10112 ∨ b = 10240) ∧
      (restOf B.v ((ii / 128 / 4) * 128 + ii % 128)).isSome = true := by
  have h := List.all_eq_true.mp hC.orow r hr
  obtain ⟨i, vexp, rest⟩ := r
  simp only at h ⊢
  match rest, h with
  | [], h => simp at h
  | [(ii, b)], h =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hv, -⟩, hra⟩, ⟨⟨hh7, hb⟩, hvs⟩⟩ := h
    refine ⟨ii, b, rfl, hv, ?_, hh7, hb, hvs⟩
    intro hia
    have : anc.contains i = true := List.contains_iff_mem.mpr hia
    rw [this] at hra; exact absurd hra (by decide)
  | _ :: _ :: _, h => simp at h

/-- the shape of a value row of a slot layer -/
theorem vrow_shape {B : BlockData} (hC : CopyData B) {r : RowSpec} (hr : r ∈ B.v) :
    ∃ s, r.rest = [(s, 16256)] ∧ r.vexp = none ∧ s < 2560 ∧ s ∉ anc ∧ 98 ≤ fld TM.Parse.tqZ s / 128 % 256 := by
  have h := List.all_eq_true.mp hC.vr r hr
  have ht := List.all_eq_true.mp hC.tq r hr
  obtain ⟨i, vexp, rest⟩ := r
  simp only at h ht ⊢
  match rest, h, ht with
  | [], h, _ => simp at h
  | [(s, bs)], h, ht =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq, Bool.not_eq_true',
      beq_iff_eq] at h
    obtain ⟨⟨hv, -⟩, ⟨hsl, hsa⟩, hbs⟩ := h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Nat.ble_eq] at ht
    refine ⟨s, by rw [hbs], hv, hsl, ?_, ht⟩
    intro hsa2
    have : anc.contains s = true := List.contains_iff_mem.mpr hsa2
    rw [this] at hsa; exact absurd hsa (by decide)
  | _ :: _ :: _, h, _ => simp at h

set_option maxHeartbeats 8000000 in
/-- **the row after the attention of a slot layer at a MARK**, column by column -/
theorem attn_row (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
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
    (hsel : ∀ s, b0 ≤ s → s < b0 + 7 → SelOK (Zr p) s) (hhc : ∀ c ∈ hcols B, Zr p c = 0) (c : Fin 2560) :
    (K.res x (K.attnPart grp (AL B) x) p c).fin ∧
    (c.val ∉ hcols B → (K.res x (K.attnPart grp (AL B) x) p c).val = (x p c).val) ∧
    (∀ f ∈ featsOf B, f.col = c.val → ∀ js : Fin T, js.val + selPlace (Zr p) (f.head + b0) = p.val →
      ∃ hs : f.src < 2560, (K.res x (K.attnPart grp (AL B) x) p c).val =
        (2:ℝ) ^ f.oe * (K.norm (fun _ => bv 16256) x js ⟨f.src, hs⟩).val) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  set a := K.norm (AL B).n1 x with ha
  set H : Fin T → Fin 32 × HD 64 → B16 := fun p i => K.heads grp (AL B) a i.1 p i.2 with hH
  have hattn : ∀ c', K.attnPart grp (AL B) x p c' = K.lin (AL B).o H p c' := fun c' => rfl
  have hHf : ∀ i, (H p i).fin := fun i => (heads_bd hK heps0 hB hβ (AL_n1 B) grp hTm x hxb i.1 p i.2).1
  have hres : ∀ c', (K.attnPart grp (AL B) x p c').fin → |(K.attnPart grp (AL B) x p c').val| ≤ 2 ^ 20 →
      IsRound ((x p c').val + (K.attnPart grp (AL B) x p c').val) (K.res x (K.attnPart grp (AL B) x) p c') := by
    intro c' hf hb
    refine hK.add_ok (fun i : Fin T × Fin 2560 => x i.1 i.2) (fun i => K.attnPart grp (AL B) x i.1 i.2) (p, c')
      (hxb p c').1 hf ?_
    calc |(x p c').val + (K.attnPart grp (AL B) x p c').val| ≤ |(x p c').val| + |(K.attnPart grp (AL B) x p c').val| :=
          abs_add_le _ _
      _ ≤ 2 ^ 20 + 2 ^ 20 := add_le_add (hxb p c').2 hb
      _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
  cases hfo : B.o.find? (fun r => r.i == c.val) with
  | none =>
    obtain ⟨h0f, h0v⟩ := orow_zero hK hB.so H p hHf c hfo
    rw [← hattn] at h0f h0v
    have hr := hres c h0f (by rw [h0v]; norm_num)
    have hval : (K.res x (K.attnPart grp (AL B) x) p c).val = (x p c).val :=
      hr.exact (hxb p c).1 (by rw [h0v, add_zero])
    have hnot : ∀ r ∈ B.o, r.i ≠ c.val := by
      intro r hr' he
      have := List.find?_eq_none.mp hfo r hr'
      simp [he] at this
    refine ⟨hr.fin, fun _ => hval, fun f hf hfc => ?_⟩
    obtain ⟨r, hr', ii, b, src, v, h1, h2, hfe⟩ := mem_featsOf hf
    have hri : r.i = c.val := by rw [hfe] at hfc; exact hfc
    exact (hnot r hr' hri).elim
  | some r =>
    have hmem := List.mem_of_find?_eq_some hfo
    have hri : r.i = c.val := by have := List.find?_some hfo; simpa using this
    obtain ⟨ii, b, hrr, hv, hra, hh7, hb, hvs⟩ := orow_shape hC hmem
    have hcn : c.val ∉ anc := by rw [← hri]; exact hra
    have hcmem : c.val ∈ hcols B := List.mem_map.mpr ⟨r, hmem, hri⟩
    have hxp0 : (x p c).val = 0 := by
      rw [(hx.marks p hp).at_code c hcn, hhc c.val hcmem]; simp
    -- the head, its dimension and the value row
    set h : Fin 32 := ⟨ii / 128, by omega⟩ with hhdef
    set dim : HD 64 := (⟨ii % 128 / 64, by omega⟩, ⟨ii % 64, by omega⟩) with hdim
    have hflat : flatQ (h, dim) = ii := by
      show ii / 128 * (2 * 64) + ii % 128 / 64 * 64 + ii % 64 = ii
      omega
    obtain ⟨rv, hfv⟩ : ∃ rv, B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) = some rv := by
      unfold restOf at hvs
      cases hf : B.v.find? (fun r => r.i == (ii / 128 / 4) * 128 + ii % 128) with
      | none => rw [hf] at hvs; simp at hvs
      | some rv => exact ⟨rv, rfl⟩
    have hvmem := List.mem_of_find?_eq_some hfv
    obtain ⟨s, hvrr, -, hsl, hsa', hthr⟩ := vrow_shape hC hvmem
    -- the selected position
    have hqs := all_chk hQ.qs (show h.val < 7 from hh7)
    simp only [Bool.and_eq_true, beq_iff_eq] at hqs
    obtain ⟨hd1, hd32⟩ := selPlace_range (Zr p) (h.val + b0) hqs.1
    set js : Fin T := ⟨p.val - selPlace (Zr p) (h.val + b0), by have := p.isLt; omega⟩ with hjsdef
    have hjs : js.val + selPlace (Zr p) (h.val + b0) = p.val := by simp only [hjsdef]; omega
    -- the value at js
    have hsv : (a js ⟨s, hsl⟩).val = 0 ∨ ((2:ℝ) ^ (-58:ℤ) ≤ |(a js ⟨s, hsl⟩).val| ∧ |(a js ⟨s, hsl⟩).val| ≤ 2 ^ 20) :=
  src_val hK heps2 hB.dsz hT hx js ⟨s, hsl⟩ hsa' hthr
    have hfv' : B.v.find? (fun r => r.i == flatQ (grp h, dim)) = some rv := by
      have e : flatQ (grp h, dim) = (ii / 128 / 4) * 128 + ii % 128 := by
        show (grp h).val * (2 * 64) + ii % 128 / 64 * 64 + ii % 64 = _
        rw [hgrp h]; simp only [hhdef]; omega
      rw [e]; exact hfv
    have haf : ∀ c', (a js c').fin := fun c' =>
      (ord_norm2 hK.toOk2 heps0 (fun _ => bv_one) (by norm_num) hB.dsz x js (hxb js) c').1
    obtain ⟨hvf, hvv⟩ := vrow_val hK hB.sk hC a js haf (grp h) dim hfv' hsl hvrr hsv
    -- lemma S
    have hn : Nrm (K.vRows grp (AL B) a h js dim) := by
      show Nrm (K.lin (AL B).v a js (grp h, dim))
      unfold Nrm
      rw [hvv]
      rcases hsv with h0 | ⟨hlo, -⟩
      · exact Or.inl h0
      · exact Or.inr (le_trans (by norm_num [zpow_neg]) hlo)
    have hh7' : h.val < 7 := hh7
    obtain ⟨hhf, hhv⟩ := head_slot hK heps hE hD hQ cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h hh7'
      (hsel (h.val + b0) (by omega) (by omega)) js hjs dim hn
    have hHv : (H p (h, dim)).val = (a js ⟨s, hsl⟩).val := by
      show (K.heads grp (AL B) a h p dim).val = _
      rw [hhv]; exact hvv
    -- the o row
    obtain ⟨haf', hav⟩ := orow_val hK hB.so hC H p hHf c hfo hrr (h, dim) hflat (by rw [hHv]; exact hsv)
    rw [← hattn] at haf' hav
    have hab : |(K.attnPart grp (AL B) x p c).val| ≤ 2 ^ 20 := by
      rw [hav, hHv, pexp_val hb, abs_mul, abs_of_pos (by positivity)]
      have h1 : (2:ℝ) ^ (pexp b) ≤ 1 := by
        rcases hb with hb | hb <;> subst hb <;> exact zpow_le_one_of_nonpos₀ (by norm_num) (by decide)
      rcases hsv with h0 | ⟨-, hhi⟩
      · rw [h0, abs_zero, mul_zero]; norm_num
      · calc (2:ℝ) ^ (pexp b) * |(a js ⟨s, hsl⟩).val| ≤ 1 * 2 ^ 20 := mul_le_mul h1 hhi (abs_nonneg _) (by norm_num)
          _ = 2 ^ 20 := one_mul _
    have hr := hres c haf' hab
    have hval : (K.res x (K.attnPart grp (AL B) x) p c).val = (K.attnPart grp (AL B) x p c).val :=
      hr.exact haf' (by rw [hxp0, zero_add])
    refine ⟨hr.fin, fun hn' => absurd hcmem hn', fun f hf hfc js' hjs' => ?_⟩
    obtain ⟨r', hr', ii', b', src', v', hrr', hvs', hfe⟩ := mem_featsOf hf
    have hr'i : r'.i = c.val := by rw [← hfc, hfe]
    have hrr'eq : r' = r := by
      have h1 := find_of_nodup hC.onodup hr'
      rw [hr'i, hfo] at h1
      exact (Option.some.inj h1).symm
    subst hrr'eq
    rw [hrr] at hrr'
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hrr'
    obtain ⟨hii, hbb⟩ := hrr'
    subst hii; subst hbb
    have hsrc : src' = s := by
      unfold restOf at hvs'
      rw [hfv] at hvs'
      simp only [Option.map_some, Option.some.injEq] at hvs'
      rw [hvrr] at hvs'
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hvs'
      exact hvs'.1.symm
    subst hsrc
    have hjseq : js' = js := by
      apply Fin.ext
      have e1 : f.head = ii / 128 := by rw [hfe]
      have e2 : selPlace (Zr p) (h.val + b0) = selPlace (Zr p) (ii / 128 + b0) := rfl
      rw [e1] at hjs'
      rw [e2] at hjs
      omega
    subst hjseq
    refine ⟨by rw [hfe]; exact hsl, ?_⟩
    rw [hval, hav, hHv, pexp_val hb]
    simp only [hfe]
    rfl

end TM.Parse.Slot

#print axioms TM.Parse.Slot.attn_row
