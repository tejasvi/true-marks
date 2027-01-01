/-
TM.Parse.G8.Main: **the gate facts of layers 8 and 9** (`TM.Parse.GateFactsS` for Data.L08.B, featL8, base 0 and for Data.L09.B,
featL9, base 7; part P4 of lemma P) for the true-marks file.

`gateFactsS_gen` derives GateFactsS for a slot layer from the gate theorem of one name unit (`gate_unit_sel`) and the layer's kernel
checks: its literal features (= TM.Parse.featsOf), the flag columns (no anchors, no feature columns), the units (keys, featL8/9,
unit checks), the own checks of the classes, the gate rows' entries (block check), and the gate check of every input row but MARK's
(the table's rows through Models.Qwen3_4B.Table, PYES on YES and GIVEN, row 902 on NO).  `gateFactsS_L08`, `gateFactsS_L09` are the
two instances.  Open, as in TM.Parse.G1.gateFacts1_file: hemb (the host's table is Models.Qwen3_4B.E) and the file's rows of YES,
GIVEN (PYES) and NO (the host's row of 902).
-/
import TM.Parse.G8.UnitS2
import TM.Parse.G8.DataChk
import TM.Parse.G8.Feats8
import TM.Parse.G8.Feats9
import TM.Parse.G8.Units
import TM.Parse.G8.Own
import TM.Parse.G8.Table
import TM.Parse.G1.Main
import TM.Parse.Chk.L08
import TM.Parse.Chk.L09

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.G8

open VC.TB TM

/-! ## The input rows against the name gates -/

theorem pyes_yes : gateRowChk 2560 sets 151670 TM.Parse.PYES = true := by decide +kernel
theorem pyes_given : gateRowChk 2560 sets 151672 TM.Parse.PYES = true := by decide +kernel
theorem no_chk : gateRowChk 2560 sets 151671 (Cert.tblRow Models.Qwen3_4B.chunks 128 902) = true := by decide +kernel

/-- **the input row of every token but MARK passes the name gate check of layers 8 and 9** -/
theorem rowIn_ok (t : Nat) (ht : t < 151936) (hm : t ≠ 151669) : gateRowChk 2560 sets t (TM.Parse.G1.rowIn t) = true := by
  unfold TM.Parse.G1.rowIn
  by_cases hy : t = 151670 ∨ t = 151672
  · rw [if_pos hy]
    rcases hy with rfl | rfl
    · exact pyes_yes
    · exact pyes_given
  · rw [if_neg hy]
    by_cases hn : t = 151671
    · rw [if_pos hn, hn]
      exact no_chk
    · rw [if_neg hn]
      refine gate_row_ok t ht ?_
      simp only [skipNew, List.mem_cons, List.mem_nil_iff, or_false]
      omega

/-- every class token is an ordinary token below 151669 -/
theorem tok_chk : sets.all (fun s => s.2.all fun g => decide (g.tok < 151669)) = true := by decide +kernel

theorem rowIn_cls (s ci : ℕ) (hs : s < 2) (hci : ci < 474) :
    TM.Parse.G1.rowIn (gOf s ci).tok = Cert.tblRow Models.Qwen3_4B.chunks 128 (gOf s ci).tok := by
  have hss : sets.getD s ([], []) ∈ sets := TM.Parse.G1.getD_mem _ _ _ (by simp [sets]; omega)
  have hlen : ci < (sets.getD s ([], [])).2.length := by
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · simp only [sets, List.getD_cons_zero]; show ci < gsP.length; rw [show gsP.length = 474 by decide]; exact hci
    · simp only [sets, List.getD_cons_succ, List.getD_cons_zero]; show ci < gsS.length; rw [show gsS.length = 474 by decide]
      exact hci
  have hg : gOf s ci ∈ (sets.getD s ([], [])).2 := TM.Parse.G1.getD_mem _ _ _ hlen
  have h := List.all_eq_true.mp (List.all_eq_true.mp tok_chk _ hss) _ hg
  simp only [decide_eq_true_eq] at h
  unfold TM.Parse.G1.rowIn
  rw [if_neg (by omega), if_neg (by omega)]

/-! ## The gate rows of layers 8 and 9 (the block checks) -/

theorem ns1 : Sz2 TM.Parse.G1.Ns0 2560 := ⟨by norm_num, by simp [TM.Parse.G1.Ns0]⟩
theorem ns2 : Sz2 TM.Parse.G1.Ns0 (2 * 64) := ⟨by norm_num, by simp [TM.Parse.G1.Ns0]⟩
theorem wsq : Sh2 TM.Parse.G1.Ws0 (Fin 32 × HD 64) (Fin 2560) :=
  ⟨by simp, by simp [TM.Parse.G1.Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
theorem wsk : Sh2 TM.Parse.G1.Ws0 (Fin 8 × HD 64) (Fin 2560) :=
  ⟨by simp, by simp [TM.Parse.G1.Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
theorem wso : Sh2 TM.Parse.G1.Ws0 (Fin 2560) (Fin 32 × HD 64) :=
  ⟨by simp [HD, Fintype.card_prod, Fintype.card_fin], by simp [TM.Parse.G1.Ws0, HD, Fintype.card_prod, Fintype.card_fin]⟩
theorem wsg : Sh2 TM.Parse.G1.Ws0 (Fin 9728) (Fin 2560) := ⟨by simp, by simp [TM.Parse.G1.Ws0]⟩
theorem wsd : Sh2 TM.Parse.G1.Ws0 (Fin 2560) (Fin 9728) := ⟨by simp, by simp [TM.Parse.G1.Ws0]⟩

theorem blk8_g (j : Fin 9728) (c : Fin 2560) : (Cert.bentry Data.L08.B.g Models.Qwen3_4B.vq j.val c.val).fin :=
  (TM.Parse.Chk.L08.block_ok ns1 ns2 wsq wsk wso wsg wsd).g j c
theorem blk8_gb (j : Fin 9728) : ∑ c : Fin 2560, |(Cert.bentry Data.L08.B.g Models.Qwen3_4B.vq j.val c.val).val| ≤ 2 ^ 83 :=
  (TM.Parse.Chk.L08.block_ok ns1 ns2 wsq wsk wso wsg wsd).gb j
theorem blk9_g (j : Fin 9728) (c : Fin 2560) : (Cert.bentry Data.L09.B.g Models.Qwen3_4B.vq j.val c.val).fin :=
  (TM.Parse.Chk.L09.block_ok ns1 ns2 wsq wsk wso wsg wsd).g j c
theorem blk9_gb (j : Fin 9728) : ∑ c : Fin 2560, |(Cert.bentry Data.L09.B.g Models.Qwen3_4B.vq j.val c.val).val| ≤ 2 ^ 83 :=
  (TM.Parse.Chk.L09.block_ok ns1 ns2 wsq wsk wso wsg wsd).gb j

/-! ## The gate facts of a slot layer -/

theorem sel_len (s : ℕ) : (selCols.getD s []).length ≤ 32 := by
  by_cases hs : s < selCols.length
  · rw [List.getD_eq_getElem _ _ hs]
    have h := List.all_eq_true.mp sel_len_chk _ (List.getElem_mem hs)
    simpa using h
  · rw [List.getD_eq_default _ _ (by omega)]
    simp

/-- **GateFactsS for a slot layer** from its kernel checks -/
theorem gateFactsS_gen (B : Cert.BlockData) (tbl : List (ℕ × ℕ × ℕ)) (base : ℕ) (hbase : base ≤ 7) (fL : List FeatCol)
    (fH : List (List FeatCol)) (us : List (UnitG × ℕ × ℕ))
    (hfeats : (featsOf B).map TM.Parse.G1.toCol = fL)
    (hfH : fH = (List.range 7).map fun h => fL.filter fun f => f.head == h)
    (hfc : fL.all (fun f => decide (f.col ∉ anc) && decide (f.oe ≤ -45) && decide (f.head ≤ 6)) = true)
    (hvFc : fL.all (fun f => Cert.fld Models.Qwen3_4B.vq f.col % 32768 == 0) = true)
    (hflFc : (List.range 7).all (fun h => ((selCols.getD (h + base) []).take 31).all fun c =>
      fL.all fun f => decide (f.col ≠ c)) = true)
    (hkeys : us.map (fun t => t.1.k) = List.range 3318)
    (hfeat : us.map (fun t => (t.1.k, t.1.head + base, (gOf t.2.1 t.2.2).tok)) = tbl)
    (hheads : us.all (fun t => decide (t.1.head ≤ 6)) = true)
    (hsets : us.all (fun t => decide (t.2.1 < sets.length) && decide (t.2.2 < (sets.getD t.2.1 ([], [])).2.length)) = true)
    (hanch : us.all (fun t => decide (t.1.anch = anchOf t.2.1 t.2.2)) = true)
    (hunits : us.all (fun t => unitChkS B.g anc (fH.getD t.1.head []) (colsOf t.2.1) (gOf t.2.1 t.2.2) t.1
      (flagE (t.1.head + base))) = true)
    (hsrc : (List.range 7).all (fun h => decide (((fH.getD h []).map (·.src)).Nodup)) = true)
    (hgfin : ∀ (j : Fin 9728) (c : Fin 2560), (Cert.bentry B.g Models.Qwen3_4B.vq j.val c.val).fin)
    (hgsz : ∀ j : Fin 9728, ∑ c : Fin 2560, |(Cert.bentry B.g Models.Qwen3_4B.vq j.val c.val).val| ≤ 2 ^ 83)
    (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    GateFactsS B tbl base host rowE := by
  intro K eps base' Tmax Pmax Ws Ns hK heps hd hsh T x y1 p ordAt tokAt z hin hp hz0 hzb hsel hx0 hord j hj
  classical
  obtain ⟨s0, tk, hmem⟩ := hj
  rw [← hfeat] at hmem
  obtain ⟨t, ht, htj⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at htj
  obtain ⟨hk, -, -⟩ := htj
  have hkF : t.1.k < 9728 := by rw [hk]; exact j.isLt
  have hhead : t.1.head ≤ 6 := by
    have h := List.all_eq_true.mp hheads t ht
    simpa using h
  have hselt := hsel (t.1.head + base) (by omega) (by omega)
  have hmemF : ∀ f ∈ featsOf B, TM.Parse.G1.toCol f ∈ fL := fun f hf => by
    rw [← hfeats]; exact List.mem_map_of_mem hf
  have hfo : ∀ f ∈ featsOf B, f.oe ≤ -45 := by
    intro f hf
    have h := List.all_eq_true.mp hfc _ (hmemF f hf)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  have hvF : ∀ f ∈ featsOf B, Cert.fld Models.Qwen3_4B.vq f.col % 32768 = 0 := by
    intro f hf
    have h := List.all_eq_true.mp hvFc _ (hmemF f hf)
    simpa using h
  have hvA : ∀ a ∈ anc, Cert.fld Models.Qwen3_4B.vq a % 32768 = 0 := fun a ha => by
    have h1 := List.all_eq_true.mp TM.Parse.G1.chk_vA a ha
    simpa using h1
  have hflA : ∀ c ∈ (selCols.getD (t.1.head + base) []).take 31, c ∉ anc := by
    intro c hc
    have h1 := List.all_eq_true.mp flagA_chk (t.1.head + base) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 c hc
    simpa using h2
  have hflF : ∀ c ∈ (selCols.getD (t.1.head + base) []).take 31, ∀ f ∈ featsOf B, f.col ≠ c := by
    intro c hc f hf
    have h1 := List.all_eq_true.mp hflFc t.1.head (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 c hc
    have h3 := List.all_eq_true.mp h2 _ (hmemF f hf)
    exact of_decide_eq_true h3
  have hsubU : ∀ f ∈ fH.getD t.1.head [], f ∈ (featsOf B).map TM.Parse.G1.toCol := by
    intro f hf
    rw [hfH] at hf
    obtain ⟨L, hL, hfL⟩ := TM.Parse.G1.getD_sub _ _ f hf
    obtain ⟨h', -, rfl⟩ := List.mem_map.mp hL
    rw [hfeats]
    exact (List.mem_filter.mp hfL).1
  have hchk := List.all_eq_true.mp hunits t ht
  have hs := List.all_eq_true.mp hsets t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  have hs2 : t.2.1 < 2 := by simpa [sets] using hs.1
  have hci : t.2.2 < 474 := by
    have h := hs.2
    rcases (by omega : t.2.1 = 0 ∨ t.2.1 = 1) with h0 | h1
    · rw [h0] at h; simpa [sets, show gsP.length = 474 by decide] using h
    · rw [h1] at h; simpa [sets, show gsS.length = 474 by decide] using h
  have hanc_eq : t.1.anch = anchOf t.2.1 t.2.2 := by
    have h := List.all_eq_true.mp hanch t ht
    simpa using h
  obtain ⟨hownc, hbrkc⟩ := own_cls t.2.1 t.2.2 hs2 hci
  rw [← rowIn_cls t.2.1 t.2.2 hs2 hci] at hownc hbrkc
  have hown' : ownChkS (TM.Parse.G1.rowIn (gOf t.2.1 t.2.2).tok) (colsOf t.2.1) (gOf t.2.1 t.2.2) t.1.anch
      (ownCls t.2.1 t.2.2) = true := by
    rw [hanc_eq]; exact hownc
  have hx : ∀ js, ordAt js → ∀ c, x js c = Cert.rowE (TM.Parse.G1.rowIn (tokAt js).val) 2560 c := by
    intro js hjs c
    obtain ⟨hm, hxe⟩ := hx0 js hjs
    rw [hxe, TM.Parse.G1.inRow_eq host rowE hemb hyes hgiven hno _ hm]
  have hgok : ∀ js, ordAt js → (gOf t.2.1 t.2.2).tok ≠ (tokAt js).val →
      gsum (TM.Parse.G1.rowIn (tokAt js).val) (colsOf t.2.1) (gOf t.2.1 t.2.2) /
        rho eps (Cert.rowE (TM.Parse.G1.rowIn (tokAt js).val) 2560) ≤ ((gOf t.2.1 t.2.2).bs : ℝ) / 2 ^ 40 := by
    intro js hjs htok
    have hm : (tokAt js).val ≠ 151669 := fun h => (hx0 js hjs).1 (Fin.ext h)
    have hrc := rowIn_ok (tokAt js).val (tokAt js).isLt hm
    have hss : sets.getD t.2.1 ([], []) ∈ sets := TM.Parse.G1.getD_mem _ _ _ hs.1
    have hg : gOf t.2.1 t.2.2 ∈ (sets.getD t.2.1 ([], [])).2 := TM.Parse.G1.getD_mem _ _ _ hs.2
    exact gateRowChk_sound (by norm_num) (by norm_num) hrc (le_of_eq heps.symm) _ hss _ hg htok
      (idx_of_chk TM.Parse.G8.idx_chk _ hss _ hg)
  have hw83 : ∑ c : Fin 2560, |(Cert.bentry B.g Models.Qwen3_4B.vq t.1.k c.val).val| ≤ (2:ℝ) ^ (83:ℤ) := by
    have h := hgsz ⟨t.1.k, hkF⟩
    have e : (2:ℝ) ^ (83:ℤ) = 2 ^ 83 := by norm_num
    rw [e]
    exact h
  have hsrcU : ((fH.getD t.1.head []).map (·.src)).Nodup := by
    have h := List.all_eq_true.mp hsrc t.1.head (List.mem_range.mpr (by omega))
    simpa using h
  have hmk : markChk (gOf t.2.1 t.2.2) = true := by
    have hss : sets.getD t.2.1 ([], []) ∈ sets := TM.Parse.G1.getD_mem _ _ _ hs.1
    have hg : gOf t.2.1 t.2.2 ∈ (sets.getD t.2.1 ([], [])).2 := TM.Parse.G1.getD_mem _ _ _ hs.2
    exact List.all_eq_true.mp (List.all_eq_true.mp mark_chk _ hss) _ hg
  obtain ⟨hf, hor, hiff⟩ := gate_unit_sel hK heps hd hsh x y1 p (featsOf B) base ordAt z hin hzb hp sel_len hord
    Models.Qwen3_4B.vq hvA hvF hz0 hfo B.g (fH.getD t.1.head []) hsubU t.1 (colsOf t.2.1) (gOf t.2.1 t.2.2)
    (ownCls t.2.1 t.2.2) TM.Parse.G1.rowIn (fun js => (tokAt js).val) hselt.1 hselt.2 hflA hflF hchk hown' hbrkc hkF
    hsrcU hmk (fun c => hgfin ⟨t.1.k, hkF⟩ c) hw83 hx hgok
  have hjeq : (⟨t.1.k, hkF⟩ : Fin 9728) = j := Fin.ext hk
  rw [hjeq] at hf hor hiff
  have hgw : (Cert.layerOf B Models.Qwen3_4B.vq 2560 32 8 64 9728).g =
      fun (j : Fin 9728) (c : Fin 2560) => Cert.bentry B.g Models.Qwen3_4B.vq j.val c.val := rfl
  rw [hgw]
  refine ⟨hf, hor, ?_⟩
  rw [hiff]
  constructor
  · rintro ⟨hfl, js, hjs, hjo, htokj⟩
    refine ⟨t.1.head + base, (gOf t.2.1 t.2.2).tok, ?_, hfl, js, hjs, hjo, htokj⟩
    rw [← hfeat]
    exact List.mem_map.mpr ⟨t, ht, by rw [hk]⟩
  · rintro ⟨s', tk', hmem', hfl, js, hjs, hjo, htokj⟩
    rw [← hfeat] at hmem'
    obtain ⟨t', ht', htj'⟩ := List.mem_map.mp hmem'
    simp only [Prod.mk.injEq] at htj'
    obtain ⟨hk', hs', htk'⟩ := htj'
    have hnd : (us.map (fun t => t.1.k)).Nodup := by rw [hkeys]; exact List.nodup_range
    have htt : t' = t := List.inj_on_of_nodup_map hnd ht' ht (by rw [hk', hk])
    subst htt
    rw [← hs'] at hfl hjs
    exact ⟨hfl, js, hjs, hjo, by rw [htokj, ← htk']⟩

/-- **GateFactsS for layer 8** (slots 0..6) -/
theorem gateFactsS_L08 (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    GateFactsS Data.L08.B featL8 0 host rowE :=
  gateFactsS_gen Data.L08.B featL8 0 (by norm_num) featsL8 featsH8 units8 feats8_eq rfl chk_feats8 chk_vF8 flagF8_chk
    keys8_eq feat8_eq heads8_le sets8_chk anch8_chk units8_all srcs8_chk blk8_g blk8_gb
    host rowE hemb hyes hgiven hno

/-- **GateFactsS for layer 9** (slots 7..13) -/
theorem gateFactsS_L09 (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    GateFactsS Data.L09.B featL9 7 host rowE :=
  gateFactsS_gen Data.L09.B featL9 7 (by norm_num) featsL9 featsH9 units9 feats9_eq rfl chk_feats9 chk_vF9 flagF9_chk
    keys9_eq feat9_eq heads9_le sets9_chk anch9_chk units9_all srcs9_chk blk9_g blk9_gb
    host rowE hemb hyes hgiven hno

/-- **the gate facts of P** (TM.Parse.GateFacts: layer 1's class gates and the name gates of layers 8 and 9) for the true-marks
file, given the host's table and the file's rows of YES, GIVEN and NO -/
theorem gateFacts_file (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    GateFacts host rowE :=
  ⟨TM.Parse.G1.gateFacts1_file host rowE hemb hyes hgiven hno, gateFactsS_L08 host rowE hemb hyes hgiven hno,
    gateFactsS_L09 host rowE hemb hyes hgiven hno⟩

end TM.Parse.G8
