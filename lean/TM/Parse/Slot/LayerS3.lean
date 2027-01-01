/-
TM.Parse.Slot.LayerS3: **the slot layer's output at a MARK row** (`layer_mark`): the MARK row in integer form with the next
integer row of the chain.
-/
import TM.Parse.Slot.LayerS2

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM TM.Parse NetSem2.M3 M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- the model's output at an anchor is 0: no down row has an anchor as its index -/
theorem outI_ancT {B : BlockData} {vq : Nat} (hM : MlpData B vq) (hDn : DnData B vq) (z : ℕ → ℤ) (fired : ℕ → Bool)
    {c : ℕ} (hc : c ∈ anc) : outI B z fired c = 0 := by
  have hf : B.dn.find? (fun r => r.i == c) = none := by
    rw [List.find?_eq_none]
    intro rd hmem heq
    have h1 : rd.i = c := beq_iff_eq.mp heq
    have hoff := List.all_eq_true.mp hDn.off rd hmem
    by_cases hch : c ∈ hcols B
    · exact hM.hca c hch hc
    · have hcc : (hcols B).contains rd.i = false := by
        rw [h1]; cases h' : (hcols B).contains c with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp h') hch
      rw [hcc, Bool.false_or, Bool.and_eq_true] at hoff
      have hok := hoff.1
      unfold dnRowOK at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hna⟩, _⟩, _⟩, _⟩, _⟩ := hok
      rw [h1] at hna
      have : anc.contains c = true := List.contains_iff_mem.mpr hc
      rw [this] at hna; exact absurd hna (by decide)
  unfold outI
  rw [restOf_none hf]

set_option maxHeartbeats 16000000 in
/-- **the slot layer's output at a MARK row** is the MARK row in integer form with the next integer row -/
theorem layer_mark (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) {B : BlockData} {tbl : List (Nat × Nat × Nat)} {b0 : ℕ}
    (hD : KeyData B) (hQ : QueryData B b0) (hC : CopyData B) (hM : MlpData B vq) (hDn : DnData B vq) (hTb : TblData B tbl)
    (cqhat : (List.range 32).all (fun j => chkNorm1 (Q1.qraw.getD j []) (Q1.qhat.getD j []) (Q1.Rq.getD j 0)) = true)
    (cqy : (List.range 32).all (fun j => chkKey1 Q1.qnL (Q1.qhat.getD j []) (Q1.qy.getD j [])) = true) (hN : LibNums)
    {β Kv0 : ℝ} {thr0 : Fin 2560 → B16} (hB : BlockOKX Ws Ns (AL B) β (vecV vq 2560) Kv0 thr0 24) (hβ : β ≤ 2 ^ 20)
    (grp : Fin 32 → Fin 8) (hgrp : ∀ h : Fin 32, (grp h).val = h.val / 4)
    (host : Net Vq dq Hq Gq mq Fq) (rowN : Fin Vq → Fin dq → B16) (hG : GateFactsS B tbl b0 host rowN)
    {Kv : ℝ} (hT : TableOK (inRow host rowN) (fun t => ¬ t = q4.MARK) eps (vecV vq 2560) Kv (Cert.rowE TM.Parse.tqZ 2560))
    (hKv : 456 ≤ Kv) {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax) {ts : Fin T → Fin Vq}
    {Zr : Fin T → ℕ → ℤ} {x : Fin T → Fin 2560 → B16}
    (hx : StreamInv vq (inRow host rowN) (fun t => t = q4.MARK) ts Zr x)
    (p : Fin T) (hp : ts p = q4.MARK) (h32 : 32 ≤ p.val)
    (hsel : ∀ s, b0 ≤ s → s < b0 + 7 → SelOK (Zr p) s) (hhc : ∀ c ∈ hcols B, Zr p c = 0)
    {Zr' : Fin T → ℕ → ℤ} (hreg : Regime B vq (Zr p) (firedS tbl (winAt ts p.val) (Zr p)) (Zr' p)) :
    IntRow (K.layer grp (AL B) x p) (fun c => Zr' p c.val) := by
  have heps2 : eps = 1 / 1000000 := by rw [heps]; norm_num
  set y1 := K.res x (K.attnPart grp (AL B) x) with hy1
  have hrow := fun c => attn_row hK heps hE hD hQ hC cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h32 hsel hhc c
  have hNR := nrow_slot hK heps hE hD hQ hC cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h32 hsel hhc
  have hNI := norm_slot hK heps hE hD hQ hC cqhat cqy hN hB hβ grp hgrp hT hKv hT4 hTm hPm hx p hp h32 hsel hhc
  have hxp := hx.marks p hp
  have hzN : zN (fun c : Fin 2560 => Zr p c.val) = Zr p := zN_eq (hx.wide p hp)
  have hzv : ∀ c : Fin 2560, fld vq c.val % 32768 ≠ 0 → (fun c : Fin 2560 => Zr p c.val) c = 0 :=
    fun c hc => hx.veto p hp c hc
  have hreg' : Regime B vq (zN (fun c : Fin 2560 => Zr p c.val)) (firedS tbl (winAt ts p.val) (Zr p)) (Zr' p) := by
    rw [hzN]; exact hreg
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  -- the name gates (GateFactsS), their firing the model's
  have hgate : ∀ j : Fin 9728, readsHead B j.val = true →
      (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).fin ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ∨
        (K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val ≤ -128) ∧
      ((K.lin (layerOf B vq 2560 32 8 64 9728).g (K.norm (fun _ => bv 16256) y1) p j).val = 128 ↔
        firedS tbl (winAt ts p.val) (Zr p) j.val = true) := by
    intro j hrh
    have hj : ∃ s t, (j.val, s, t) ∈ tbl := by
      obtain ⟨rg, hfg⟩ := restOf_isSome (by
        unfold readsHead at hrh
        cases h : restOf B.g j.val with
        | none => rw [h] at hrh; simp at hrh
        | some _ => rfl)
      have h1 := List.all_eq_true.mp hTb.heads rg (find_mem hfg)
      rw [← readsHead_of hfg, find_i hfg, hrh] at h1
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨e, he, hej⟩ := h1
      exact ⟨e.2.1, e.2.2, by rw [← hej]; exact he⟩
    obtain ⟨g1, g2, g3⟩ := hG K eps 1000000 Tmax Pmax Ws Ns hK heps2 hB.dsz hB.sg T x y1 p
      (fun js => ts js ≠ q4.MARK) ts (Zr p) hNI h32
      (fun c hc => by
        by_cases hlt : c < 2560
        · exact hx.veto p hp ⟨c, hlt⟩ hc
        · exact hx.wide p hp c (by omega))
      (fun c => by
        by_cases hlt : c < 2560
        · exact (hxp.small ⟨c, hlt⟩).trans (by norm_num)
        · rw [hx.wide p hp c (by omega)]; norm_num)
      (fun s h1 h2 => hsel s h1 h2)
      (fun js hjs => ⟨hjs, hx.others js hjs⟩)
      (fun js _ c => ⟨(hxb js c).1, (hxb js c).2.trans (by norm_num)⟩) j hj
    refine ⟨g1, g2, ?_⟩
    rw [g3]
    exact fires_iff hTb ts (Zr p) p (fun s => (selPlace_le32 _ _).trans h32) j.val hj
  -- the MLP
  have hmlp := fun c => mlp_modelT hK hB.sg hB.sd hM hDn hB.g TM.Parse.vq_anc hB.dn (K.norm (fun _ => bv 16256) y1) y1 p
    hNR hzv hreg' hgate c
  rw [hzN] at hmlp
  have hout : ∀ c : Fin 2560, (K.layer grp (AL B) x p c).fin ∧
      (K.layer grp (AL B) x p c).val = (if c.val ∈ anc then 1 else (Zr' p c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) := by
    intro c
    obtain ⟨hmf, hmv1, hmv2⟩ := hmlp c
    have hmf' : (K.mlpPart (AL B) y1 p c).fin := hmf
    by_cases hch : c.val ∈ hcols B
    · -- the copy cancels
      have hca : c.val ∉ anc := hM.hca c.val hch
      have hz' : Zr' p c.val = 0 := by
        have hst := hreg.step c.val c.isLt
        unfold stepI at hst
        rw [outI_hc hM hDn (Zr p) (firedS tbl (winAt ts p.val) (Zr p)) hch, hhc c.val hch] at hst
        have : ((Zr' p c.val : ℤ) : ℚ) = 0 := by rw [hst]; simp
        exact_mod_cast this
      have hsum : (y1 p c).val + (K.mlpPart (AL B) y1 p c).val = 0 := by
        show (y1 p c).val + (K.lin (AL B).dn (K.hidden (AL B) (K.norm (fun _ => bv 16256) y1)) p c).val = 0
        rw [hmv2 hch]; ring
      have hr : IsRound ((y1 p c).val + (K.mlpPart (AL B) y1 p c).val) (K.layer grp (AL B) x p c) :=
        hK.add_ok (fun i : Fin T × Fin 2560 => y1 i.1 i.2) (fun i => K.mlpPart (AL B) y1 i.1 i.2) (p, c) ((hrow c).1) hmf'
          (by rw [hsum]; norm_num)
      rw [hsum] at hr
      refine ⟨hr.fin, ?_⟩
      rw [if_neg hca, hz', hr.zero]; simp
    · have hyx := (hrow c).2.1 hch
      have hmv : (K.mlpPart (AL B) y1 p c).val = ((outI B (Zr p) (firedS tbl (winAt ts p.val) (Zr p)) c.val : ℚ) : ℝ) :=
        hmv1 hch
      have h14 : (2:ℝ) ^ (-14:ℤ) = 1 / 16384 := by norm_num
      have hsum : (y1 p c).val + (K.mlpPart (AL B) y1 p c).val =
          (if c.val ∈ anc then 1 else (Zr' p c.val : ℝ) * (2:ℝ) ^ (-14:ℤ)) := by
        rw [hmv, hyx]
        by_cases hc : c.val ∈ anc
        · rw [if_pos hc, outI_ancT hM hDn _ _ hc, hxp.at_anc c hc]; simp
        · rw [if_neg hc, hxp.at_code c hc]
          have hst := hreg.step c.val c.isLt
          unfold stepI at hst
          have hq : outI B (Zr p) (firedS tbl (winAt ts p.val) (Zr p)) c.val =
              ((Zr' p c.val : ℚ) - (Zr p c.val : ℚ)) / 2 ^ 14 := by
            rw [hst]; ring
          rw [hq, h14]; push_cast; ring
      have hbd : |(y1 p c).val + (K.mlpPart (AL B) y1 p c).val| ≤ (2:ℝ) ^ (120:ℤ) := by
        rw [hsum]
        split_ifs with hc
        · rw [abs_one]; norm_num
        · have hzR : |(Zr' p c.val : ℝ)| ≤ 256 := by exact_mod_cast (hreg.small c.val c.isLt).1
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-14:ℤ))]
          calc |(Zr' p c.val : ℝ)| * (2:ℝ) ^ (-14:ℤ) ≤ 256 * (2:ℝ) ^ (-14:ℤ) := by gcongr
            _ ≤ (2:ℝ) ^ (120:ℤ) := by norm_num
      have hr : IsRound ((y1 p c).val + (K.mlpPart (AL B) y1 p c).val) (K.layer grp (AL B) x p c) :=
        hK.add_ok (fun i : Fin T × Fin 2560 => y1 i.1 i.2) (fun i => K.mlpPart (AL B) y1 i.1 i.2) (p, c) ((hrow c).1) hmf' hbd
      refine ⟨hr.fin, ?_⟩
      by_cases hc : c.val ∈ anc
      · rw [if_pos hc]
        have h1 := hr.of_int 1 0 (by norm_num) (by norm_num) (by norm_num) (by rw [hsum, if_pos hc]; norm_num)
        rw [h1]; norm_num
      · rw [if_neg hc]
        exact hr.of_int (Zr' p c.val) (-14) (hreg.small c.val c.isLt).1 (by norm_num) (by norm_num) (by rw [hsum, if_neg hc])
  refine ⟨fun c => (hout c).1, fun c hc => by rw [(hout c).2, if_pos hc], fun c hc => by rw [(hout c).2, if_neg hc],
    fun c => (hreg.small c.val c.isLt).1, ?_⟩
  rw [TM.Parse.restSq_int (z' := Zr' p) (fun c hc => by rw [(hout c).2, if_neg hc])]
  have hbR : (sqI (Zr' p) : ℝ) ≤ 9556302 := by exact_mod_cast hreg.budget
  calc (sqI (Zr' p) : ℝ) * (2:ℝ) ^ (-28:ℤ) ≤ 9556302 * (2:ℝ) ^ (-28:ℤ) := by gcongr
    _ ≤ 356 / 10000 := by norm_num

end TM.Parse.Slot

#print axioms TM.Parse.Slot.layer_mark
