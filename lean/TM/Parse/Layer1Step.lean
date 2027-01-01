/-
TM.Parse.Layer1Step: **layer 1 on the whole stream** (P3 piece (2)).  On the input rows of a text (inRows host rowE ts) whose
MARK rows are the file's MARK row and whose other rows meet the table conditions (TableOK), layer 1 keeps every other row bit for
bit (the joint quiet lemma) and leaves every MARK row in integer form with the chain's first row zAt Bs (winAt ts j) 1
(`step1`): the class gates by GateFacts1 (P4), the heads by the profile numbers (HInst1.NumsAll), the rest by TM.Parse.Layer1.
-/
import TM.Parse.Layer1
import TM.Parse.Chk.L01

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Layer1

open Cert TM TM.Parse TM.Parse.Lay1 TM.Parse.Chk.L1M Models.Qwen3_4B

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the chain's first integer row** is layer 1's model output -/
theorem zAt1_eq {Bs : ℕ → BlockData} (hB0 : Bs 0 = Data.L01.B) (win : ℕ → ℕ) (c : Nat) (hc : c < 2560) :
    zAt Bs win 1 c = z1Of (fired1 win) c := by
  have h0 : zAt Bs win 0 = fun _ => 0 := rfl
  show (if c < 2560 then ⌊stepI (Bs 0) (zAt Bs win 0) (firedAt win 0 (zAt Bs win 0)) c⌋ else 0) = _
  rw [if_pos hc, h0, hB0]
  have hf : firedAt win 0 (fun _ => (0:ℤ)) = fired1 win := rfl
  rw [hf]
  unfold stepI
  rw [outI1]
  unfold z1Of
  split_ifs with hF
  · simp
  · cases restOf Data.L01.B.dn c with
    | none => simp
    | some rest =>
      simp only [Int.cast_zero, zero_add]
      rw [show (2:ℚ) ^ 14 * ((firedCount (fired1 win) rest : ℚ) / 2 ^ 14) = (firedCount (fired1 win) rest : ℚ) by
        field_simp]
      exact Int.floor_intCast _

/-- the file's MARK row in the anchor form of the joint reading layer -/
theorem mark_row {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hmark : ∀ c : Fin dq, rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16) (c : Fin 2560) :
    inRow host rowE q4.MARK c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16 := by
  have hnew : q4.isNew q4.MARK := Or.inl rfl
  unfold inRow
  rw [if_pos hnew, hmark c]
  have e : (c.val ∈ Q4.anchors) ↔ (c ∈ KeyInst1.ancF) := by
    rw [ancF_iff]; exact Iff.rfl
  by_cases h : c ∈ KeyInst1.ancF
  · rw [if_pos (e.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

set_option maxHeartbeats 4000000 in
/-- **layer 1 on the stream of a text** -/
theorem step1 {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hK : K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns) (heps : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ))
    (hE : K.EqRowsW Ws Tmax) (hd : Sz2 Ns 2560) (hm : Sz2 Ns 128) (hsq : Sh2 Ws (Fin 32 × HD 64) (Fin 2560))
    (hsk : Sh2 Ws (Fin 8 × HD 64) (Fin 2560)) (hso : Sh2 Ws (Fin 2560) (Fin 32 × HD 64))
    (hsg : Sh2 Ws (Fin 9728) (Fin 2560)) (hsd : Sh2 Ws (Fin 2560) (Fin 9728))
    (hmark : ∀ c : Fin dq, rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hgrp : host.grp = grp4) (hG1 : GateFacts1 host rowE) (hN : HInst1.NumsAll)
    (hT : TableOK (inRow host rowE) (fun t => ¬ t = q4.MARK) eps (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (Cert.rowE tqZ 2560))
    {Bs : ℕ → BlockData} (hB0 : Bs 0 = Data.L01.B)
    {T : ℕ} (hT4 : T ≤ 4096) (hTm : T ≤ Tmax) (hPm : 4096 ≤ Pmax) (ts : Fin T → Fin Vq)
    (h32 : ∀ j, ts j = q4.MARK → 32 ≤ j.val) :
    StreamInv vq (inRow host rowE) (fun t => t = q4.MARK) ts (fun j => zAt Bs (winAt ts j.val) 1)
      (K.layer host.grp A (inRows host rowE ts)) := by
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have heps' : eps = 1 / 1000000 := by rw [heps]; norm_num
  set x := inRows host rowE ts with hxdef
  have hx : ∀ j, x j = inRow host rowE (ts j) := fun j => rfl
  have hmk : ∀ j, ts j = q4.MARK → ∀ c, x j c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16 := by
    intro j hj c; rw [hx j, hj]; exact mark_row hmark c
  have hxb : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := by
    intro j c
    by_cases hj : ts j = q4.MARK
    · rw [hmk j hj c]
      split_ifs
      · exact ⟨bv_one.1, by rw [bv_one.2]; norm_num⟩
      · exact ⟨by decide, by rw [val_zero16]; norm_num⟩
    · rw [hx j]
      obtain ⟨h1, -, h3, -⟩ := hT.emb (ts j) hj c
      exact ⟨h1, h3⟩
  have hB1 := TM.Parse.Chk.L01.block_ok hd hm hsq hsk hso hsg hsd
  have hβ : ((Data.L01.B.bN : ℝ) / Data.L01.B.bD) ≤ 2 ^ 20 := by
    show ((5120 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ 2 ^ 20; norm_num
  have hKv : (456:ℝ) ≤ (Kh : ℝ) / 2 ^ 64 := by
    unfold Kh; norm_num [Kn]
  have hgrp' : ∀ h : Fin 32, (host.grp h).val = h.val / 4 := by intro h; rw [hgrp]; rfl
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj c hc => ?_, fun j hj c hc => ?_⟩
  · -- other rows: kept bit for bit
    have hq := layer_quiet2 (qk := true) (grp := host.grp) hK.toOk2 heps0 (quiet_of_ok heps0 hT hB1) x (ts j) j hTm hxb
      (hx j) hj
    rw [← hx j]
    exact hq
  · -- a MARK row
    have hp32 := h32 j hj
    have hrow : ∀ j' : Fin T, j' ≤ j → Attn1.RowAt ((Kh : ℝ) / 2 ^ 64) eps x j' := by
      intro j' _
      by_cases hm' : ts j' = q4.MARK
      · exact Or.inl (hmk j' hm')
      · right
        refine ⟨fun c => ?_, ?_⟩
        · rw [hx j']; exact hT.emb (ts j') hm' c
        · rw [hx j']; exact hT.veto (ts j') hm'
    have hord : ∀ js, js ≤ j → (fun js => ts js ≠ q4.MARK) js → Attn1.OrdRow (x js) := by
      intro js _ hjs c; rw [hx js]; exact hT.emb (ts js) hjs c
    have hmk' : ∀ js, js ≤ j → ¬ (fun js => ts js ≠ q4.MARK) js →
        ∀ c, x js c = if c ∈ KeyInst1.ancF then bv 16256 else 0#16 := by
      intro js _ hjs c; exact hmk js (by simpa using hjs) c
    have hin := (attn1_at hK heps hE hd hm hsq hsk hso hB1 hβ hN host.grp hgrp' hT4 hTm hPm x j hp32 hxb hKv hrow
      (hmk j hj) (fun js => ts js ≠ q4.MARK) hord hmk').2
    have hg : ∀ j' : Fin 9728, CM1.testBit j'.val = true →
        (K.lin A.g (K.norm A.n2 (K.res x (K.attnPart host.grp A x))) j j').fin ∧
        ((K.lin A.g (K.norm A.n2 (K.res x (K.attnPart host.grp A x))) j j').val = 128 ∧
            fired1 (winAt ts j.val) j'.val = true ∨
         (K.lin A.g (K.norm A.n2 (K.res x (K.attnPart host.grp A x))) j j').val ≤ -128 ∧
            fired1 (winAt ts j.val) j'.val = false) := by
      intro j' hj'
      have hcl : ∃ pl t, (j'.val, pl, t) ∈ featL1 := by
        rw [← cm_eq, testBit_maskOf] at hj'
        obtain ⟨e, he, hej⟩ := List.mem_map.mp hj'
        obtain ⟨a, pl, t⟩ := e
        exact ⟨pl, t, by simp only at hej; rw [← hej]; exact he⟩
      obtain ⟨h1, h2, h3⟩ := hG1 K eps 1000000 Tmax Pmax Ws Ns hK heps' hd hsg T x (K.res x (K.attnPart host.grp A x)) j
        (fun js => ts js ≠ q4.MARK) ts hin hp32 (fun js hjs => ⟨hjs, hx js⟩)
        (fun js _ c => ⟨(hxb js c).1, (hxb js c).2.trans (by norm_num)⟩) j' hcl
      have hiff := fires1_iff ts j hp32 j'.val
      refine ⟨h1, ?_⟩
      rcases h2 with h128 | hle
      · left
        refine ⟨h128, hiff.mpr (h3.mp h128)⟩
      · right
        refine ⟨hle, ?_⟩
        cases hfj : fired1 (winAt ts j.val) j'.val with
        | false => rfl
        | true =>
          have := h3.mpr (hiff.mp hfj)
          rw [this] at hle; norm_num at hle
    have hI := layer1_mark hK heps hE hd hm hsq hsk hso hsg hsd hB1 hβ hN host.grp hgrp' hT4 hTm hPm x j hp32 hxb hKv hrow
      (hmk j hj) (fun js => ts js ≠ q4.MARK) hord hmk' hg
    have hz : (fun c : Fin 2560 => z1Of (fired1 (winAt ts j.val)) c.val) =
        (fun c : Fin 2560 => zAt Bs (winAt ts j.val) 1 c.val) := by
      funext c; rw [zAt1_eq hB0 _ c.val c.isLt]
    rw [hz] at hI
    exact hI
  · -- the veto's support
    rw [zAt1_eq hB0 _ c.val c.isLt]
    exact z1Of_veto _ c.val hc
  · -- beyond the width
    show (if c < 2560 then _ else 0) = 0
    rw [if_neg (by omega)]

end TM.Parse.Layer1
