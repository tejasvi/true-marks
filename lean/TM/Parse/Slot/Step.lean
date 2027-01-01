/-
TM.Parse.Slot.Step: **P3 piece (3): a slot layer keeps the stream invariant** (`step_slot`), in the form of TM.Parse.step_noh
and of TM.Parse.LemmaP's `SlotStepP`: every row of a token other than MARK is kept bit for bit (TM.Gen.layer_quiet2X', the
layer's block conditions are BlockOKX with X = 24), and every MARK row goes to the MARK row in integer form with the next integer
row (TM.Parse.Slot.layer_mark).  The data checks of the layer (KeyData, QueryData, CopyData, MlpData, DnData, TblData) are
hypotheses here; TM.Parse.Slot.Inst8 / Inst9 prove them for layers 8 and 9 by the kernel.
-/
import TM.Parse.Slot.LayerS3

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse.Slot

open Cert TM TM.Parse NetSem2.M3 M6att R1 Models.Qwen3_4B TM.Gen

variable {K : Kernel} {eps : ℝ} {Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- **the data of a slot layer**: the kernel checks of its rows and of its unit table -/
structure SlotData (B : BlockData) (tbl : List (Nat × Nat × Nat)) (b0 : ℕ) : Prop where
  key : KeyData B
  query : QueryData B b0
  copy : CopyData B
  mlp : MlpData B vq
  dn : DnData B vq
  tbl : TblData B tbl

/-- **the slot step of a layer** (the body of TM.Parse.LemmaP.SlotStepP, with LibNums = HInst1.NumsAll) -/
def SlotStepS (B : BlockData) (tbl : List (Nat × Nat × Nat)) (b0 : ℕ) (host : Net Vq dq Hq Gq mq Fq)
    (rowN : Fin Vq → Fin dq → B16) : Prop :=
    ∀ (K : Kernel) (eps : ℝ) (Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ),
      K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns → K.EqRowsW Ws Tmax → eps = 1 / 1000000 →
      Sz2 Ns 2560 → Sz2 Ns 128 → Sh2 Ws (Fin 32 × HD 64) (Fin 2560) → Sh2 Ws (Fin 8 × HD 64) (Fin 2560) →
      Sh2 Ws (Fin 2560) (Fin 32 × HD 64) → Sh2 Ws (Fin 9728) (Fin 2560) → Sh2 Ws (Fin 2560) (Fin 9728) →
      host.grp = TM.grp4 → LibNums → GateFactsS B tbl b0 host rowN →
      TableOK (inRow host rowN) (fun t => ¬ t = q4.MARK) eps (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (Cert.rowE tqZ 2560) →
      ∀ (T : ℕ) (ts : Fin T → Fin Vq), T ≤ Tmax → T ≤ 4096 → 4096 ≤ Pmax → (∀ j, ts j = q4.MARK → 32 ≤ j.val) →
      ∀ (Zr Zr' : Fin T → ℕ → ℤ) (x : Fin T → Fin 2560 → B16),
        StreamInv vq (inRow host rowN) (fun t => t = q4.MARK) ts Zr x →
        (∀ j, ts j = q4.MARK → ∀ s, b0 ≤ s → s < b0 + 7 → SelOK (Zr j) s) →
        (∀ j, ts j = q4.MARK → Regime B vq (Zr j) (firedS tbl (winAt ts j.val) (Zr j)) (Zr' j)) →
        (∀ j, ts j = q4.MARK → ∀ c, 2560 ≤ c → Zr' j c = 0) →
        (∀ j, ts j = q4.MARK → ∀ c ∈ hcols B, Zr j c = 0) →
        StreamInv vq (inRow host rowN) (fun t => t = q4.MARK) ts Zr' (K.layer host.grp (layerOf B vq 2560 32 8 64 9728) x)

set_option maxHeartbeats 16000000 in
/-- **P3 piece (3): a slot layer keeps the stream invariant**, with the next integer rows -/
theorem step_slot {B : BlockData} {tbl : List (Nat × Nat × Nat)} {b0 : ℕ} (hS : SlotData B tbl b0)
    (cqhat : (List.range 32).all (fun j => chkNorm1 (Q1.qraw.getD j []) (Q1.qhat.getD j []) (Q1.Rq.getD j 0)) = true)
    (cqy : (List.range 32).all (fun j => chkKey1 Q1.qnL (Q1.qhat.getD j []) (Q1.qy.getD j [])) = true)
    {β : ℝ} (hβ : β ≤ 2 ^ 20)
    (hblock : ∀ (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ), Sz2 Ns 2560 → Sz2 Ns (2 * 64) →
      Sh2 Ws (Fin 32 × HD 64) (Fin 2560) → Sh2 Ws (Fin 8 × HD 64) (Fin 2560) → Sh2 Ws (Fin 2560) (Fin 32 × HD 64) →
      Sh2 Ws (Fin 9728) (Fin 2560) → Sh2 Ws (Fin 2560) (Fin 9728) →
      BlockOKX Ws Ns (AL B) β (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (Cert.rowE TM.Parse.tqZ 2560) 24)
    (host : Net Vq dq Hq Gq mq Fq) (rowN : Fin Vq → Fin dq → B16) :
    SlotStepS B tbl b0 host rowN := by
  unfold SlotStepS
  intro K eps Tmax Pmax Ws Ns hK hE heps hd hm hsq hsk hso hsg hsd hgrp hN hG hT T ts hTm hT4 hPm h32 Zr Zr' x hx hsel hreg
    hwide hhc
  have heps' : eps = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ) := by rw [heps]; norm_num
  have heps0 : 0 < eps := by rw [heps]; norm_num
  have hB := hblock Ws Ns hd hm hsq hsk hso hsg hsd
  have hgrp' : ∀ h : Fin 32, (host.grp h).val = h.val / 4 := by intro h; rw [hgrp]; rfl
  have hKv : (456 : ℝ) ≤ (Kh : ℝ) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have : (456 : ℝ) * 2 ^ 64 ≤ (Kh : ℝ) := by
      unfold Kh; norm_num
    exact this
  have hall : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ 2 ^ 20 := fun j c => hx.bound hT j c
  have hQ2 := quiet_of_okX heps0 hT hB
  refine ⟨fun j hm' => ?_, fun j hm' => ?_, fun j hm' c hc => ?_, hwide⟩
  · -- a row of another token: kept bit for bit
    have hq := layer_quiet2X' (grp := host.grp) hK.toOk2 heps0 hQ2 x (ts j) j hTm hall (hx.others j hm') hm'
    rw [hq]; exact hx.others j hm'
  · -- a MARK row
    exact layer_mark hK heps' hE hS.key hS.query hS.copy hS.mlp hS.dn hS.tbl cqhat cqy hN hB hβ host.grp hgrp' host rowN hG hT
      hKv hT4 hTm hPm hx j hm' (h32 j hm') (hsel j hm') (hhc j hm') (hreg j hm')
  · exact (hreg j hm').veto c.val c.isLt hc

end TM.Parse.Slot

#print axioms TM.Parse.Slot.step_slot
