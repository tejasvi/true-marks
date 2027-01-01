/-
TM.Parse.LemmaP: **the assembly of lemma P** (P3 piece (4)).  The nine parse layers of the file (`parseL`, the block data of
TM.Parse.Data.L01 .. L09 as layers) turn the input rows of every text of the shape into a stream with ParseOK, by the stream
invariant (TM.Parse.MarkChain.StreamInv) carried through the layers:
* layer 1: TM.Parse.Layer1.step1 (the reading heads, the class gates, the integer model of layer 1);
* layers 2-7: TM.Parse.step_noh with the block conditions (Chk.L02 .. L07) and the data checks (Chk.Int02 .. Int07);
* layers 8, 9: the slot steps (`SlotStepP`, P3 piece (3));
and at the end the chain's last row gives ParseRow (P5's ChainOK.row).

Hypotheses of `lemmaP` besides the interface's (HostFacts, KernelRules, Shape): P5's LemmaP5 and the head-column fact of the
chain (`HcolsZero`), P4's GateFacts, the profile numbers of the 32 library heads (HInst1.NumsAll, the certificates H0..H31), and
the slot steps of layers 8 and 9.
-/
import TM.Parse.Layer1Step
import TM.Parse.Chk.L02
import TM.Parse.Chk.L03
import TM.Parse.Chk.L04
import TM.Parse.Chk.L05
import TM.Parse.Chk.L06
import TM.Parse.Chk.L07
import TM.Parse.Chk.Int02
import TM.Parse.Chk.Int03
import TM.Parse.Chk.Int04
import TM.Parse.Chk.Int05
import TM.Parse.Chk.Int06
import TM.Parse.Chk.Int07
import TM.Parse.Sem.Chain

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- **the nine parse layers of the file** -/
def parseL : List (Layer dq Hq Gq mq Fq) :=
  [layerOf Data.L01.B vq 2560 32 8 64 9728, layerOf Data.L02.B vq 2560 32 8 64 9728, layerOf Data.L03.B vq 2560 32 8 64 9728,
   layerOf Data.L04.B vq 2560 32 8 64 9728, layerOf Data.L05.B vq 2560 32 8 64 9728, layerOf Data.L06.B vq 2560 32 8 64 9728,
   layerOf Data.L07.B vq 2560 32 8 64 9728, layerOf Data.L08.B vq 2560 32 8 64 9728, layerOf Data.L09.B vq 2560 32 8 64 9728]

/-- **the slot step of layer 8 or 9** (P3 piece (3)): a slot layer keeps the stream invariant, with the next integer rows -/
def SlotStepP (B : BlockData) (tbl : List (Nat × Nat × Nat)) (b0 : ℕ) (host : Net Vq dq Hq Gq mq Fq)
    (rowE : Fin Vq → Fin dq → B16) : Prop :=
  ∀ (K : Kernel) (eps : ℝ) (Tmax Pmax : ℕ) (Ws : Finset (ℕ × ℕ)) (Ns : Finset ℕ),
    K.Ok3 eps 1000000 64 Tmax Pmax Ws Ns → K.EqRowsW Ws Tmax → eps = 1 / 1000000 →
    Sz2 Ns 2560 → Sz2 Ns 128 → Sh2 Ws (Fin 32 × HD 64) (Fin 2560) → Sh2 Ws (Fin 8 × HD 64) (Fin 2560) →
    Sh2 Ws (Fin 2560) (Fin 32 × HD 64) → Sh2 Ws (Fin 9728) (Fin 2560) → Sh2 Ws (Fin 2560) (Fin 9728) →
    host.grp = grp4 → HInst1.NumsAll → GateFactsS B tbl b0 host rowE →
    TableOK (inRow host rowE) (fun t => ¬ t = q4.MARK) eps (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64) (Cert.rowE tqZ 2560) →
    ∀ (T : ℕ) (ts : Fin T → Fin Vq), T ≤ Tmax → T ≤ 4096 → 4096 ≤ Pmax → (∀ j, ts j = q4.MARK → 32 ≤ j.val) →
    ∀ (Zr Zr' : Fin T → ℕ → ℤ) (x : Fin T → Fin 2560 → B16),
      StreamInv vq (inRow host rowE) (fun t => t = q4.MARK) ts Zr x →
      (∀ j, ts j = q4.MARK → ∀ s, b0 ≤ s → s < b0 + 7 → SelOK (Zr j) s) →
      (∀ j, ts j = q4.MARK → Regime B vq (Zr j) (firedS tbl (winAt ts j.val) (Zr j)) (Zr' j)) →
      (∀ j, ts j = q4.MARK → ∀ c, 2560 ≤ c → Zr' j c = 0) →
      (∀ j, ts j = q4.MARK → ∀ c ∈ hcols B, Zr j c = 0) →
      StreamInv vq (inRow host rowE) (fun t => t = q4.MARK) ts Zr' (K.layer host.grp (layerOf B vq 2560 32 8 64 9728) x)

/-- **the head columns of the slot layers are 0 in the chain** before those layers (P5) -/
def HcolsZero (parse : List (Fin Vq) → Option (Line Nm)) : Prop :=
  ∀ (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts → ∀ j : Fin T, ts j = q4.MARK →
    (∀ c ∈ hcols Data.L08.B, zAt Sem.BsQ (winAt ts j.val) 7 c = 0) ∧
    (∀ c ∈ hcols Data.L09.B, zAt Sem.BsQ (winAt ts j.val) 8 c = 0)

theorem zAt_wide (Bs : ℕ → BlockData) (win : ℕ → ℕ) (l c : ℕ) (hc : 2560 ≤ c) : zAt Bs win (l + 1) c = 0 := by
  show (if c < 2560 then _ else 0) = 0
  rw [if_neg (by omega)]

theorem Kh_eq : ((Kh : ℕ) : ℝ) / 2 ^ 64 = (Kn : ℝ) / 2 ^ 65 := by
  have h := two_Kh
  have h' : (2 * (Kh : ℝ)) = (Kn : ℝ) := by exact_mod_cast h
  rw [← h']
  ring

/-- **the table conditions of the parse layers from the host facts** -/
theorem tableOK_of_host {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hH : HostFacts host rowE) :
    TableOK (inRow host rowE) (fun t => ¬ t = q4.MARK) (1 / 1000000) (vecV vq 2560) ((Kh : ℝ) / 2 ^ 64)
      (Cert.rowE tqZ 2560) where
  emb := fun t ht c => by
    have hp := hH.plain t ht
    exact ⟨hp.fin c, hp.zero c, hp.size c, hp.thr c⟩
  veto := fun t ht => by
    have hp := (hH.plain t ht).veto
    unfold VetoMargin vetoFull Kv at hp
    rw [Kh_eq]
    exact hp

set_option maxHeartbeats 8000000 in
/-- **Lemma P** for the file's nine parse layers -/
theorem lemmaP {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} {parse : List (Fin Vq) → Option (Line Nm)}
    (hP5 : LemmaP5 Sem.BsQ vq parse) (hHZ : HcolsZero parse) (hG : GateFacts host rowE) (hN : HInst1.NumsAll)
    (hS8 : SlotStepP Data.L08.B featL8 0 host rowE) (hS9 : SlotStepP Data.L09.B featL9 7 host rowE) :
    LemmaP host 1000000 parse parseL rowE := by
  intro hH K hKR T ts hsh
  obtain ⟨hK, hE⟩ := hKR
  -- the shapes of the network
  have hd : Sz2 (normLens 2560 64) 2560 := ⟨by norm_num, by simp [normLens]⟩
  have hm : Sz2 (normLens 2560 64) 128 := ⟨by norm_num, by simp [normLens]⟩
  have hsq : Sh2 (shapes 151936 2560 32 8 64 9728) (Fin 32 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, HD]⟩
  have hsk : Sh2 (shapes 151936 2560 32 8 64 9728) (Fin 8 × HD 64) (Fin 2560) :=
    ⟨by simp, by simp [shapes, HD]⟩
  have hso : Sh2 (shapes 151936 2560 32 8 64 9728) (Fin 2560) (Fin 32 × HD 64) :=
    ⟨by simp [HD], by simp [shapes, HD]⟩
  have hsg : Sh2 (shapes 151936 2560 32 8 64 9728) (Fin 9728) (Fin 2560) := ⟨by simp, by simp [shapes]⟩
  have hsd : Sh2 (shapes 151936 2560 32 8 64 9728) (Fin 2560) (Fin 9728) := ⟨by simp, by simp [shapes]⟩
  have hE' : K.EqRowsW (shapes 151936 2560 32 8 64 9728) 4096 := hE
  have heps : (1 / 1000000 : ℝ) = ((1:ℕ):ℝ) / ((1000000:ℕ):ℝ) := by norm_num
  have hT := tableOK_of_host hH
  have hT4 : T ≤ 4096 := hsh.1
  have h32 : ∀ j, ts j = q4.MARK → 32 ≤ j.val := fun j hj => hsh.2 j (Or.inl hj)
  have hC := fun j (hj : ts j = q4.MARK) => hP5 T ts hsh j hj
  have hHZj := fun j (hj : ts j = q4.MARK) => hHZ T ts hsh j hj
  set Z : ℕ → Fin T → ℕ → ℤ := fun l j => zAt Sem.BsQ (winAt ts j.val) l with hZ
  have hwide : ∀ l, ∀ j, ts j = q4.MARK → ∀ c, 2560 ≤ c → Z (l + 1) j c = 0 :=
    fun l j _ c hc => zAt_wide Sem.BsQ (winAt ts j.val) l c hc
  -- layer 1
  have inv1 := Layer1.step1 (K := K) (Tmax := 4096) (Pmax := 4096) hK heps hE' hd hm hsq hsk hso hsg hsd hH.mark hH.grp
    hG.l1 hN hT (Bs := Sem.BsQ) rfl hT4 hT4 le_rfl ts h32
  -- layers 2-7
  have inv2 := step_noh hK rfl (TM.Parse.Chk.L02.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int02.int_ok vq_anc host.grp
    hT hT4 inv1 (fired := fun j => firedAt (winAt ts j.val) 1 (Z 1 j)) (Zr' := Z 2)
    (fun j hj => (hC j hj).regime 1 (by norm_num)) (hwide 1)
  have inv3 := step_noh hK rfl (TM.Parse.Chk.L03.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int03.int_ok vq_anc host.grp
    hT hT4 inv2 (fired := fun j => firedAt (winAt ts j.val) 2 (Z 2 j)) (Zr' := Z 3)
    (fun j hj => (hC j hj).regime 2 (by norm_num)) (hwide 2)
  have inv4 := step_noh hK rfl (TM.Parse.Chk.L04.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int04.int_ok vq_anc host.grp
    hT hT4 inv3 (fired := fun j => firedAt (winAt ts j.val) 3 (Z 3 j)) (Zr' := Z 4)
    (fun j hj => (hC j hj).regime 3 (by norm_num)) (hwide 3)
  have inv5 := step_noh hK rfl (TM.Parse.Chk.L05.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int05.int_ok vq_anc host.grp
    hT hT4 inv4 (fired := fun j => firedAt (winAt ts j.val) 4 (Z 4 j)) (Zr' := Z 5)
    (fun j hj => (hC j hj).regime 4 (by norm_num)) (hwide 4)
  have inv6 := step_noh hK rfl (TM.Parse.Chk.L06.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int06.int_ok vq_anc host.grp
    hT hT4 inv5 (fired := fun j => firedAt (winAt ts j.val) 5 (Z 5 j)) (Zr' := Z 6)
    (fun j hj => (hC j hj).regime 5 (by norm_num)) (hwide 5)
  have inv7 := step_noh hK rfl (TM.Parse.Chk.L07.block_ok hd hm hsq hsk hso hsg hsd) TM.Parse.Chk.Int07.int_ok vq_anc host.grp
    hT hT4 inv6 (fired := fun j => firedAt (winAt ts j.val) 6 (Z 6 j)) (Zr' := Z 7)
    (fun j hj => (hC j hj).regime 6 (by norm_num)) (hwide 6)
  -- layers 8, 9
  have inv8 := hS8 K (1 / 1000000) 4096 4096 _ _ hK hE' rfl hd hm hsq hsk hso hsg hsd hH.grp hN hG.l8 hT T ts hT4 hT4 le_rfl h32
    (Z 7) (Z 8) _ inv7 (fun j hj s _ hs => (hC j hj).sel8 s (by omega)) (fun j hj => (hC j hj).regime 7 (by norm_num))
    (hwide 7) (fun j hj c hc => (hHZj j hj).1 c hc)
  have inv9 := hS9 K (1 / 1000000) 4096 4096 _ _ hK hE' rfl hd hm hsq hsk hso hsg hsd hH.grp hN hG.l9 hT T ts hT4 hT4 le_rfl h32
    (Z 8) (Z 9) _ inv8 (fun j hj s hs1 hs2 => (hC j hj).sel9 s hs1 (by omega)) (fun j hj => (hC j hj).regime 8 (by norm_num))
    (hwide 8) (fun j hj c hc => (hHZj j hj).2 c hc)
  -- ParseOK
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · exact (hC j hj).row _ (inv9.marks j hj)
  · exact inv9.others j hj

end TM.Parse
