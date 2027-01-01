/-
TM.MainReal: **the main theorem for the released true-marks file**. It is `TM.main_real_core` (TM/MainRealCore.lean) with lemma
(V) filled in from the gap certificates of the three verdicts (`TM.lemmaV_of_certs`, TM/GlueV.lean).

Its hypotheses, all of them:
* the machine, the sampler and the text: `KernelRules` at the rotary base 10^6; `SamplerRules` up to T0 with 0 <= T0 and
  needGap T0 <= 260; `Domain`; a MARK at p with YES directly after it;
* facts about the host, Qwen3-4B: its embedding table is the checkpoint's (`host.emb = E`); its heads read the groups h / 4;
  its 36 layers meet the joint paper's layer certificate with a bound of at most 9,950,623; its final norm is the stored one;
* facts about the file, which the file tie (TM/FileTie) checks against the bytes of the built file: its three groups of added
  layers are the layers of the proofs; its new input rows are MARK's row (1.0 at the ten anchors, +0 elsewhere), the row PYES
  on YES and on GIVEN, and the host's row 902 on NO; the head of the network with the file's head rows is the head of the gap
  certificate (`hhY`: the new head rows of YES, NO, GIVEN and MARK, the public head elsewhere; the certificates of the three
  verdicts share their head and final norm, `hc_no`, `hc_given` and `rfl`);
* the pieces still being proven: P11 (the look-up heads of layer 11) and five pieces of (P): P5's LemmaP5, the head-column fact
  `HcolsZero`, the class gates `GateFacts`, the profile numbers `HInst1.NumsAll`, and the slot steps of layers 8 and 9.
-/
import TM.MainRealCore
import TM.GlueV

open NetSem NetSem2 TM.System1

namespace TM

set_option maxRecDepth 1000000 in
/-- the gap certificates of NO and YES check the same head -/
theorem hc_no : Models.TMG_NO.HC = Models.TMG_YES.HC := by decide +kernel

set_option maxRecDepth 1000000 in
/-- the gap certificates of GIVEN and YES check the same head -/
theorem hc_given : Models.TMG_GIVEN.HC = Models.TMG_YES.HC := by decide +kernel

/-- **THE MAIN THEOREM FOR THE RELEASED FILE**: for the real parse and System 1 on it, a host with the checkpoint's table,
layers and final norm, and the file's layers, new rows and head rows; every kernel that meets the machine's kernel rules at
the rotary base 10^6; every sampler that meets the sampler rules up to T0 with needGap T0 <= 260; every text of the domain and
every MARK p in it with YES directly after it: the checker approves the line of p from the records before p, and the line is
true whenever the givens are as written. The pieces still being proven are hypotheses: P11 and five pieces of (P). -/
theorem main_real (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : ∀ t : Fin Vq, host.emb t = Models.Qwen3_4B.E t) (hgrp : host.grp = grp4)
    {Bd : ℝ} (hB0 : 0 ≤ Bd) (hB : Bd ≤ 9950623) (hLs : ∀ L ∈ host.layers, LayerCertW host.grp L Bd)
    (hlen : host.layers.length = 36) (hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hhY : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_YES.HC)
    (hP5 : TM.Parse.LemmaP5 TM.Parse.Sem.BsQ Models.Qwen3_4B.vq TM.Parse.Sem.parseQ)
    (hHZ : TM.Parse.HcolsZero TM.Parse.Sem.parseQ)
    (hGF : TM.Parse.GateFacts host tf.rowE)
    (hN : TM.Parse.HInst1.NumsAll)
    (hS8 : TM.Parse.SlotStepP TM.Parse.Data.L08.B TM.Parse.featL8 0 host tf.rowE)
    (hS9 : TM.Parse.SlotStepP TM.Parse.Data.L09.B TM.Parse.featL9 7 host tf.rowE)
    (h11 : TM.Look.P11 TM.Look.P12.A11f (TM.Look.llW TM.Look.P12.A11f))
    (K : Kernel) (hK : KernelRules K 1000000 host)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ 260)
    {T : ℕ} (ts : Fin T → Fin Vq) (hts : Domain q4 S T0 ((fullPass host q4 1000000).logits K tf.file) ts)
    (p q : Fin T) (hp : ts p = q4.MARK) (hq : q.val = p.val + 1) (hyq : ts q = q4.YES) :
    (ifaceSystem TM.Parse.Sem.parseQ).check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) = .yes ∧
      ∀ env : Nm → ℕ, (ifaceSystem TM.Parse.Sem.parseQ).GivensHold (recordsBefore q4 ts p.val) env →
        (ifaceSystem TM.Parse.Sem.parseQ).meaning (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) env := by
  have hhN : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_NO.HC := by rw [hc_no]; exact hhY
  have hhG : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_GIVEN.HC := by rw [hc_given]; exact hhY
  exact main_real_core host tf hemb hgrp htP htL htA hmark hyes hgiven hno
    (lemmaV_of_certs host 1000000 tf.rowH hB0 hB hLs hlen hfn rfl rfl hhY hhN hhG)
    hP5 hHZ hGF hN hS8 hS9 h11 K hK S T0 hS hT0 hgap ts hts p q hp hq hyq

end TM
