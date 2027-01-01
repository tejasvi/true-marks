/-
TM.MainRealCore: the main theorem for the released true-marks file, for the real parse (`TM.Parse.Sem.parseQ`) and System 1
on it, with the proven lemmas of the file's layer groups filled in, and with lemma (V) still a hypothesis. TM.MainReal fills
(V) in from the gap certificates; this file keeps that step apart because the certificates are large.

What is filled in here:
* the host facts: `hostFacts_real`, over the certified table of Qwen3-4B;
* (P): `TM.Parse.lemmaP`, for the nine parse layers;
* (L): `TM.Look.lemmaL_of_parts`, applied to P10 (`TM.Look.p10`) and P12 (`TM.Look.P12.p12`), with P11 a hypothesis;
* (G): `TM.Arith.lemmaG_arith`, for the three arithmetic layers;
* System 1: `iface_facts` and `iface_sound`, for the real parse.

What stays open, as hypotheses of `main_real_core`:
* the machine, the sampler and the text: `KernelRules`, `SamplerRules` (with `0 <= T0` and `needGap T0 <= 260`), `Domain`;
* facts about the host: its embedding table is the checkpoint's (`host.emb = E`), and its heads read the groups h / 4;
* facts about the file, which the file tie (TM/FileTie) checks against the bytes of the built file: its three groups of added
  layers are the layers of the proofs, and its new input rows are MARK's row (1.0 at the ten anchors, +0 elsewhere), the row
  PYES on YES and on GIVEN, and the host's row 902 on NO;
* lemma (V) for the file's head rows (TM.MainReal gives it from the gap certificates);
* the pieces still being proven: P11 (the look-up heads of layer 11) and five pieces of (P): P5's LemmaP5, the head-column fact
  `HcolsZero`, the class gates `GateFacts`, the profile numbers of the library heads `HInst1.NumsAll`, and the slot steps of
  layers 8 and 9.
-/
import TM.MainFile
import TM.HostFactsReal
import TM.Look.P10Full
import TM.Look.P12
import TM.Arith.G
import TM.Parse.LemmaP
import TM.Parse.Sem.Alpha
import TM.System1.Iface

open NetSem NetSem2 TM.System1

namespace TM

/-- **the main theorem for the released file, up to lemma (V)**: for the real parse and System 1 on it, a host with the
checkpoint's table and the file's layers and new rows, lemma (V) for its head rows, and the pieces still being proven; every
kernel that meets the machine's kernel rules at the rotary base 10^6; every sampler that meets the sampler rules up to T0 with
needGap T0 <= 260; every text of the domain and every MARK p in it with YES directly after it: the checker approves the line
of p from the records before p, and the line is true whenever the givens are as written -/
theorem main_real_core (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : ∀ t : Fin Vq, host.emb t = Models.Qwen3_4B.E t) (hgrp : host.grp = grp4)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hV : LemmaV host 1000000 tf.rowH 260)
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
  have hH : HostFacts host tf.rowE := hostFacts_real host tf.rowE hemb hgrp hmark hyes hgiven hno
  have hY : TM.Look.YesRows tf.rowE := ⟨hyes, hgiven⟩
  have hP : LemmaP host 1000000 TM.Parse.Sem.parseQ tf.parseL tf.rowE := by
    rw [htP]
    exact TM.Parse.lemmaP hP5 hHZ hGF hN hS8 hS9
  have hL : LemmaL host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf.lookL tf.rowE := by
    rw [htL]
    exact TM.Look.lemmaL_of_parts TM.Look.p10 h11 TM.Look.P12.p12 host TM.Parse.Sem.parseQ
      (ifaceSystem TM.Parse.Sem.parseQ) tf.rowE hY
  have hG : LemmaG host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf.arithL tf.rowE := by
    rw [htA]
    exact TM.Arith.lemmaG_arith host 1000000 TM.Parse.Sem.parseQ _ tf.rowE
  exact main_file host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf 260 hH hP hL hG hV
    (iface_facts TM.Parse.Sem.parseQ) (iface_sound TM.Parse.Sem.parseQ) K hK S T0 hS hT0 hgap ts hts p q hp hq hyq

end TM
