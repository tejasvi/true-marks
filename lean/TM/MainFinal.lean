/-
TM.MainFinal: **the main theorem for the released true-marks file, with every lemma of the file proven**. It puts together, for
the real parse (`TM.Parse.Sem.parseQ`) and System 1 on it:
* the host facts: `hostFacts_real`, over the certified table of Qwen3-4B;
* (P): `TM.Parse.lemmaP_closedQ`, for the nine parse layers;
* (L): `TM.Look.lemmaL_of_parts` with P10 (`TM.Look.p10`), P11 (`TM.Look.L11.p11f`) and P12 (`TM.Look.P12.p12`);
* (G): `TM.Arith.lemmaG_arith`, for the three arithmetic layers;
* (V): `TM.lemmaV_of_certs`, from the gap certificates of the three verdicts (which share their head and final norm:
  `hc_no`, `hc_given`, `rfl`), with the host's 36 layers certified by the joint paper's layer certificates
  (`TM.Host.hLs_real`, with the bound `TM.Host.Bd0` of at most 9,950,623);
* System 1: `iface_facts` and `iface_sound`.

Two theorems state the two items of the paper's Theorem 1 for the released file: `forcing_final` (at every mark, every token
but the checker's verdict has probability 0, and no other token can be taken) and `main_final` (at a mark with YES behind it,
the line is true). `glue_final` gives the compiler's specification for the released file, which both rest on.

Their hypotheses, all of them (`forcing_final` has no mark with YES behind it):
* the machine, the sampler and the text: `KernelRules` at the rotary base 10^6; `SamplerRules` up to T0 with 0 <= T0 and
  needGap T0 <= 260; `Domain`; a MARK at p with YES directly after it;
* facts about the host, Qwen3-4B: its embedding table is the checkpoint's (`host.emb = E`); its heads read the groups h / 4;
  its layers are the checkpoint's 36 layers (`host.layers = Models.Q4C.layers`); its final norm is the stored one;
* facts about the file, which the file tie (TM/FileTie) checks against the bytes of the built file: its three groups of added
  layers are the layers of the proofs; its new input rows are MARK's row (1.0 at the ten anchors, +0 elsewhere), the row PYES
  on YES and on GIVEN, and the host's row 902 on NO; the head of the network with the file's head rows is the head of the gap
  certificate (the new head rows of YES, NO, GIVEN and MARK, the public head elsewhere).
-/
import TM.MainReal
import TM.Parse.LemmaPClosed
import TM.Look.P11Bridge
import TM.Host.LayerCerts

open NetSem NetSem2 TM.System1

namespace TM

/-- **the compiler's specification for the released file**: the true-marks compiler for System 1 on the real parse meets its
specification for one full pass per new token, on a host with the checkpoint's table, layers and final norm and the file's
layers, new rows and head rows, at the rotary base 10^6 and the gap 260 -/
theorem glue_final (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : host.emb = Models.Qwen3_4B.E) (hgrp : host.grp = grp4)
    (hlay : host.layers = Models.Q4C.layers) (hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hhY : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_YES.HC) :
    (compiler1 (ifaceSystem TM.Parse.Sem.parseQ) tf 260).Correct q4 (fullPass host q4 1000000) := by
  have hembt : ∀ t : Fin Vq, host.emb t = Models.Qwen3_4B.E t := fun t => by rw [hemb]
  have hH : HostFacts host tf.rowE := hostFacts_real host tf.rowE hembt hgrp hmark hyes hgiven hno
  have hY : TM.Look.YesRows tf.rowE := ⟨hyes, hgiven⟩
  have hP : LemmaP host 1000000 TM.Parse.Sem.parseQ tf.parseL tf.rowE := by
    rw [htP]
    exact TM.Parse.lemmaP_closedQ host tf.rowE hemb hyes hgiven hno
  have hL : LemmaL host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf.lookL tf.rowE := by
    rw [htL]
    exact TM.Look.lemmaL_of_parts TM.Look.p10 TM.Look.L11.p11f TM.Look.P12.p12 host TM.Parse.Sem.parseQ
      (ifaceSystem TM.Parse.Sem.parseQ) tf.rowE hY
  have hG : LemmaG host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf.arithL tf.rowE := by
    rw [htA]
    exact TM.Arith.lemmaG_arith host 1000000 TM.Parse.Sem.parseQ _ tf.rowE
  have hhN : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_NO.HC := by rw [hc_no]; exact hhY
  have hhG : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_GIVEN.HC := by rw [hc_given]; exact hhY
  have hV : LemmaV host 1000000 tf.rowH 260 :=
    lemmaV_of_certs host 1000000 tf.rowH TM.Host.Bd0_nonneg TM.Host.Bd0_le (TM.Host.hLs_real host hlay hgrp)
      (TM.Host.hlen_real host hlay) hfn rfl rfl hhY hhN hhG
  exact glueCorrect host 1000000 TM.Parse.Sem.parseQ (ifaceSystem TM.Parse.Sem.parseQ) tf 260 hH hP hL hG hV
    (iface_facts TM.Parse.Sem.parseQ)

/-- **THE MAIN THEOREM FOR THE RELEASED FILE** (item 2 of the paper's Theorem 1): for the real parse and System 1 on it, a host
with the checkpoint's table, layers and final norm, and the file's layers, new rows and head rows; every kernel that meets the
machine's kernel rules at the rotary base 10^6; every sampler that meets the sampler rules up to T0 with needGap T0 <= 260;
every text of the domain and every MARK p in it with YES directly after it: the checker approves the line of p from the
records before p, and the line is true whenever the givens are as written. -/
theorem main_final (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : host.emb = Models.Qwen3_4B.E) (hgrp : host.grp = grp4)
    (hlay : host.layers = Models.Q4C.layers) (hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hhY : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_YES.HC)
    (K : Kernel) (hK : KernelRules K 1000000 host)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ 260)
    {T : ℕ} (ts : Fin T → Fin Vq) (hts : Domain q4 S T0 ((fullPass host q4 1000000).logits K tf.file) ts)
    (p q : Fin T) (hp : ts p = q4.MARK) (hq : q.val = p.val + 1) (hyq : ts q = q4.YES) :
    (ifaceSystem TM.Parse.Sem.parseQ).check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) = .yes ∧
      ∀ env : Nm → ℕ, (ifaceSystem TM.Parse.Sem.parseQ).GivensHold (recordsBefore q4 ts p.val) env →
        (ifaceSystem TM.Parse.Sem.parseQ).meaning (recordsBefore q4 ts p.val) (lineAt q4 ts p.val) env :=
  main (compiler1 (ifaceSystem TM.Parse.Sem.parseQ) tf 260)
    (glue_final host tf hemb hgrp hlay hfn htP htL htA hmark hyes hgiven hno hhY)
    (ifaceSystem TM.Parse.Sem.parseQ) (iface_sound TM.Parse.Sem.parseQ) (compiled1 tf 260)
    (compile1_self (ifaceSystem TM.Parse.Sem.parseQ) tf 260) K hK S T0 hS hT0 hgap ts hts p q hp hq hyq

/-- **FORCING FOR THE RELEASED FILE** (item 1 of the paper's Theorem 1): under the same hypotheses, at every MARK p of a text of
the domain, every token other than the checker's verdict on the line of p (from the records before p) has probability exactly
0 at every temperature of the claim, and the sampler can take no other token: the token after the mark is the checker's
verdict, YES, NO or GIVEN, with probability 1 -/
theorem forcing_final (host : Net Vq dq Hq Gq mq Fq) (tf : TMFile)
    (hemb : host.emb = Models.Qwen3_4B.E) (hgrp : host.grp = grp4)
    (hlay : host.layers = Models.Q4C.layers) (hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN)
    (htP : tf.parseL = TM.Parse.parseL)
    (htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f])
    (htA : tf.arithL = TM.Arith.arithL)
    (hmark : ∀ c : Fin dq, tf.rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16)
    (hyes : tf.rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : tf.rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : tf.rowE q4.NO = host.emb ⟨902, by decide⟩)
    (hhY : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_YES.HC)
    (K : Kernel) (hK : KernelRules K 1000000 host)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ 260)
    {T : ℕ} (ts : Fin T → Fin Vq) (hts : Domain q4 S T0 ((fullPass host q4 1000000).logits K tf.file) ts)
    (p : Fin T) (hp : ts p = q4.MARK) :
    (∀ θ : F32, Temp T0 θ → ∀ t : Fin Vq,
      t ≠ q4.tok ((ifaceSystem TM.Parse.Sem.parseQ).check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val)) →
        (S.probs θ ((fullPass host q4 1000000).logits K tf.file ts p) t).val = 0) ∧
    (∀ t : Fin Vq, CanTake S T0 ((fullPass host q4 1000000).logits K tf.file ts p) t →
      t = q4.tok ((ifaceSystem TM.Parse.Sem.parseQ).check (recordsBefore q4 ts p.val) (lineAt q4 ts p.val))) := by
  have hC := glue_final host tf hemb hgrp hlay hfn htP htL htA hmark hyes hgiven hno hhY
  have hc := compile1_self (ifaceSystem TM.Parse.Sem.parseQ) tf 260
  have hmade := records_made hC hc hK hS hT0 hgap ts hts p.val
  exact forcing hC hc hK hS hT0 hgap ts hts.shape p hp hmade

end TM
