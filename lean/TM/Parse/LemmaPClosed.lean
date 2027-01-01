/-
TM.Parse.LemmaPClosed: **lemma P closed for the true-marks file**.  P4's gate facts come from TM.Parse.G8.gateFacts_file
(through TM.Parse.LemmaPClosedOf, which takes its statement word for word); the rest as in TM.Parse.LemmaPAll.  What is left
are the file facts that the gate facts share with the host facts of the real table: the host's embedding is the file's (hemb),
the rows of YES and GIVEN are the packed row PYES (hyes, hgiven), and the row of NO is the host's row 902 (hno); besides them,
the premises inside LemmaP (HostFacts, KernelRules, Shape).  This module needs the compiled modules of the host's table
(Models.Qwen3_4B.Table and its data modules), through TM.Parse.G8.Main.
-/
import TM.Parse.LemmaPClosedOf
import TM.Parse.G8.Main

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- **lemma P for the true-marks file**, for every parser that meets System 1's specification on the file's alphabet -/
theorem lemmaP_closed (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩)
    (parse : List (Fin Vq) → Option (Line Nm)) (hps : Sem.qAlpha.ParseSpec parse) :
    LemmaP host 1000000 parse parseL rowE :=
  lemmaP_closed_of Models.Qwen3_4B.E TM.Parse.G8.gateFacts_file host rowE hemb hyes hgiven hno parse hps

/-- **lemma P for the true-marks file**, for the parser of TM.Parse.Sem.Alpha -/
theorem lemmaP_closedQ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) (hemb : host.emb = Models.Qwen3_4B.E)
    (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560) (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560)
    (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    LemmaP host 1000000 Sem.parseQ parseL rowE :=
  lemmaP_closedQ_of Models.Qwen3_4B.E TM.Parse.G8.gateFacts_file host rowE hemb hyes hgiven hno

end TM.Parse
