/-
TM.Parse.LemmaPClosedOf: lemma P for the true-marks file from the statement of P4's TM.Parse.G8.gateFacts_file, taken word for
word as a hypothesis (`GateFactsFileStmt`, with the embedding table as a parameter).  TM.Parse.LemmaPClosed applies it to gateFacts_file itself; that module needs the
compiled modules of the host's table (Models.Qwen3_4B.Table and its data modules), this one does not.
-/
import TM.Parse.LemmaPAll

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- **the statement of TM.Parse.G8.gateFacts_file**, word for word, with the embedding table of the checkpoint
(Models.Qwen3_4B.E) as the parameter E -/
def GateFactsFileStmt (E : Fin Vq → Fin dq → B16) : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16), host.emb = E →
    rowE q4.YES = Cert.rowE TM.Parse.PYES 2560 → rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560 →
    rowE q4.NO = host.emb ⟨902, by decide⟩ → GateFacts host rowE

/-- **lemma P for the true-marks file** from the gate facts of the file, for every parser that meets System 1's
specification on the file's alphabet -/
theorem lemmaP_closed_of (E : Fin Vq → Fin dq → B16) (hGF : GateFactsFileStmt E) (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16)
    (hemb : host.emb = E) (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560) (hno : rowE q4.NO = host.emb ⟨902, by decide⟩)
    (parse : List (Fin Vq) → Option (Line Nm)) (hps : Sem.qAlpha.ParseSpec parse) :
    LemmaP host 1000000 parse parseL rowE :=
  lemmaP_all (hGF host rowE hemb hyes hgiven hno) parse hps

/-- **lemma P for the true-marks file** from the gate facts of the file, for the parser of TM.Parse.Sem.Alpha -/
theorem lemmaP_closedQ_of (E : Fin Vq → Fin dq → B16) (hGF : GateFactsFileStmt E) (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16)
    (hemb : host.emb = E) (hyes : rowE q4.YES = Cert.rowE TM.Parse.PYES 2560)
    (hgiven : rowE q4.GIVEN = Cert.rowE TM.Parse.PYES 2560) (hno : rowE q4.NO = host.emb ⟨902, by decide⟩) :
    LemmaP host 1000000 Sem.parseQ parseL rowE :=
  lemmaP_allQ (hGF host rowE hemb hyes hgiven hno)

end TM.Parse
