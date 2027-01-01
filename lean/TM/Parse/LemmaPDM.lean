/-
TM.Parse.LemmaPDM: **lemma P with part P5 and the head columns discharged** by TM.Parse.Sem (lemmaP5, hcols_zero).  What is
left besides the interface's hypotheses: the data match (Sem.DataMatch: the integer rows of the chain are the model's rows), the
regime (Sem.RegimeAll), P4's GateFacts and the slot steps of layers 8 and 9.
-/
import TM.Parse.LemmaPFinal
import TM.Parse.Sem.P5
import TM.Parse.Sem.Hcols

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- the head columns of the slot layers hold 0 in the chain, from the data match -/
theorem hcolsZero_of (hm : Sem.DataMatch) (parse : List (Fin Vq) → Option (Line Nm)) : HcolsZero parse :=
  fun _ ts _ j _ => Sem.hcols_zero hm (winAt ts j.val)

/-- **lemma P** for every parser that meets System 1's specification on the file's alphabet -/
theorem lemmaP_spec {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hm : Sem.DataMatch) (hr : Sem.RegimeAll vq) (hG : GateFacts host rowE)
    (hS8 : SlotStepP Data.L08.B featL8 0 host rowE) (hS9 : SlotStepP Data.L09.B featL9 7 host rowE)
    (parse : List (Fin Vq) → Option (Line Nm)) (hps : Sem.qAlpha.ParseSpec parse) :
    LemmaP host 1000000 parse parseL rowE :=
  lemmaP_certs (Sem.lemmaP5 hm hr parse hps) (hcolsZero_of hm parse) hG hS8 hS9

/-- **lemma P** for the parser of TM.Parse.Sem.Alpha -/
theorem lemmaP_parseQ {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hm : Sem.DataMatch) (hr : Sem.RegimeAll vq) (hG : GateFacts host rowE)
    (hS8 : SlotStepP Data.L08.B featL8 0 host rowE) (hS9 : SlotStepP Data.L09.B featL9 7 host rowE) :
    LemmaP host 1000000 Sem.parseQ parseL rowE :=
  lemmaP_certs (Sem.lemmaP5_parseQ hm hr) (hcolsZero_of hm Sem.parseQ) hG hS8 hS9

end TM.Parse
