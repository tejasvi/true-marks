/-
TM.Parse.LemmaPSlot: **lemma P with the slot steps of layers 8 and 9 discharged** by TM.Parse.Slot.Inst8 / Inst9 (`slotStep8`,
`slotStep9`).  What is left besides the interface's hypotheses: the data match (Sem.DataMatch), the regime (Sem.RegimeAll) and
P4's gate facts (GateFacts).
-/
import TM.Parse.LemmaPDM
import TM.Parse.Slot.Inst8
import TM.Parse.Slot.Inst9

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- the slot step of layer 8 -/
theorem slotStepP8 (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) :
    SlotStepP Data.L08.B featL8 0 host rowE := by
  unfold SlotStepP
  exact TM.Parse.Slot.Inst8.slotStep8 host rowE

/-- the slot step of layer 9 -/
theorem slotStepP9 (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16) :
    SlotStepP Data.L09.B featL9 7 host rowE := by
  unfold SlotStepP
  exact TM.Parse.Slot.Inst9.slotStep9 host rowE

/-- **lemma P** for every parser that meets System 1's specification on the file's alphabet, from the data match, the regime
and the gate facts -/
theorem lemmaP_dm {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hm : Sem.DataMatch) (hr : Sem.RegimeAll vq) (hG : GateFacts host rowE)
    (parse : List (Fin Vq) → Option (Line Nm)) (hps : Sem.qAlpha.ParseSpec parse) :
    LemmaP host 1000000 parse parseL rowE :=
  lemmaP_spec hm hr hG (slotStepP8 host rowE) (slotStepP9 host rowE) parse hps

/-- **lemma P** for the parser of TM.Parse.Sem.Alpha, from the data match, the regime and the gate facts -/
theorem lemmaP_dmQ {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16}
    (hm : Sem.DataMatch) (hr : Sem.RegimeAll vq) (hG : GateFacts host rowE) :
    LemmaP host 1000000 Sem.parseQ parseL rowE :=
  lemmaP_parseQ hm hr hG (slotStepP8 host rowE) (slotStepP9 host rowE)

end TM.Parse
