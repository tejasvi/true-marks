/-
TM.Parse.LemmaPAll: **lemma P with only P4's gate facts left**.  The data match and the regime of the nine parse layers come from
TM.Parse.Sem.P5All (dataMatch_all, regimeAll_all), the slot steps of layers 8 and 9 from TM.Parse.Slot.Inst8 / Inst9 (through
TM.Parse.LemmaPSlot), the profile numbers of the 32 reading heads from their certificates (TM.Parse.Nums).
-/
import TM.Parse.LemmaPSlot
import TM.Parse.Sem.P5All

open B16 NetSem NetSem2

namespace TM.Parse

open Cert TM TM.System1 Models.Qwen3_4B

/-- **lemma P** for every parser that meets System 1's specification on the file's alphabet, from P4's gate facts -/
theorem lemmaP_all {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hG : GateFacts host rowE)
    (parse : List (Fin Vq) → Option (Line Nm)) (hps : Sem.qAlpha.ParseSpec parse) :
    LemmaP host 1000000 parse parseL rowE :=
  lemmaP_dm Sem.dataMatch_all Sem.regimeAll_all hG parse hps

/-- **lemma P** for the parser of TM.Parse.Sem.Alpha, from P4's gate facts -/
theorem lemmaP_allQ {host : Net Vq dq Hq Gq mq Fq} {rowE : Fin Vq → Fin dq → B16} (hG : GateFacts host rowE) :
    LemmaP host 1000000 Sem.parseQ parseL rowE :=
  lemmaP_dmQ Sem.dataMatch_all Sem.regimeAll_all hG

end TM.Parse
