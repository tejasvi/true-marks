/-
TM.Parse.Sem.P5All: part P5 of lemma P without hypotheses.  The exact steps of the nine parse layers (layers 1-7:
TM.Parse.Sem.ES; layers 8 and 9: TM.Parse.Sem.DS8, DS9) give the data match (`dataMatch_of_exact`,
TM.Parse.Sem.StepExact) and the regime (TM.Parse.Sem.Regime.regimeAll); with both, TM.Parse.Sem.P5.lemmaP5 holds
for every parser that meets the specification on the file's alphabet, and for the parser parseQ of TM.Parse.Sem.Alpha.
-/
import TM.Parse.Sem.ES
import TM.Parse.Sem.DS8
import TM.Parse.Sem.DS9
import TM.Parse.Sem.Regime
import TM.Parse.Sem.P5

namespace TM.Parse.Sem

open TM TM.System1 TM.Parse

/-- **the exact steps of the nine parse layers** -/
theorem stepExacts_0_8 : ∀ l, l < 9 → StepExact l := by
  intro l hl
  by_cases h7 : l < 7
  · exact stepExacts_0_6 l h7
  · obtain rfl | rfl : l = 7 ∨ l = 8 := by omega
    · exact C8.stepExact7
    · exact C9.stepExact8

/-- **the data match** of the nine parse layers -/
theorem dataMatch_all : DataMatch := dataMatch_of_exact stepExacts_0_8

/-- **the regime** of the nine parse layers -/
theorem regimeAll_all : RegimeAll Models.Qwen3_4B.vq := regimeAll stepExacts_0_8

/-- **part P5 of lemma P**, without hypotheses -/
theorem lemmaP5_all : ∀ parse, qAlpha.ParseSpec parse → LemmaP5 BsQ Models.Qwen3_4B.vq parse :=
  lemmaP5 dataMatch_all regimeAll_all

/-- the same for the parser of TM.Parse.Sem.Alpha -/
theorem lemmaP5_parseQ_all : LemmaP5 BsQ Models.Qwen3_4B.vq parseQ :=
  lemmaP5_parseQ dataMatch_all regimeAll_all

end TM.Parse.Sem
