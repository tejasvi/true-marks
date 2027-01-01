/-
TM.Parse.Sem.DSall: the data match of layers 1-7 (lemma P, part P5 (b)): `dataSteps_0_6 : ∀ l < 7, DataStep l`, from the
steps of TM.Parse.Sem.DS1 .. DS7.
-/
import TM.Parse.Sem.DS1
import TM.Parse.Sem.DS2
import TM.Parse.Sem.DS3
import TM.Parse.Sem.DS4
import TM.Parse.Sem.DS5
import TM.Parse.Sem.DS6
import TM.Parse.Sem.DS7

namespace TM.Parse.Sem

/-- **the data match of layers 1-7** -/
theorem dataSteps_0_6 : ∀ l, l < 7 → DataStep l := by
  intro l hl
  interval_cases l
  · exact C1.dataStep0
  · exact DS2.dataStep1
  · exact C3.dataStep2
  · exact C4.dataStep3
  · exact C5.dataStep4
  · exact C6.dataStep5
  · exact C7.dataStep6

end TM.Parse.Sem
