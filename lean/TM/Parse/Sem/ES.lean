/-
TM.Parse.Sem.ES: the exact steps of layers 1-7 (lemma P, part P5; the input StepExact of TM.Parse.Sem.Regime.regimeAll):
`stepExact0` .. `stepExact6`, from the same trees, model expressions and kernel checks as the data steps DS1 .. DS7
(TM.Parse.Sem.RegStep.stepExact_of_tries for the layers without heads, TM.Parse.Sem.StepH.stepExactH_of_tries for
layer 1), and `stepExacts_0_6 : ∀ l < 7, StepExact l`.
-/
import TM.Parse.Sem.RegStep
import TM.Parse.Sem.StepH
import TM.Parse.Sem.DS1
import TM.Parse.Sem.DS2
import TM.Parse.Sem.DS3
import TM.Parse.Sem.DS4
import TM.Parse.Sem.DS5
import TM.Parse.Sem.DS6
import TM.Parse.Sem.DS7

namespace TM.Parse.Sem

open TM.Parse TM.Parse.Sem.MM

theorem stepExact0 : StepExact 0 :=
  stepExactH_of_tries 0 featL1 (fun win p t => win p == t) C1.hfired C1.hm rfl rfl rfl rfl rfl rfl C1.hhm mrole1 mtok1
    (fun win _ r h => mrole1_eval win r (role_alive h)) C1.hchk

theorem stepExact1 : StepExact 1 :=
  stepExact_of_tries 1 DS2.hB rfl rfl rfl rfl rfl mrole2 (fun w r _ => mrole2_eval w r)
    (fun c hc => all_range' _ 0 2560 DS2.chk c (Nat.zero_le c) (by simpa using hc))

theorem stepExact2 : StepExact 2 :=
  stepExact_of_tries 2 C3.hB rfl rfl rfl rfl rfl mrole3 (fun w r hr => mrole3_eval w r hr) C3.hchk

theorem stepExact3 : StepExact 3 :=
  stepExact_of_tries 3 C4.hB rfl rfl rfl rfl rfl mrole4 (fun w r hr => mrole4_eval w r hr) C4.hchk

theorem stepExact4 : StepExact 4 :=
  stepExact_of_tries 4 C5.hB rfl rfl rfl rfl rfl mrole5 (fun w r hr => mrole5_eval w r hr) C5.hchk

theorem stepExact5 : StepExact 5 :=
  stepExact_of_tries 5 C6.hB rfl rfl rfl rfl rfl mrole6 (fun w r hr => mrole6_eval w r hr) C6.hchk

theorem stepExact6 : StepExact 6 :=
  stepExact_of_tries 6 C7.hB rfl rfl rfl rfl rfl mrole7 (fun w r hr => mrole7_eval w r hr) C7.hchk

/-- **the exact steps of layers 1-7** -/
theorem stepExacts_0_6 : ∀ l, l < 7 → StepExact l := by
  intro l hl
  interval_cases l
  · exact stepExact0
  · exact stepExact1
  · exact stepExact2
  · exact stepExact3
  · exact stepExact4
  · exact stepExact5
  · exact stepExact6

end TM.Parse.Sem
