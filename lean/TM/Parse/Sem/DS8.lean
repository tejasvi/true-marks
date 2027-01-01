/-
TM.Parse.Sem.DS8: the data match of layer 8 (lemma P, part P5 (b)): `stepExact7 : StepExact 7` and
`dataStep7 : DataStep 7`, from TM.Parse.Sem.DS8H (the trees of the layer, the model of layer 8, the kernel's
check of the columns without features in eight parts) and the check of the 161 feature columns
(TM.Parse.Sem.DMC.F8_all, one theorem for each column).
-/
import TM.Parse.Sem.DS8H
import TM.Parse.Sem.DMC.F8_all

namespace TM.Parse.Sem.C8

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 →
    colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole8 c) (mtokT R' mtok8 c) c = true :=
  hchkOf chkF_all

/-- **the exact step of layer 8** -/
theorem stepExact7 : StepExact 7 := stepExact7_of chkF_all

/-- **the data match of layer 8** -/
theorem dataStep7 : DataStep 7 := dataStep_of_exact stepExact7

end TM.Parse.Sem.C8
