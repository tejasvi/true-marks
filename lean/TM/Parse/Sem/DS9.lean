/-
TM.Parse.Sem.DS9: the data match of layer 9 (lemma P, part P5 (b)): `stepExact8 : StepExact 8` and
`dataStep8 : DataStep 8`, from TM.Parse.Sem.DS9H (the trees of the layer, the model of layer 9, the kernel's
check of the columns without features in eight parts) and the check of the 161 feature columns
(TM.Parse.Sem.DMC.F9_all, one theorem for each column).
-/
import TM.Parse.Sem.DS9H
import TM.Parse.Sem.DMC.F9_all

namespace TM.Parse.Sem.C9

open TM.Parse TM.Parse.Sem TM.Parse.Sem.MM

theorem hchk : ∀ c, c < 2560 →
    colOKH (lookT R U G) hm FT (DN.get c) (mcolT R' mrole9 c) (mtokT R' mtok9 c) c = true :=
  hchkOf chkF_all

/-- **the exact step of layer 9** -/
theorem stepExact8 : StepExact 8 := stepExact8_of chkF_all

/-- **the data match of layer 9** -/
theorem dataStep8 : DataStep 8 := dataStep_of_exact stepExact8

end TM.Parse.Sem.C9
