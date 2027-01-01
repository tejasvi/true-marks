/- The tie of layer 15: the units read back out of the built file (TM.FileTie.Arith.L15.units) equal the Lean data of the proofs (TM.Arith.Data.units15), by rfl (definitional equality checked by the kernel). -/
import TM.FileTie.Arith.L15
import TM.Arith.Data.A15

set_option maxRecDepth 100000

namespace TM.FileTie.Tie15

open TM.Arith

theorem tie_layer : TM.FileTie.Arith.L15.units = TM.Arith.Data.units15 := rfl

end TM.FileTie.Tie15

#print axioms TM.FileTie.Tie15.tie_layer
