/-
TM.Arith.QChk14: the unit check of layer 14 (TM.Arith.Data.units14, 3,823 units), computed by the kernel.
-/
import TM.Arith.QChk
import TM.Arith.Data.A14

namespace TM.Arith

theorem qchk14 : qAll ksA Models.Qwen3_4B.Kn L1A Data.units14 = true := by decide +kernel

end TM.Arith

#print axioms TM.Arith.qchk14
