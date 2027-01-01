/-
TM.Arith.QChk13: the unit check of layer 13 (TM.Arith.Data.units13, 3,709 units), computed by the kernel.
-/
import TM.Arith.QChk
import TM.Arith.Data.A13

namespace TM.Arith

theorem qchk13 : qAll ksA Models.Qwen3_4B.Kn L1A Data.units13 = true := by decide +kernel

end TM.Arith

#print axioms TM.Arith.qchk13
