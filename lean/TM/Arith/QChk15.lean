/-
TM.Arith.QChk15: the unit check of layer 15 (TM.Arith.Data.units15), computed by the kernel.
-/
import TM.Arith.QChk
import TM.Arith.Data.A15

namespace TM.Arith

theorem qchk15 : qAll ksA Models.Qwen3_4B.Kn L1A Data.units15 = true := by decide +kernel

end TM.Arith

#print axioms TM.Arith.qchk15
