/-
TM.Arith.QChk: the facts about the veto that the unit checks of layers 13 to 15 (TM.Arith.QChk13 .. QChk15) share: the veto
exponents of their units (ksA), the sum of the veto's sizes (L1A = 224448), and at each of those exponents every veto entry
times 2^k is a bf16 number exactly.
-/
import TM.Arith.QuietCore

namespace TM.Arith

open TM.Arith.Data

/-- the veto exponents of the units of layers 13 to 15 (a/arith/layers/layer13.json .. layer15.json) -/
def ksA : List ℕ := [1, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26]

/-- the sum of the veto's sizes -/
def L1A : ℕ := 224448

theorem vetoEnc_A : vetoEnc ksA vetoT = true := by decide +kernel

theorem vL1_A : vL1 vetoT = L1A := by decide +kernel

end TM.Arith

#print axioms TM.Arith.vetoEnc_A
#print axioms TM.Arith.vL1_A
