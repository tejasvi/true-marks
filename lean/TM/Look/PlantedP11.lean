/-
TM.Look.PlantedP11: planted wrong facts for the kernel checks of TM.Look.OrdKeys and TM.Look.YesNorm; each must be rejected.
Every theorem below proves, by the kernel, that the check of a wrong fact evaluates to false.
-/
import TM.Look.YesNorm
import TM.Look.OrdKeys

set_option maxRecDepth 100000

open scoped BigOperators

namespace TM.Look.L11.PlantedP11

open Cert TM.Parse

/-- 1. the squares of PYES, one unit (2^-266) too many -/
theorem p1 : decide (∑ c ∈ Finset.range 2560, magOf (fld TM.Parse.PYES c) ^ 2 = NPY + 1) = false := by decide +kernel

/-- 2. column 10 of PYES one bit off -/
theorem p2 : decide (fld TM.Parse.PYES 10 = 15737) = false := by decide +kernel

/-- 3. column 0 of PYES (0xbcee) claimed zero together with the columns of v40 -/
theorem p3 : ((0 :: Q4.v40Cols).all (fun c => fld TM.Parse.PYES c == 0)) = false := by decide +kernel

/-- 4. the sizes of v40 (98318) claimed at most 98317 -/
theorem p4 : decide (vSum TM.Look.vq40 12 ≤ 98317) = false := by decide +kernel

/-- 5. the veto part of the key rows at the exponent 200 (not a bf16 number) -/
theorem p5 : (List.range 2560).all (fun c => encOk (vInt TM.Look.vq40 c) 200) = false := by decide +kernel

/-- 6. a key rest of size 32 (bits 16896) within the bound 16 -/
theorem p6 : decide (magU 16896 ≤ magU 16768) = false := by decide +kernel

/-- 7. a copy column of the 60 claimed nonzero in PYES: the copy columns hold 0 (so the check of "some copy column is
nonzero" is false) -/
theorem p7 : Q4.colCopy.any (fun c => fld TM.Parse.PYES c != 0) = false := by decide +kernel

/-- 8. the key-norm weights of layer 11 claimed 2 (bits 16384) -/
theorem p8 : (List.range 128).all (fun i => B.kn.getD i 0 == 16384) = false := by decide +kernel

end TM.Look.L11.PlantedP11
