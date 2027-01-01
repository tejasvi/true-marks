/- TM.Look.P12ChkE: the columns of the interface and layer 11's weights (TM.Look.P12Data; one module per heavy check, within the memory cap). -/
import TM.Look.P12Data

set_option maxRecDepth 100000

namespace TM.Look.P12

open Cert TM.Parse

/-- the conversions read LL_temp in the order of POOL_A and write the found flag and the 36 value bits of each slot -/
theorem conv_cols : convU.map (·.2.1) = Q4.colPoolA ∧
    convU.map (·.2.2) = (List.range 14).flatMap (fun f => Q4.colFound.getD f 0 :: Q4.colBit.getD f []) := by decide +kernel

/-- the erasures clear LL_temp, the slot codes and HASNAME -/
theorem erase_cols : (eraseU.map (·.2)).all (fun c => (Q4.colPoolA ++ Q4.colSlotCode.flatten ++ Q4.colHasName.drop 1).contains c) &&
    (Q4.colPoolA ++ Q4.colSlotCode.flatten ++ Q4.colHasName.drop 1).all (fun c => (eraseU.map (·.2)).contains c) = true := by
  decide +kernel

/-- the minus erasures of slots 2..13 -/
theorem minus_cols : minusU.map (·.2) = (List.range 12).map (fun i => (Q4.colHasName.getD (i + 2) 0,
    Q4.colName.getD (i + 2) 0, Q4.colMinus.getD (i + 2) 0)) := by decide +kernel

/-- the weights of layer 11's output rows into LL_temp: 2^-47 (bits 10240) at the shift 44, 2^-48 (bits 10112) at 45 -/
theorem ll_w : (List.range 14).all (fun f => (List.range 37).all (fun k =>
    entryBits TM.Look.Data.L11.B.o TM.Look.vq40 (Q4.colPoolA.getD (37 * f + k) 0) (f * 128 + k) ==
      if s12 (Q4.colPoolA.getD (37 * f + k) 0) = 44 then 10240 else 10112)) = true := by decide +kernel

end TM.Look.P12
