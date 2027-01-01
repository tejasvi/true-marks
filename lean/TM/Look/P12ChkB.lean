/- TM.Look.P12ChkB: the conversions (TM.Look.P12Data; one module per heavy check, within the memory cap). -/
import TM.Look.P12Data

set_option maxRecDepth 100000

namespace TM.Look.P12

open Cert TM.Parse

theorem conv_chk : convU.all (fun e => restOf TM.Look.Data.L12.B.g e.1 == some [(1, 49598), (e.2.1, wbits e.2.1)] &&
    restOf TM.Look.Data.L12.B.u e.1 == some [(1, 14848)] && restOf TM.Look.Data.L12.B.dn e.2.2 == some [(e.1, 14464)] &&
    (s12 e.2.1 == 44 || s12 e.2.1 == 45) && s12 e.2.2 == 0 && !anc.contains e.2.1 && !anc.contains e.2.2) = true := by
  decide +kernel

end TM.Look.P12
