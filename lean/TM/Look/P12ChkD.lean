/- TM.Look.P12ChkD: the minus erasures, the wf pair, the covers (TM.Look.P12Data; one module per heavy check, within the memory cap). -/
import TM.Look.P12Data

set_option maxRecDepth 100000

namespace TM.Look.P12

open Cert TM.Parse

theorem minus_chk : minusU.all (fun e => (restOf TM.Look.Data.L12.B.g e.1).map
      (fun l => l.isPerm [(1, 49600), (e.2.1, 18560), (e.2.2.1, 51328), (e.2.2.2, 18560)]) == some true &&
    restOf TM.Look.Data.L12.B.u e.1 == some [(e.2.2.2, 14848)] && restOf TM.Look.Data.L12.B.dn e.2.2.2 == some [(e.1, 49024)] &&
    s12 e.2.1 == 0 && s12 e.2.2.1 == 0 && s12 e.2.2.2 == 0 && !anc.contains e.2.1 && !anc.contains e.2.2.1 &&
    !anc.contains e.2.2.2) = true := by
  decide +kernel

theorem wf_chk : (restOf TM.Look.Data.L12.B.g 518 == some wfRowA && restOf TM.Look.Data.L12.B.g 519 == some wfRowB &&
    restOf TM.Look.Data.L12.B.u 518 == some [(1, 14848)] && restOf TM.Look.Data.L12.B.u 519 == some [(1, 14848)] &&
    restOf TM.Look.Data.L12.B.dn 1559 == some [(518, 47104), (519, 14336)]) = true := by
  decide +kernel

theorem gate_cover : TM.Look.Data.L12.B.g.all (fun r => allU.contains r.i) = true := by decide +kernel

theorem dn_cover : TM.Look.Data.L12.B.dn.all (fun r => allD.contains r.i) = true := by decide +kernel

end TM.Look.P12
