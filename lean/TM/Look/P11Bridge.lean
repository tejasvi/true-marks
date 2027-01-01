/-
TM.Look.P11Bridge: P11 for the layer 11 of lemma L's assembly, TM.Look.P12.A11f (TM.Look.P12Row): the same layerOf term as
TM.Look.L11.A11 (TM.Look.L11Rows), so TM.Look.L11.p11 (TM.Look.P11Proof) proves it as it stands.
-/
import TM.Look.P11Proof
import TM.Look.P12Row

namespace TM.Look.L11

/-- **P11 for the layer of the assembly** (the input h11 of TM.MainRealCore) -/
theorem p11f : TM.Look.P11 TM.Look.P12.A11f (TM.Look.llW TM.Look.P12.A11f) := p11

end TM.Look.L11
