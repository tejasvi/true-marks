/- The tie of layer 2: the data read back out of the built file (TM.FileTie.Parse.L02) equals the Lean data of the proofs (TM.Parse.Data.L02),
list by list and as a whole, by rfl (definitional equality checked by the kernel). -/
import TM.FileTie.Parse.L02
import TM.Parse.Data.L02

namespace TM.FileTie.Tie02

theorem tie_q : TM.FileTie.Parse.L02.q = TM.Parse.Data.L02.q := rfl
theorem tie_k : TM.FileTie.Parse.L02.k = TM.Parse.Data.L02.k := rfl
theorem tie_v : TM.FileTie.Parse.L02.v = TM.Parse.Data.L02.v := rfl
theorem tie_o : TM.FileTie.Parse.L02.o = TM.Parse.Data.L02.o := rfl
theorem tie_g_0 : TM.FileTie.Parse.L02.g_0 = TM.Parse.Data.L02.g_0 := rfl
theorem tie_g : TM.FileTie.Parse.L02.g = TM.Parse.Data.L02.g := rfl
theorem tie_u_0 : TM.FileTie.Parse.L02.u_0 = TM.Parse.Data.L02.u_0 := rfl
theorem tie_u : TM.FileTie.Parse.L02.u = TM.Parse.Data.L02.u := rfl
theorem tie_dn_0 : TM.FileTie.Parse.L02.dn_0 = TM.Parse.Data.L02.dn_0 := rfl
theorem tie_dn : TM.FileTie.Parse.L02.dn = TM.Parse.Data.L02.dn := rfl
theorem tie_qn : TM.FileTie.Parse.L02.qn = TM.Parse.Data.L02.qn := rfl
theorem tie_kn : TM.FileTie.Parse.L02.kn = TM.Parse.Data.L02.kn := rfl
theorem tie_layer : TM.FileTie.Parse.L02.B = TM.Parse.Data.L02.B := rfl

end TM.FileTie.Tie02

#print axioms TM.FileTie.Tie02.tie_q
#print axioms TM.FileTie.Tie02.tie_k
#print axioms TM.FileTie.Tie02.tie_v
#print axioms TM.FileTie.Tie02.tie_o
#print axioms TM.FileTie.Tie02.tie_g_0
#print axioms TM.FileTie.Tie02.tie_g
#print axioms TM.FileTie.Tie02.tie_u_0
#print axioms TM.FileTie.Tie02.tie_u
#print axioms TM.FileTie.Tie02.tie_dn_0
#print axioms TM.FileTie.Tie02.tie_dn
#print axioms TM.FileTie.Tie02.tie_qn
#print axioms TM.FileTie.Tie02.tie_kn
#print axioms TM.FileTie.Tie02.tie_layer
