/- The tie of layer 10: the data read back out of the built file (TM.FileTie.Parse.L10) equals the Lean data of the proofs (TM.Look.Data.L10),
list by list and as a whole, by rfl (definitional equality checked by the kernel). -/
import TM.FileTie.Parse.L10
import TM.Look.Data.L10

namespace TM.FileTie.Tie10

theorem tie_q_0 : TM.FileTie.Parse.L10.q_0 = TM.Look.Data.L10.q_0 := rfl
theorem tie_q : TM.FileTie.Parse.L10.q = TM.Look.Data.L10.q := rfl
theorem tie_k_0 : TM.FileTie.Parse.L10.k_0 = TM.Look.Data.L10.k_0 := rfl
theorem tie_k : TM.FileTie.Parse.L10.k = TM.Look.Data.L10.k := rfl
theorem tie_v_0 : TM.FileTie.Parse.L10.v_0 = TM.Look.Data.L10.v_0 := rfl
theorem tie_v : TM.FileTie.Parse.L10.v = TM.Look.Data.L10.v := rfl
theorem tie_o_0 : TM.FileTie.Parse.L10.o_0 = TM.Look.Data.L10.o_0 := rfl
theorem tie_o : TM.FileTie.Parse.L10.o = TM.Look.Data.L10.o := rfl
theorem tie_g_0 : TM.FileTie.Parse.L10.g_0 = TM.Look.Data.L10.g_0 := rfl
theorem tie_g_1 : TM.FileTie.Parse.L10.g_1 = TM.Look.Data.L10.g_1 := rfl
theorem tie_g : TM.FileTie.Parse.L10.g = TM.Look.Data.L10.g := rfl
theorem tie_u_0 : TM.FileTie.Parse.L10.u_0 = TM.Look.Data.L10.u_0 := rfl
theorem tie_u_1 : TM.FileTie.Parse.L10.u_1 = TM.Look.Data.L10.u_1 := rfl
theorem tie_u : TM.FileTie.Parse.L10.u = TM.Look.Data.L10.u := rfl
theorem tie_dn_0 : TM.FileTie.Parse.L10.dn_0 = TM.Look.Data.L10.dn_0 := rfl
theorem tie_dn : TM.FileTie.Parse.L10.dn = TM.Look.Data.L10.dn := rfl
theorem tie_qn : TM.FileTie.Parse.L10.qn = TM.Look.Data.L10.qn := rfl
theorem tie_kn : TM.FileTie.Parse.L10.kn = TM.Look.Data.L10.kn := rfl
theorem tie_layer : TM.FileTie.Parse.L10.B = TM.Look.Data.L10.B := rfl

end TM.FileTie.Tie10

#print axioms TM.FileTie.Tie10.tie_q_0
#print axioms TM.FileTie.Tie10.tie_q
#print axioms TM.FileTie.Tie10.tie_k_0
#print axioms TM.FileTie.Tie10.tie_k
#print axioms TM.FileTie.Tie10.tie_v_0
#print axioms TM.FileTie.Tie10.tie_v
#print axioms TM.FileTie.Tie10.tie_o_0
#print axioms TM.FileTie.Tie10.tie_o
#print axioms TM.FileTie.Tie10.tie_g_0
#print axioms TM.FileTie.Tie10.tie_g_1
#print axioms TM.FileTie.Tie10.tie_g
#print axioms TM.FileTie.Tie10.tie_u_0
#print axioms TM.FileTie.Tie10.tie_u_1
#print axioms TM.FileTie.Tie10.tie_u
#print axioms TM.FileTie.Tie10.tie_dn_0
#print axioms TM.FileTie.Tie10.tie_dn
#print axioms TM.FileTie.Tie10.tie_qn
#print axioms TM.FileTie.Tie10.tie_kn
#print axioms TM.FileTie.Tie10.tie_layer
