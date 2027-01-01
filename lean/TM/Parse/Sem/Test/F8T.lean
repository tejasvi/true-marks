/- TM.Parse.Sem.Test.F8T: a test of the combination step of TM.Parse.Sem.DMC.F8_all on the columns of F8_00. -/
import TM.Parse.Sem.DMC.F8_00

namespace TM.Parse.Sem.C8

set_option maxRecDepth 100000 in
theorem chkF_test : [43, 249, 420, 537, 612, 779, 902, 1060, 1126, 1185, 1269, 1416, 1537, 1683, 1814, 1962, 2144, 2214, 2318, 2421, 2542].all ok = true := by
  simp only [List.all_cons, List.all_nil, chkF_43, chkF_249, chkF_420, chkF_537, chkF_612, chkF_779, chkF_902, chkF_1060, chkF_1126, chkF_1185, chkF_1269, chkF_1416, chkF_1537, chkF_1683, chkF_1814, chkF_1962, chkF_2144, chkF_2214, chkF_2318, chkF_2421, chkF_2542, Bool.and_self, Bool.true_and, Bool.and_true]

end TM.Parse.Sem.C8
