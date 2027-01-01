/- TM.Look.P12ChkC: the erasures, in 6 parts (TM.Look.P12Data; one module per heavy check, within the memory cap). -/
import TM.Look.P12Data

set_option maxRecDepth 100000

namespace TM.Look.P12

open Cert TM.Parse

/-- the check of one erasure -/
def eraseOK : ℕ × ℕ → Bool := (fun e => restOf TM.Look.Data.L12.B.g e.1 == some [(1, 16640)] &&
    restOf TM.Look.Data.L12.B.u e.1 == some [(e.2, 14848)] && restOf TM.Look.Data.L12.B.dn e.2 == some [(e.1, 49024)] &&
    !anc.contains e.2)

theorem erase_chk0 : ((eraseU.drop 0).take 140).all eraseOK = true := by decide +kernel

theorem erase_chk1 : ((eraseU.drop 140).take 140).all eraseOK = true := by decide +kernel

theorem erase_chk2 : ((eraseU.drop 280).take 140).all eraseOK = true := by decide +kernel

theorem erase_chk3 : ((eraseU.drop 420).take 140).all eraseOK = true := by decide +kernel

theorem erase_chk4 : ((eraseU.drop 560).take 140).all eraseOK = true := by decide +kernel

theorem erase_chk5 : ((eraseU.drop 700).take 139).all eraseOK = true := by decide +kernel

theorem erase_chk : eraseU.all eraseOK = true := by
  have h : eraseU = (eraseU.drop 0).take 140 ++ (eraseU.drop 140).take 140 ++ (eraseU.drop 280).take 140 ++ (eraseU.drop 420).take 140 ++ (eraseU.drop 560).take 140 ++ (eraseU.drop 700).take 139 := by
    decide +kernel
  rw [h]
  simp only [List.all_append, erase_chk0, erase_chk1, erase_chk2, erase_chk3, erase_chk4, erase_chk5, Bool.and_self]

end TM.Look.P12
