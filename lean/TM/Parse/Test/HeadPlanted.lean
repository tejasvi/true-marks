/-
TM.Parse.Test.HeadPlanted: a planted wrong head fact is rejected.  Head 17 of the library reads distance 18 (R1.H4B.H17, one of
the certificates H17..H31 made for the file).  The planted claim says that it reads distance 19, with the same query pairs and
the same two bounds.  The profile run computes false on it: at n = 18 the score is above the lower bound of the target, so it is
above the upper bound that the planted claim puts on every other distance.
-/
import R1.H4B.H17

namespace TM.Parse.Test

open NetSem NetSem2 NetSem2.M3 Cert M6att R1.H4B.H17

/-- the planted condition: distance 19 in place of 18, everything else as in R1.H4B.H17.cond -/
def condBad (n : ℕ) (cur : List (ℤ × ℤ)) : Bool :=
  if n = 0 then true else if n = 19 then decide ((274573836526990902673542363976932446 : ℤ) ≤ dotL pr cur)
    else decide (dotL pr cur ≤ (190318118354143814447354391703153106 : ℤ))

theorem planted_head_distance :
    runC RotQwen3.WL condBad 4096 0 (RotQwen3.WL.map fun w => zpw w 0) = false := by decide +kernel

end TM.Parse.Test
