/-
TM.Parse.Test.BlockPlanted: a planted wrong fact is rejected.  TM.Parse.Test.L02bad is layer 2 with the veto exponent of its unit
0 lowered by one (17 to 16, below the least exponent that meets the gate clause 200 + 2 d B <= 2^kv Kn / 2 / 2^64).  The fast
block check computes false on it, and so does the joint paper's check.
-/
import TM.Parse.Test.L02bad
import TM.Parse.Veto

namespace TM.Parse.Test

open TM.Parse Cert Models.Qwen3_4B

theorem planted_fast : fastChk L02bad.B tq 2560 Kh 64 224448 ksAll = false := by decide +kernel

theorem planted_joint : blockChkB L02bad.B vq tq 2560 Kh 64 12 = false := by decide +kernel

end TM.Parse.Test
