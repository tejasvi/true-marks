/-
Models.Qwen3_4B.V40.Lo: the margin of v40 in both directions.  `Kn40` of P40 is ceil(109727/10 * 2^64): the table certificate
of v40 proves the margin Kn40 / 2^64, which is at least K40 = 109727/10.  A block check needs a margin at most K40, so it takes
`Kn40lo` = floor(109727/10 * 2^64).  (P40 stays as the certificate was built with it.)
-/
import Models.Qwen3_4B.V40.P40

namespace Models.Qwen3_4B.V40

/-- the margin of v40 rounded down: floor(109727/10 * 2^64), for block checks (a margin at most K40) -/
def Kn40lo : Nat := 202410588697592797016883

/-- Kn40lo / 2^64 <= 109727/10 -/
theorem Kn40lo_le : Kn40lo * 10 ≤ 109727 * 2 ^ 64 := by decide

/-- 109727/10 <= Kn40 / 2^64 (the certificate's margin is at least K40) -/
theorem le_Kn40 : 109727 * 2 ^ 64 ≤ Kn40 * 10 := by decide

end Models.Qwen3_4B.V40
