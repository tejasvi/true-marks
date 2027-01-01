/-
TM.Parse.Veto: the facts about the joint paper's veto of Qwen3-4B (Models.Qwen3_4B.vq, copied unchanged) that the fast block
check of the added layers needs, each computed once by the kernel: the veto's sum over the 4096 channels, and its encodings
2^k v_c for every veto exponent k that a layer of the true-marks file uses.  `Kh`: half the table certificate's margin Kn
(the margin agreed for the full veto, Kn / 2 / 2^64 = 24,986.6, so that the zeroed verdict row, margin 40,385, is covered too).
-/
import TM.Parse.BlockFast
import Models.Qwen3_4B.P

namespace TM.Parse

open Cert Models.Qwen3_4B

/-- half the table certificate's margin Kn (Ks = 64) -/
def Kh : Nat := 460922261460409401454200

theorem two_Kh : 2 * Kh = Kn := by decide

/-- the veto's sum over the channels c < 2^12 -/
theorem vsum12 : vSum vq 12 = 224448 := by decide +kernel

/-- the veto exponents of the true-marks layers 1-9 -/
def ksAll : List Int := [-4, 1, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 54, 55, 56, 57]

theorem veto_ks : ∀ k ∈ ksAll, vetoAll vq 12 k = true := by decide +kernel

end TM.Parse
