/-
Cert.LayerHead4B (core Lean only): the kernel-runnable head check of `Cert.LayerHead` for head rows of 2560
entries (Qwen3-4B; paper 1's `CertL.pH` is written for 1024 = 256 * 4 entries, this one sums 256 * 10).  Read as real statements by
`Cert.LayerHeadSound4B`.
-/
import Cert.LayerHead

namespace CertL4B

open Cert CertL

/-- the test of head row number `b` (2560 entries) -/
def pH4 (R0 Pr Nr Wm mn ms Q b P : Nat) : Bool := verH R0 Pr Nr Wm mn ms b (cs lH 16 32 10 P Q)

end CertL4B
