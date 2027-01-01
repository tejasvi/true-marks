/-
Cert.LayerHead (core Lean only): kernel-runnable check of the output head for one answer vector u and target token r
(`NetSem2.AnsSpec2`, read as real statements by `Cert.LayerHeadSound`).
A head row is stored as one natural number (16-bit fields, the bfloat16 bits of the checkpoint).  The final norm weight and u are stored
together in one natural number Q with 32-bit fields: field c = (bits of fnorm_c) + 65536 * (|u_c| + 32768 * (1 if u_c < 0)).
For every row t the kernel adds up, in one pass, 1 for every entry of size 2^14 or more, the entry sizes (units 2^-133), the sizes of
head * fnorm (units 2^-266), and the products head * fnorm * u with positive and with negative sign (units 2^-266), and checks:
no large entry; sum of sizes <= 2^20; sum |head fnorm| <= Wm 2^-266; for t = r the sums are Pr, Nr; for t != r
(D_r + D_t)/32 + mn 2^-ms <= L_r - L_t, with L = P - N and D = P + N.
-/
import Cert.LayerChk

namespace CertL

open Cert

/-- the sign bit of a bfloat16 pattern or of a field of u -/
def sg (b : Nat) : Nat := b / 32768 % 2

/-- the product of the sizes of head entry `h`, fnorm entry `f` and |u| (field `uf`), if its sign is positive -/
def hPos (h f uf : Nat) : Nat := if (sg h + sg f + sg uf) % 2 = 0 then magOf h * magOf f * (uf % 32768) else 0

/-- the same if its sign is negative -/
def hNeg (h f uf : Nat) : Nat := if (sg h + sg f + sg uf) % 2 = 0 then 0 else magOf h * magOf f * (uf % 32768)

/-- one entry of a head row with the combined field `q` of fnorm and u -/
def lH (h q : Nat) : Nat :=
  (if ex h ≤ 140 then 0 else 1) + 2 ^ 512 * (magOf h + 2 ^ 512 * (magOf h * magOf (q % 65536) + 2 ^ 512 *
    (hPos h (q % 65536) (q / 65536 % 65536) + 2 ^ 512 * hNeg h (q % 65536) (q / 65536 % 65536))))

/-- the verdict on the parts of the sums of row `b` -/
def verH2 (R0 Pr Nr Wm mn ms b Bs As Ws Ps Ns : Nat) : Bool :=
  Nat.beq Bs 0 && Nat.ble As (2 ^ 153) && Nat.ble Ws Wm &&
    (if b = R0 then Nat.beq Ps Pr && Nat.beq Ns Nr
     else Nat.ble ((Pr + Nr + Ps + Ns) * 2 ^ ms + 32 * mn * 2 ^ 266 + 32 * 2 ^ ms * (Nr + Ps)) (32 * 2 ^ ms * (Pr + Ns)))

/-- the verdict on the sums `r` of row `b` -/
def verH (R0 Pr Nr Wm mn ms b r : Nat) : Bool :=
  verH2 R0 Pr Nr Wm mn ms b (r % 2 ^ 512) (r / 2 ^ 512 % 2 ^ 512) (r / 2 ^ 1024 % 2 ^ 512) (r / 2 ^ 1536 % 2 ^ 512) (r / 2 ^ 2048)

/-- the test of head row number `b` (1024 entries) -/
def pH (R0 Pr Nr Wm mn ms Q b P : Nat) : Bool := verH R0 Pr Nr Wm mn ms b (cs lH 16 32 4 P Q)

/-- the low half of every field of Q is the stored final norm weight, and |u_c| <= 256, for c < n -/
def qOk (FN Q : Nat) : Nat → Bool
  | 0 => true
  | c+1 => Nat.beq (fw 32 Q c % 65536) (fw 16 FN c) && Nat.ble (fw 32 Q c / 65536 % 32768) 256 && qOk FN Q c

end CertL
