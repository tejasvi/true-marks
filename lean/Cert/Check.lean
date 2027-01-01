/-
Cert.Check: the check of one row of an embedding table, written for Lean's kernel (core Lean only, no Mathlib, no native code).
A row is stored as one natural number: entry c is the 16-bit field number c (the bfloat16 bits exactly as in the checkpoint file).
The veto is stored the same way: field c = |v_c| + 32768 * (1 if v_c < 0), |v_c| < 32768.
Thresholds are stored the same way: field c = the bits of a bfloat16 number; every entry of column c must be at least that large.
One pass over the fields (binary splitting into chunks of 256) adds up, in ONE natural number with fields 2^512 apart:
  the number of bad entries (exponent above 146, i.e. size 2^20 or more, or minus zero, or smaller than the column's threshold),
  the products |v_c| * |E_c| with equal signs (pos) and with opposite signs (neg), in units of 2^-133,
  the squares |E_c|^2 (sq), in units of 2^-266.
The row passes if there is no bad entry and  N = 99 neg - 101 pos > 0  and  d N^2 eden 4^Ks >= 10000 Kn^2 (sq eden + enum d 2^266),
which says (Cert.Sound) that  sum v_c E_c + (sum |v_c E_c|)/100 <= -(Kn / 2^Ks) * sqrt(mean E^2 + enum/eden).
-/
namespace Cert

/-- field number `c` (16 bits) of a packed row -/
def fld (P c : Nat) : Nat := P / 2 ^ (16 * c) % 65536

/-- size of a bfloat16 bit pattern in units of 2^-133 -/
def magOf (b : Nat) : Nat :=
  if b / 128 % 256 = 0 then b % 128 else (128 + b % 128) * 2 ^ (b / 128 % 256 - 1)

/-- 1 for a bad entry: exponent field above 146 (size 2^20 or more, infinity, NaN), or minus zero, or smaller than the threshold `tb`
(plus zero passes only where the threshold is zero) -/
def bad (b tb : Nat) : Nat := if b / 128 % 256 ≤ 146 ∧ (b % 32768 ≠ 0 ∨ b = 0) ∧ magOf tb ≤ magOf b then 0 else 1

/-- the contribution of one entry `b` with veto field `vb` and threshold field `tb` -/
def leaf (b vb tb : Nat) : Nat :=
  bad b tb + (if b / 32768 = vb / 32768 then vb % 32768 * magOf b * 2 ^ 512 else vb % 32768 * magOf b * 2 ^ 1024) +
    magOf b * magOf b * 2 ^ 1536

/-- binary splitting over 2^k fields -/
def go : Nat → Nat → Nat → Nat → Nat
  | 0, P, Q, R => leaf (P % 65536) (Q % 65536) (R % 65536)
  | k+1, P, Q, R => go k (P % 2 ^ (16 * 2 ^ k)) (Q % 2 ^ (16 * 2 ^ k)) (R % 2 ^ (16 * 2 ^ k)) +
      go k (P / 2 ^ (16 * 2 ^ k)) (Q / 2 ^ (16 * 2 ^ k)) (R / 2 ^ (16 * 2 ^ k))

/-- `n` chunks of 256 fields -/
def rowGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1, P, Q, R => go 8 (P % 2 ^ 4096) (Q % 2 ^ 4096) (R % 2 ^ 4096) + rowGo n (P / 2 ^ 4096) (Q / 2 ^ 4096) (R / 2 ^ 4096)

/-- the decision on the sums `r` of one row -/
def verdict (r d Kn Ks enum eden : Nat) : Bool :=
  Nat.beq (r % 2 ^ 512) 0 &&
  Nat.blt (101 * (r / 2 ^ 512 % 2 ^ 512)) (99 * (r / 2 ^ 1024 % 2 ^ 512)) &&
  Nat.ble (10000 * Kn * Kn * (r / 2 ^ 1536 * eden + enum * d * 2 ^ 266))
    (d * ((99 * (r / 2 ^ 1024 % 2 ^ 512) - 101 * (r / 2 ^ 512 % 2 ^ 512)) * (99 * (r / 2 ^ 1024 % 2 ^ 512) - 101 * (r / 2 ^ 512 % 2 ^ 512))) * eden * 4 ^ Ks)

/-- the check of one row `P` of width `d` (a multiple of 256) against the veto `Q` and the thresholds `R` -/
def rowChk (P Q R d Kn Ks enum eden : Nat) : Bool := verdict (rowGo (d / 256) P Q R) d Kn Ks enum eden

/-- the rows of a list, the first one with number `b`; rows whose number is in `skip` are not checked -/
def allChkFrom (Q R d Kn Ks enum eden : Nat) (skip : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | b, P :: Ps => (skip.contains b || rowChk P Q R d Kn Ks enum eden) && allChkFrom Q R d Kn Ks enum eden skip (b + 1) Ps

end Cert
