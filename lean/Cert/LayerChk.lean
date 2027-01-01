/-
Cert.LayerChk (core Lean only, no Mathlib, no native code): kernel-runnable checks of the weights of one original layer of a model,
on the stored bits, for the survival certificate (`NetSem2.LayerCertW`).
A row is stored as one natural number: entry c is the 16-bit field number c (the bfloat16 bits exactly as in the checkpoint file).
Certificate numbers are whole numbers in units of 2^-K, packed into one natural number per kind with fields of 64 or 128 bits.
The checks (`CertL.Sound` reads them as real statements):
* entries: the exponent field of every entry of a query, key, value, gate or up row is at most 140 (size below 2^14); of the norm
  weights at most 146 (below 2^20); of the output and down rows below 255 (finite);
* value, gate and up rows: the sum of the squares of (entry size) * (norm weight size), in units of 2^-532, is at most (a 2^-K)^2, and
  33 a Dn + 32 2^K <= 32 g with the row's numbers a, g (that is 33/32 * R * D + 1 <= G);
* output and down rows: c1 * sum_i (entry size) * (weight of i) + 32 2^(133+K) <= 32 B 2^133 (c1 = 66 for the output rows, whose
  weights are the value bounds, counted twice; 33 for the down rows), and the sum of the entry sizes is at most a limit;
* hidden units: 33 (gg + 2^K) gu + 32 2^(2K) <= 32 hh 2^K and the caps of `RowArW`.
-/
import Cert.Check

namespace CertL

open Cert

/-- field number `c` of width `w` bits -/
def fw (w P c : Nat) : Nat := P / 2 ^ (w * c) % 2 ^ w

/-- the exponent field of a bfloat16 bit pattern -/
def ex (b : Nat) : Nat := b / 128 % 256

/-- binary splitting over 2^k fields of two packed numbers (field widths `w1`, `w2`), adding up `leaf` -/
def gs (leaf : Nat → Nat → Nat) (w1 w2 : Nat) : Nat → Nat → Nat → Nat
  | 0, P, Q => leaf (P % 2 ^ w1) (Q % 2 ^ w2)
  | k+1, P, Q => gs leaf w1 w2 k (P % 2 ^ (w1 * 2 ^ k)) (Q % 2 ^ (w2 * 2 ^ k)) +
      gs leaf w1 w2 k (P / 2 ^ (w1 * 2 ^ k)) (Q / 2 ^ (w2 * 2 ^ k))

/-- `n` chunks of 256 fields -/
def cs (leaf : Nat → Nat → Nat) (w1 w2 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, P, Q => gs leaf w1 w2 8 (P % 2 ^ (w1 * 256)) (Q % 2 ^ (w2 * 256)) +
      cs leaf w1 w2 n (P / 2 ^ (w1 * 256)) (Q / 2 ^ (w2 * 256))

/-! ### leaves -/

/-- 1 if the exponent field is above `e` -/
def lE (e b _q : Nat) : Nat := if ex b ≤ e then 0 else 1

/-- a value, gate or up entry `b` with the norm weight `q`: 1 if the entry is 2^14 or more, and the square of the product of the sizes -/
def lS (b q : Nat) : Nat := (if ex b ≤ 140 then 0 else 1) + 2 ^ 512 * (magOf b * magOf q * (magOf b * magOf q))

/-- an output or down entry `b` with the weight `w`: 1 if it is not finite, its size times the weight, and its size -/
def lW (b w : Nat) : Nat := (if ex b = 255 then 1 else 0) + 2 ^ 512 * (magOf b * w + 2 ^ 512 * magOf b)

/-! ### one row -/

/-- `S 2^-532 <= (a 2^-K)^2` -/
def sqOk (K S a : Nat) : Bool := Nat.ble (S * 2 ^ (2 * K)) (a * a * 2 ^ 532)

/-- the verdict on the sums `r` of a value, gate or up row with its numbers `a`, `g` -/
def verS (K Dn r a g : Nat) : Bool :=
  Nat.beq (r % 2 ^ 512) 0 && sqOk K (r / 2 ^ 512) a && Nat.ble (33 * a * Dn + 32 * 2 ^ K) (32 * g) && Nat.ble g (2 ^ (40 + K))

/-- a value, gate or up row `P` of `nd` chunks, read after the norm `N` -/
def chkS (K Dn nd N P a g : Nat) : Bool := verS K Dn (cs lS 16 16 nd P N) a g

/-- the verdict on the sums `r` of an output or down row -/
def verW (K B c1 lim r : Nat) : Bool :=
  Nat.beq (r % 2 ^ 512) 0 && Nat.ble (c1 * (r / 2 ^ 512 % 2 ^ 512) + 32 * 2 ^ (133 + K)) (32 * B * 2 ^ 133) &&
    Nat.ble (r / 2 ^ 1024) lim

/-- an output or down row `P` of `nw` chunks with the weights `W` (fields of `ww` bits) -/
def chkW (K B c1 lim ww nw W P : Nat) : Bool := verW K B c1 lim (cs lW 16 ww nw P W)

/-- a query or key row `P` of `nd` chunks: every entry below 2^14 -/
def chkE (nd P : Nat) : Bool := Nat.beq (cs (lE 140) 16 16 nd P 0) 0

/-! ### lists of rows; the row numbers count from `b` -/

/-- the test of a value, gate or up row number `b` with the numbers `A`, `G` (fields of 64 bits) -/
def pS (K Dn nd N A G b P : Nat) : Bool := chkS K Dn nd N P (fw 64 A b) (fw 64 G b)

/-- the test of an output or down row -/
def pW (K B c1 lim ww nw W _b P : Nat) : Bool := chkW K B c1 lim ww nw W P

/-- the test of a query or key row -/
def pE (nd _b P : Nat) : Bool := chkE nd P

/-- every row of a list passes `p`, the first one with number `b` -/
def allIx (p : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | b, P :: Ps => p b P && allIx p (b + 1) Ps

theorem allIx_append (p : Nat → Nat → Bool) : ∀ (L1 L2 : List Nat) (b : Nat),
    allIx p b (L1 ++ L2) = (allIx p b L1 && allIx p (b + L1.length) L2)
  | [], L2, b => by simp [allIx]
  | P :: Ps, L2, b => by
    simp only [List.cons_append, allIx, List.length_cons]
    rw [allIx_append p Ps L2 (b + 1), Bool.and_assoc, show b + 1 + Ps.length = b + (Ps.length + 1) by omega]

/-! ### numbers of the hidden units, the norm weights, and the weights of the output rows -/

/-- hidden units `j < n`: `33/32 ((GG + 1) GU) + 1 <= HH` and the caps, in units of 2^-K -/
def hhOk (K GG GU HH : Nat) : Nat → Bool
  | 0 => true
  | j+1 => Nat.ble (33 * (fw 64 GG j + 2 ^ K) * fw 64 GU j + 32 * 2 ^ (2 * K)) (32 * fw 128 HH j * 2 ^ K) &&
      Nat.ble (fw 128 HH j) (2 ^ (80 + K)) && hhOk K GG GU HH j

/-- the weights of the output rows are the value bounds of the heads' groups: field `t = h * hd + f` of `WE` equals field
`(h / rep) * hd + f` of `GV` (`hd` = head size, `rep` = heads per group), for `t < n` -/
def weOk (rep hd WE GV : Nat) : Nat → Bool
  | 0 => true
  | t+1 => Nat.beq (fw 64 WE t) (fw 64 GV (t / hd / rep * hd + t % hd)) && weOk rep hd WE GV t

/-- a vector of `2^k` fields: every exponent field at most `e` -/
def vecOk (e k P : Nat) : Bool := Nat.beq (gs (lE e) 16 16 k P 0) 0

/-- a vector of `n` chunks: every exponent field at most `e` -/
def vecOkC (e n P : Nat) : Bool := Nat.beq (cs (lE e) 16 16 n P 0) 0

end CertL
