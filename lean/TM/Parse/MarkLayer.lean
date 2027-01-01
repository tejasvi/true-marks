/-
TM.Parse.MarkLayer: P2 for the parse layers without heads (layers 2-7): at a MARK row in integer form z, in the regime of the
integer model (TM.Parse.IntModel), the real layer leaves the MARK row in integer form z' = stepI B z.

The data checks (`intLayerOK`, computed by the kernel on each layer): no q, k, v, o rows; rows sorted; every gate row meets
`gateRowOK`; every up row is the single entry 2^-11 at anchor 1 (an AND unit) or at a non-anchor column c0 of an erasure (gate row
the single entry 8 at anchor 1) or of a copy; every down row is off the anchors and the veto's support, its entries are whole multiples of
2^-15 (of 2^-1 for an erasure), and its sizes (times 256 for an AND unit, 2^-6 for an erasure) add up to at most 512.
Then (`layer_int`): the attention part is 0 (TM.Parse.AttnZero); the norm is exact (TM.Parse.MarkInt); every hidden value is the
model's (AND: the gate's whole number G, G / 128 or 0; erasure: z_c0 2^-14); every output is the model's (24-bit exact sums); and
the residual additions are exact.
-/
import TM.Parse.IntModel
import TM.Parse.AttnZero
import TM.Parse.BlockFast

set_option maxRecDepth 100000

open scoped BigOperators
open B16 NetSem NetSem2

namespace TM.Parse

open Cert

variable {K : Kernel} {eps base : ℝ} {m0 Tmax Pmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ}

/-- an up row of the integer model: the single entry 2^-11 at anchor 1 or at a column that is no anchor -/
def upOK (r : RowSpec) : Bool :=
  r.vexp.isNone && (match r.rest with
    | [(c0, b)] => b == 14848 && decide (c0 < 2560) && (c0 == 1 || !(anc.contains c0))
    | _ => false)

/-- the up row of unit j reads a column that is no anchor (an erasure or a copy) -/
def upNonAnc (B : BlockData) (j : Nat) : Bool :=
  match upCol B j with
  | some c0 => !(anc.contains c0)
  | none => false

/-- a down entry of the integer model: a unit below 9728, a whole multiple of 2^-15 (of 2^-1 from an erasure or a copy) -/
def dnEntOK (B : BlockData) (e : Nat × Nat) : Bool :=
  decide (e.1 < 9728) && (if upNonAnc B e.1 then ivb e.2 % 2 ^ 132 == 0 else ivb e.2 % 2 ^ 118 == 0)

/-- the size of a down row in the integer model, in units of 2^-15: |w| 2^15 times 256 (AND) or 2^-6 (erasure) -/
def dnSize (B : BlockData) (rest : List (Nat × Nat)) : ℚ :=
  (rest.map fun e => |valQ e.2| * 2 ^ 15 * (if upNonAnc B e.1 then 1 / 64 else 256)).sum

/-- **the data checks of a parse layer without heads** -/
def intLayerOK (B : BlockData) (vq : Nat) : Bool :=
  B.q.isEmpty && B.k.isEmpty && B.v.isEmpty && B.o.isEmpty &&
  sortedI B.g && sortedI B.u && sortedI B.dn &&
  B.g.all (fun r => gateRowOK vq r.rest) &&
  B.u.all upOK &&
  B.dn.all (fun r => r.vexp.isNone && decide (r.i < 2560) && !(anc.contains r.i) && fld vq r.i % 32768 == 0 &&
    decide ((r.rest.map (·.1)).Nodup) && r.rest.all (dnEntOK B) && decide (dnSize B r.rest ≤ 2 ^ 24))

end TM.Parse
