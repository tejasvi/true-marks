/-
TM.Parse.IntModel: the integer model of one parse layer at a MARK.  This file is the interface between the two halves of lemma
(P): P2 (the real rows compute exactly these values) and P5 (the values compose to `ParseRow` of the parsed line).
Changed only together with both halves.

A MARK row in integer form (TM.Parse.MarkInt.IntRow) is given by whole numbers z : ℕ → ℤ: 1.0 at the ten anchors, z_c 2^-14 at
every other column (codes 1, signed slot codes ±1, payload codes 2^8).  A layer is block data B (TM.Parse.Data.LNN.B).  Its units
are read off the data by their up row, the single entry 2^-11 at one column c0:
* c0 = anchor 1 (AND units and FEAT units): the up value is 2^-7;
* c0 another column (erasures, gate 8 at anchor 1, and conditional copies, an AND gate): the up value is z_c0 2^-21.
A unit whose gate row reads a head output column (a FEAT unit: the class gates of layer 1, the name gates of layers 8, 9) fires
or not as given from outside (`fired`, from the heads and the gate certificates): its hidden value is then 1, else 0.  Every other
unit has the gate the whole number G = `gateI` (16 w at an anchor, w 2^-10 z_c elsewhere), and the hidden value G times the up
value when G >= 128, else 0: G / 128 for an AND unit, z_c0 2^-14 for an erasure or a copy whose gate is 128.  An up row at a head
output column (the erasure of a head's copy) gives 0: the integer row keeps 0 at the head output columns.  The layer's output at
column c is the down row of c applied to the hidden values (`outI`), and the new integer row is z_c + 2^14 outI (`stepI`).
`Regime` lists what the real computation needs of z: every gate of a non-FEAT unit 0, at most -128, or 128 n with 1 <= n <= 256,
and n = 1 when its up row reads a column other than an anchor; every new entry a whole number of size at most 256; 0 on the
veto's support; within the norm budget.

Head output columns (`hcols`): the o rows' output columns of the layer (empty for layers 2-7).
-/
import TM.Parse.MarkUnit
import TM.Parse.Feat

namespace TM.Parse

open Cert

/-- the value of a bit pattern, as a rational number -/
def valQ (b : Nat) : ℚ := (ivb b : ℚ) / 2 ^ 133

/-- the head output columns of a layer: the output columns of its o rows -/
def hcols (B : BlockData) : List Nat := B.o.map (·.i)

/-- the rest of the row with index i of a matrix, if there is one -/
def restOf (rows : List RowSpec) (i : Nat) : Option (List (Nat × Nat)) := (rows.find? (fun r => r.i == i)).map (·.rest)

/-- the column an up row reads, if it is the single entry 2^-11 (bits 14848) -/
def upCol (B : BlockData) (j : Nat) : Option Nat :=
  match restOf B.u j with
  | some [(c, 14848)] => some c
  | _ => none

/-- unit j is an erasure: gate row the single entry 8 (bits 16640) at anchor 1 -/
def isErase (B : BlockData) (j : Nat) : Bool := restOf B.g j == some [(1, 16640)]

/-- the gate row of unit j reads a head output column -/
def readsHead (B : BlockData) (j : Nat) : Bool :=
  match restOf B.g j with
  | some rest => rest.any fun e => (hcols B).contains e.1
  | none => false

/-- the whole number the gate of unit j computes at the integer row z -/
def gateI (B : BlockData) (z : ℕ → ℤ) (j : Nat) : ℤ :=
  match restOf B.g j with
  | some rest => gateZ rest z
  | none => 0

/-- the normalised entry of column c at a MARK row in integer form z: 16 at an anchor, z_c 2^-10 elsewhere -/
def xhatQ (z : ℕ → ℤ) (c : Nat) : ℚ := if c ∈ anc then 16 else (z c : ℚ) / 1024

/-- **the hidden value of unit j** in the integer model -/
def hidI (B : BlockData) (z : ℕ → ℤ) (fired : ℕ → Bool) (j : Nat) : ℚ :=
  match restOf B.u j with
  | some [(c0, bu)] =>
    if readsHead B j then (if fired j then 1 else 0)
    else if (hcols B).contains c0 then 0
    else if 128 ≤ gateI B z j then (gateI B z j : ℚ) * (valQ bu * xhatQ z c0) else 0
  | _ => 0

/-- **the output of the layer's MLP at column c** in the integer model -/
def outI (B : BlockData) (z : ℕ → ℤ) (fired : ℕ → Bool) (c : Nat) : ℚ :=
  match restOf B.dn c with
  | some rest => (rest.map fun e => valQ e.2 * hidI B z fired e.1).sum
  | none => 0

/-- **the new integer row** after the layer (a rational number; the regime asks for a whole number) -/
def stepI (B : BlockData) (z : ℕ → ℤ) (fired : ℕ → Bool) (c : Nat) : ℚ := (z c : ℚ) + 2 ^ 14 * outI B z fired c

/-- the squares of the non-anchor entries of an integer row, in units of 2^-28 -/
def sqI (z : ℕ → ℤ) : ℤ := ((List.range 2560).map fun c => if c ∈ anc then 0 else z c ^ 2).sum

/-- **the regime** in which the real layer computes the integer model, for the integer row z before the layer and the new row
z' (z' c = stepI B z fired c as a whole number) -/
structure Regime (B : BlockData) (vq : Nat) (z : ℕ → ℤ) (fired : ℕ → Bool) (z' : ℕ → ℤ) : Prop where
  /-- every gate of an AND unit is 0, at most -128, or 128 n with 1 <= n <= 256 -/
  gate : ∀ j < 9728, readsHead B j = false →
    gateI B z j = 0 ∨ gateI B z j ≤ -128 ∨ ∃ n : ℤ, 1 ≤ n ∧ n ≤ 256 ∧ gateI B z j = 128 * n
  /-- a unit whose up row reads a column other than an anchor (an erasure or a copy) has the gate 0, at most -128, or 128 -/
  copy : ∀ j < 9728, readsHead B j = false → (∀ c0, upCol B j = some c0 → c0 ∉ anc) →
    gateI B z j = 0 ∨ gateI B z j ≤ -128 ∨ gateI B z j = 128
  /-- the new row is the model's, a whole number at every column -/
  step : ∀ c < 2560, (z' c : ℚ) = stepI B z fired c
  /-- every entry of the new row is at most 256 in size, and every change too -/
  small : ∀ c < 2560, |z' c| ≤ 256 ∧ |z' c - z c| ≤ 256
  /-- the new row is 0 on the veto's support and at the anchors' integer part -/
  veto : ∀ c < 2560, fld vq c % 32768 ≠ 0 → z' c = 0
  /-- the norm budget of the new row: squares at most 0.0356 (in units of 2^-28: 0.0356 2^28 = 9556302.2) -/
  budget : sqI z' ≤ 9556302

/-! ## Which units fire in the layers with heads (layers 1, 8, 9)

`win p` is the token at place p before the MARK (p = 1..32).  Layer 1: the class unit of place p and token t (TM.Parse.Feat.featL1)
fires exactly when win p = t.  Layers 8, 9: the name unit of slot s and token t (featL8, featL9) fires exactly when the slot has a
selected place (flag = 1) and the token there is t; the selected place is the position of the selection code 1 among the slot's
32 selection columns (TM.Parse.Feat.selCols: Bk[1..31] and DIST0_default for slot 0, DIST[s][1..32] otherwise). -/

/-- the flag of slot s: the sum of the codes of its first 31 selection columns -/
def flag (z : ℕ → ℤ) (s : Nat) : ℤ := (((selCols.getD s []).take 31).map z).sum

/-- the place that slot s selects: the position (from 1) of the first selection column with code 1; 32 if none -/
def selPlace (z : ℕ → ℤ) (s : Nat) : Nat := (((selCols.getD s []).findIdx? fun c => z c == 1).map (· + 1)).getD 32

/-- layer 1: the class unit j fires when the token at its place is its token -/
def fired1 (win : ℕ → ℕ) (j : Nat) : Bool :=
  match featL1.find? (fun e => e.1 == j) with
  | some (_, p, t) => win p == t
  | none => false

/-- layers 8, 9 (tbl = featL8, featL9): the name unit j of slot s fires when the slot selects a place holding its token -/
def firedS (tbl : List (Nat × Nat × Nat)) (win : ℕ → ℕ) (z : ℕ → ℤ) (j : Nat) : Bool :=
  match tbl.find? (fun e => e.1 == j) with
  | some (_, s, t) => flag z s == 1 && win (selPlace z s) == t
  | none => false

end TM.Parse
