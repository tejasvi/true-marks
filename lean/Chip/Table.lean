/-
Chip.Table: what the attention heads compute, in exact arithmetic, over the positions of a run.

At every position a value head first multiplies its state by its decay (1, 1/2 or 0), then, if a key row is chosen and the write gate is open,
overwrites that row by the channels of the value, then reads the rows that the query chooses.  The read is divided by the constant part of what
was read, so that every column comes out in fixed units; it goes through the output gates into the columns of the residual stream.
-/
import Chip.Heads
import Chip.Sem

open scoped BigOperators

namespace Chip

/-- the values at every position -/
abbrev Vals := ℕ → Val

/-- the weight of a channel `k` positions back -/
def tapAt (t : List ℤ) (k : ℕ) : ℤ := t.getD k 0

/-- a channel at position `n`, before the activation: the weighted sum over the last four positions -/
def chv (σ : Vals) (n : ℕ) (c : Ch) : ℚ :=
  (tapAt c.t 0 : ℚ) * ev (σ n) c.f + (tapAt c.t 1 : ℚ) * ev (σ (n - 1)) c.f + (tapAt c.t 2 : ℚ) * ev (σ (n - 2)) c.f +
    (tapAt c.t 3 : ℚ) * ev (σ (n - 3)) c.f

/-- the state of a value head: a number for each row and column -/
abbrev St := ℕ → ℕ → ℚ

/-- the rows whose channels are positive -/
def rowsOn (σ : Vals) (n : ℕ) (cs : List Ch) : List ℕ := (cs.filter fun c => decide (0 < chv σ n c)).map (·.i)

/-- the factor of the decay selector: 1 at 0, 1/2 at 110, 0 at 238 (the only values that occur) -/
def fade (a : ℚ) : ℚ := if a = 0 then 1 else if a = 110 then 1 / 2 else 0

/-- the written row: the channels of the value after the activation -/
def newRow (σ : Vals) (n : ℕ) (vs : List Ch) (c : ℕ) : ℚ :=
  match vs.find? fun v => Nat.beq v.i c with
  | none => 0
  | some v => max (chv σ n v) 0

/-- the state after position `n` -/
def stepSt (σ : Vals) (n : ℕ) (ks : List Ch) (h : VH) (S : St) : St := fun r c =>
  if r ∈ rowsOn σ n ks ∧ 0 < ev (σ n) h.b then newRow σ n h.v c else fade (ev (σ n) h.a) * S r c

/-- the sum of some rows in one column, divided by an eighth of their sum in the constant column -/
def readCol (S : St) (rows : List ℕ) (c : ℕ) : ℚ :=
  if (rows.map (S · 0)).sum = 0 then 0 else (rows.map (S · c)).sum * 8 / (rows.map (S · 0)).sum

/-- what a value head adds to value `v` -/
def vhOut (σ : Vals) (n : ℕ) (qs : List Ch) (h : VH) (S : St) (v : ℕ) : ℚ :=
  (h.out.map fun o => if o.2.1 = v then (o.2.2 : ℚ) * (max (ev (σ n) ((h.z.find? fun z => Nat.beq z.1 o.1).getD (0, [])).2) 0 * readCol S (rowsOn σ n qs) o.1) else 0).sum

/-- what a key head adds to value `v`; `S x` is the state of its value head `x` -/
def hdOut (σ : Vals) (n : ℕ) (h : HD) (S : ℕ → St) (v : ℕ) : ℚ :=
  (numbered (fun x (w : VH) => vhOut σ n h.q w (S x) v) 0 h.vh).sum

/-- what a list of key heads adds to value `v`; `S j x` is the state of value head `x` of key head `j` -/
def partOut (σ : Vals) (n : ℕ) (hs : List HD) (S : ℕ → ℕ → St) (v : ℕ) : ℚ :=
  (numbered (fun j (h : HD) => hdOut σ n h (S j) v) 0 hs).sum

/-! ### when the exact semantics is the one of the layer

The layer divides keys and queries by their length and the read by its root mean square.  This is what `stepSt` and `readCol` say as long as at
most one key row is chosen, one or two query rows are chosen, all chosen channels carry 128 and all others at most -128, the write gate stands at
128 or at most at -128, and the constant part of the read dominates.  `Tame` collects these conditions. -/

/-- a selecting channel is far from the kink of its activation -/
def Sharp (y : ℚ) : Prop := y = 128 ∨ y ≤ -128

/-- the conditions under which the exact semantics is the one of the layer, for a key head at position `n` -/
structure Tame (σ : Vals) (n : ℕ) (h : HD) : Prop where
  q : ∀ c ∈ h.q, Sharp (chv σ n c)
  k : ∀ c ∈ h.k, Sharp (chv σ n c)
  q2 : (rowsOn σ n h.q).length ≤ 2
  k1 : (rowsOn σ n h.k).length ≤ 1
  b : ∀ v ∈ h.vh, Sharp (ev (σ n) v.b)
  a : ∀ v ∈ h.vh, ev (σ n) v.a = 0 ∨ ev (σ n) v.a = 110 ∨ ev (σ n) v.a = 238

/-! ### a run of the exact machine -/

/-- the key heads of each attention part -/
def headsOf : ℕ → List HD
  | 1 => heads1
  | 3 => heads3
  | 5 => heads5
  | 7 => heads7
  | 9 => heads9
  | 11 => heads11
  | 13 => heads13
  | 15 => heads15
  | 17 => heads17
  | 19 => heads19
  | _ => []

/-- states: attention part, key head, value head, position -/
abbrev States := ℕ → ℕ → ℕ → ℕ → St

/-- the states follow the positions from `st` on -/
def Follows (σ : Vals) (S : States) (st : ℕ) : Prop :=
  ∀ n, st < n → ∀ l j x, ∀ h : HD, (headsOf l)[j]? = some h → ∀ v : VH, h.vh[x]? = some v → S l j x n = stepSt σ n h.k v (S l j x (n - 1))

end Chip
