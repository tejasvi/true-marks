/-
TM.Look.P10Ye3: the record units of layer 10 at a YES or GIVEN row behind a MARK, checked by the kernel.
With the found copy 51 x 2^-43, the DF copy 51 x 2^-49 df and the unit's own bit copy 51 x 2^-49 bit (normalised), every record
unit's gate is a whole multiple of 16: -26201 (column 10, 197/64 x -136192) + 26112 (column 154, the found copy x 2^56)
+ 102 df or 51 df (column 161, the DF copy x 2^54 or 2^53) + 51 bit or -51 bit (its bit column x 2^53 or -2^53), in units of
16 (`g16`).  For the three cases (df, bit) = (0, 0), (1, 0), (1, 1) every gate is 13 x 16 = 208 (the unit fires) or at most
-8 x 16 = -128.  The down rows of the copy columns: every record unit writing to copy column i reads the bit of column i (the
found unit reads none and writes column 0), and the signed count of firing writers is the record's code: column 0 (found) df,
column 1 (DF) 0, a name column +-1 by the bit when df, a value column 1 when df and the bit.
-/
import TM.Look.P10Ye2

set_option maxRecDepth 100000

namespace TM.Look.P10A

open Cert TM.Look.P10C TM.Look.P10M

/-- an entry of a record unit's gate row: column 10, the found copy, the DF copy, or one bit copy -/
def entOK16 (e : ℕ × ℕ) : Bool :=
  e == (10, 51205) || e == (154, 23424) || (e.1 == 161 && (e.2 == 23168 || e.2 == 23040)) ||
    (decide (e.1 ∈ Q4.colCopy.drop 2) && (e.2 == 23040 || e.2 == 55808))

/-- the extra (bit) column of a record unit's gate row -/
def extraCol (rest : List (ℕ × ℕ)) : Option ℕ := (rest.find? (fun e => e.1 != 10 && e.1 != 154 && e.1 != 161)).map (·.1)

/-- a record unit's gate row: those entries, distinct columns, with column 10, the found copy and the DF copy, and every other
entry at the one extra column -/
def recRestOK (rest : List (ℕ × ℕ)) : Bool :=
  rest.all entOK16 && decide (rest.map (·.1)).Nodup && rest.any (· == (10, 51205)) && rest.any (· == (154, 23424)) &&
    rest.any (fun e => e.1 == 161) && rest.all (fun e => e.1 == 10 || e.1 == 154 || e.1 == 161 || extraCol rest == some e.1)

/-- the product of one entry with the normalised record row, in units of 16 -/
def prod16 (df bit : Bool) (e : ℕ × ℕ) : ℤ :=
  if e.1 = 10 then -26201 else if e.1 = 154 then 26112 else
    if e.1 = 161 then (if e.2 = 23168 then 102 else 51) * (if df then 1 else 0) else
      (if e.2 = 23040 then 51 else -51) * (if bit then 1 else 0)

/-- the gate in units of 16 -/
def g16 (rest : List (ℕ × ℕ)) (df bit : Bool) : ℤ := (rest.map (prod16 df bit)).sum

/-- the three cases of (DF, own bit) behind a MARK (no bit without DF) -/
def cases3 : List (Bool × Bool) := [(false, false), (true, false), (true, true)]

def recGateOK (r : RowSpec) : Bool :=
  r.vexp == some 56 && recRestOK r.rest && decide (r.rest.length ≤ 4) &&
    cases3.all (fun cb => (g16 r.rest cb.1 cb.2 == 13 || decide (g16 r.rest cb.1 cb.2 ≤ -8)) &&
      decide (|g16 r.rest cb.1 cb.2| ≤ 256))

/-- unit j fires in the case (df, bit) -/
def fires (j : ℕ) (df bit : Bool) : Bool := match gRow j with
  | some r => g16 r.rest df bit == 13
  | none => false

/-- the signed count of firing record writers of a down row -/
def outSum (rest : List (ℕ × ℕ)) (df bit : Bool) : ℤ :=
  (rest.map (fun e => if recUnit e.1 then (if e.2 = 15104 then 1 else -1) * (if fires e.1 df bit then 1 else 0) else 0)).sum

/-- the record's code in copy column i -/
def expectOut (i : ℕ) (df bit : Bool) : ℤ :=
  if i = 0 then (if df then 1 else 0) else if i = 1 then 0 else
    if i < 24 then (if df then (if bit then 1 else -1) else 0) else (if df && bit then 1 else 0)

def dnRecOK (i : ℕ) : Bool := match dRow (Q4.colCopy.getD i 0) with
  | some r => r.rest.all (fun e => !recUnit e.1 || (e.2 == 15104 || e.2 == 47872) && (match gRow e.1 with
      | some g => extraCol g.rest == (if i = 0 then none else some (Q4.colCopy.getD i 0))
      | none => false)) &&
    cases3.all (fun cb => outSum r.rest cb.1 cb.2 == expectOut i cb.1 cb.2)
  | none => false

theorem rec_ok : (List.range 200).all (fun j => !recUnit j || (match gRow j with | some r => recGateOK r | none => false)) = true := by
  decide +kernel

theorem dn_rec_ok : (List.range 60).all dnRecOK = true := by decide +kernel

/-- the down rows are short, and the rows of the payload columns have no record unit -/
theorem dn_short : TM.Look.Data.L10.B.dn.all (fun r => decide (r.rest.length ≤ 8)) = true ∧
    payloadCols.all (fun c => match dRow c with
      | some r => r.rest.all (fun e => !recUnit e.1)
      | none => true) = true := by decide +kernel

end TM.Look.P10A
