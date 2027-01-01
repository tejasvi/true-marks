/-
TM.Look.P10Chk: the units of layer 10 (TM.Look.Data.L10), checked by the kernel.
* 81 record units (indices 0..80): gate row 2^56 v40 with col 10 at -136192 first and then entries at copy columns only, of
  sizes adding up to at most 2^56 + 2^54 + 2^53; up row the single entry 2^-10 at col 10.
* 119 erasure units (indices 81..199): gate row 2^7 v40 - 120 e_1 + 128 e_17; up row the single entry 2^-11 at a copy or
  payload column.
* no other unit has a gate row or an up row.
* the down rows: one for each copy or payload column c, with one entry -1 of the erasure unit that reads c, every other entry
  +-2^-9 of a record unit, no unit twice; no other down rows.
* columns 1, 10, 17 and the copy and payload columns are off the support of v40, and the support of v40 lies in the veto
  support of the interface.
-/
import TM.Look.Data.L10
import TM.Look.Veto40
import TM.Look.Inner

namespace TM.Look.P10C

open Cert

/-- the block data of layer 10 -/
abbrev B : BlockData := TM.Look.Data.L10.B

/-- the gate row of unit j -/
def gRow (j : Nat) : Option RowSpec := B.g.find? (fun r => r.i == j)
/-- the up row of unit j -/
def uRow (j : Nat) : Option RowSpec := B.u.find? (fun r => r.i == j)
/-- the down row of column c -/
def dRow (c : Nat) : Option RowSpec := B.dn.find? (fun r => r.i == c)

/-- the columns that the erasure units clear at a MARK: the 60 copy columns and the payload -/
def erCols : List Nat := Q4.colCopy ++ payloadCols

/-- the gate row of an erasure unit -/
def isErGate (r : RowSpec) : Bool := r.vexp == some 7 && r.rest == [(1, 49904), (17, 17152)]

/-- the entries of a record unit's gate row after col 10: copy columns, sizes adding up to at most 2^56 + 2^54 + 2^53 (in
units of 2^-300) -/
def recTailOK (es : List (Nat × Nat)) : Bool :=
  es.all (fun e => decide (e.1 ∈ Q4.colCopy)) && decide (restSum es ≤ (2 ^ 189 + 2 ^ 187 + 2 ^ 186) * 2 ^ 167)

/-- the gate row of a record unit -/
def isRecGate (r : RowSpec) : Bool :=
  r.vexp == some 56 && (match r.rest with
    | e :: es => e == (10, 51205) && recTailOK es
    | [] => false)

/-- unit j is an erasure unit reading column c -/
def erUnit (j c : Nat) : Bool :=
  (match gRow j with | some r => isErGate r | none => false) &&
  (match uRow j with | some r => r.vexp == none && r.rest == [(c, 14848)] | none => false)

/-- unit j is a record unit -/
def recUnit (j : Nat) : Bool :=
  (match gRow j with | some r => isRecGate r | none => false) &&
  (match uRow j with | some r => r.vexp == none && r.rest == [(10, 14976)] | none => false)

/-- the column the up row of unit j reads (0 if none) -/
def upColOf (j : Nat) : Nat := match uRow j with | some r => (r.rest.headD (0, 0)).1 | none => 0

/-- unit j has no rows, or is a record unit, or an erasure unit reading a copy or payload column -/
def unitOK (j : Nat) : Bool :=
  ((gRow j).isNone && (uRow j).isNone) || recUnit j || (erUnit j (upColOf j) && decide (upColOf j ∈ erCols))

/-- a down row: a copy or payload column, no unit twice, one entry -1 of the erasure unit reading it, the others +-2^-9 of
record units -/
def dnRowOK (r : RowSpec) : Bool :=
  r.vexp == none && decide (r.i ∈ erCols) && decide (r.rest.map (·.1)).Nodup &&
  (match r.rest.filter (fun e => e.2 == 49024) with
    | [e] => erUnit e.1 r.i
    | _ => false) &&
  r.rest.all (fun e => e.2 == 49024 || ((e.2 == 15104 || e.2 == 47872) && recUnit e.1))

theorem units_ok : (List.range 200).all unitOK = true := by decide +kernel

theorem g_small : B.g.all (fun r => decide (r.i < 200)) = true := by decide +kernel

theorem u_small : B.u.all (fun r => decide (r.i < 200)) = true := by decide +kernel

theorem dn_ok : B.dn.all dnRowOK = true := by decide +kernel

theorem dn_all : erCols.all (fun c => (dRow c).isSome) = true := by decide +kernel

theorem erCols_lt : erCols.all (fun c => decide (c < 2560)) = true := by decide +kernel

theorem erCols_off : erCols.all (fun c => fld vq40 c % 32768 == 0) = true := by decide +kernel

theorem anc_off : [1, 10, 17].all (fun c => fld vq40 c % 32768 == 0) = true := by decide +kernel

theorem v40_in : (List.range 2560).all (fun c => fld vq40 c % 32768 == 0 || decide (c ∈ Q4.vetoSupport)) = true := by
  decide +kernel

theorem copy_not_anc : erCols.all (fun c => decide (c ∉ Q4.anchors)) = true := by decide +kernel

end TM.Look.P10C
