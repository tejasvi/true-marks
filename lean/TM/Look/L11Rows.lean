/-
TM.Look.L11Rows: the rows of layer 11 (the look-up heads; TM.Look.Data.L11, with the sparse veto v40 of TM.Look.V40), read off
the data by kernel checks, in the form the look-up proof uses (a/lookup/build_layers.py, layer 11):
* query rows: head f < 14, dimension i or 64 + i: for a content pair i = 42..63 the single entry 2^10 at the column of bit
  i - 42 of slot f's code word; for an indicator pair i = 37..41 the single entry 21/256 at anchor 1; no other query row;
* key rows: every row r < 512 (group r / 128 < 4) carries the veto part 2^6 v40, and the rest: content pair i = 42..63 the entry
  16 at the copy column of name bit i - 42; indicator pair 37..41 the entry 1/2 at column 17; pair 0 the entry 2^-20 at
  column 10; nothing else;
* value rows: group g < 4, dimension 0 the entry 1 at copy_found, dimension 1 + k the entry 1 at value copy k (k < 36);
* output rows: the column LL_temp[f][k] (POOL_A) has the single entry 2^-47 or 2^-48 at head f, dimension k; no
  other column has an output row;
* no MLP; query gains 256, key gains 1.
Every check below runs once over the rows of the data (linear), so that the kernel's memory stays small.
-/
import TM.Look.Data.L11
import TM.Look.V40
import TM.Look.Inner
import Cert.BlockOKThm

set_option maxRecDepth 100000

open NetSem NetSem2

namespace TM.Look.L11

open Cert TM.Parse

/-- the block data of layer 11 -/
abbrev B : BlockData := TM.Look.Data.L11.B

/-- **layer 11**, with the sparse veto v40 -/
abbrev A11 : Layer dq Hq Gq mq Fq := layerOf B TM.Look.vq40 2560 32 8 64 9728

/-- the column of bit b of slot f's code word (as `cCode`, natural number indices) -/
def cCodeN (f b : ℕ) : ℕ := (Q4.colSlotCode.getD f []).getD b 0

/-- the column LL_temp[f][k] (as `cLL`, natural number indices) -/
def cLLN (f k : ℕ) : ℕ := Q4.colPoolA.getD (37 * f + k) 0

/-- the designed query row r -/
def qSpec (r : ℕ) : List (ℕ × ℕ) :=
  if r / 128 < 14 then
    (if 42 ≤ r % 64 then [(cCodeN (r / 128) (r % 64 - 42), 0x4480)]
     else if 37 ≤ r % 64 then [(1, 0x3da8)] else [])
  else []

/-- the designed key row r (its rest; every key row r < 512 carries the veto part 2^6 v40) -/
def kSpec (r : ℕ) : List (ℕ × ℕ) :=
  if 42 ≤ r % 64 then [(cCopy (2 + (r % 64 - 42)), 0x4180)]
  else if 37 ≤ r % 64 then [(17, 0x3f00)]
  else if r % 64 = 0 then [(10, 0x3580)] else []

/-- the designed value row r -/
def vSpec (r : ℕ) : List (ℕ × ℕ) :=
  if r / 128 < 4 ∧ r % 128 < 37 then
    (if r % 128 = 0 then [(cCopy 0, 0x3f80)] else [(cCopy (24 + (r % 128 - 1)), 0x3f80)])
  else []

/-- an output row of layer 11 at the column LL_temp[f][k]: the single entry 2^-47 (bits 10240) or 2^-48 (bits 10112) at head
f, dimension k -/
def oRowOK (f k : ℕ) (rest : List (ℕ × ℕ)) : Bool :=
  match rest with
  | [(idx, b)] => idx == f * 128 + k && (b == 10240 || b == 10112)
  | _ => false

/-! ## Kernel checks, one pass over the rows each -/

theorem q_sorted : sortedI B.q = true := by decide +kernel
theorem q_rows : B.q.all (fun x => x.vexp.isNone && decide (x.rest = qSpec x.i) && !(qSpec x.i).isEmpty) = true := by
  decide +kernel
theorem q_idx : B.q.map (·.i) = (List.range 4096).filter (fun r => !(qSpec r).isEmpty) := by decide +kernel

theorem k_sorted : sortedI B.k = true := by decide +kernel
theorem k_rows : B.k.all (fun x => decide (x.vexp = some 6) && decide (x.rest = kSpec x.i)) = true := by decide +kernel
theorem k_idx : B.k.map (·.i) = List.range 512 := by decide +kernel

theorem v_sorted : sortedI B.v = true := by decide +kernel
theorem v_rows : B.v.all (fun x => x.vexp.isNone && decide (x.rest = vSpec x.i) && !(vSpec x.i).isEmpty) = true := by
  decide +kernel
theorem v_idx : B.v.map (·.i) = (List.range 4096).filter (fun r => !(vSpec r).isEmpty) := by decide +kernel

theorem o_sorted : sortedI B.o = true := by decide +kernel
/-- every output row is at a POOL_A column 37 f + k, and is `oRowOK f k` there -/
theorem o_rows : B.o.all (fun x => x.vexp.isNone && decide (Q4.colPoolA.idxOf x.i < 518) &&
    oRowOK (Q4.colPoolA.idxOf x.i / 37) (Q4.colPoolA.idxOf x.i % 37) x.rest) = true := by decide +kernel
/-- every POOL_A column has an output row -/
theorem o_idx : (List.range 518).all (fun t => (B.o.map (·.i)).contains (Q4.colPoolA.getD t 0)) = true := by decide +kernel

theorem g_nil : B.g = [] := rfl
theorem u_nil : B.u = [] := rfl
theorem dn_nil : B.dn = [] := rfl
theorem qn_eq : B.qn = List.replicate 128 17280 := by decide
theorem kn_eq : B.kn = List.replicate 128 16256 := by decide

end TM.Look.L11
