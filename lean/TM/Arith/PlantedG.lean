/-
Planted faults for lemma G's kernel checks: each wrong fact below is planted into a copy of the real data, and the kernel
proves that the corresponding check REJECTS it (evaluates to false).
-/
import TM.Arith.G

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open TM.Arith TM.Arith.Data TM

namespace TM.Arith.Planted

/-- (1) one down coefficient of unit 0 of table t13_0 claimed one larger than the file's -/
def pf1 : RampT := { t13_0 with dd := t13_0.dd.set 0 ((t13_0.dd.getD 0 []).set 0 ((t13_0.dd.getD 0 []).getD 0 0 + 1)) }
theorem reject1 : chunkAll (rowTest pf1 (-14)) pf1.rows 25 0 = false := by decide +kernel

/-- (2) one gate entry of unit 0 of table t13_0 changed by one bit of its mantissa -/
def pf2u : UnitP := let u := t13_0.units.getD 0 ⟨[], 0, [], []⟩
  { u with gl := u.gl.set 1 ((u.gl.getD 1 (0, 0)).1, (u.gl.getD 1 (0, 0)).2 + 1) }
def pf2 : RampT := { t13_0 with units := t13_0.units.set 0 pf2u }
theorem reject2 : chunkAll (rowTest pf2 (-14)) pf2.rows 25 0 = false := by decide +kernel

/-- (3) the function of the first output of table t13_0 claimed to be another bit -/
def pf3 : RampT := { t13_0 with outs := t13_0.outs.set 0 ((t13_0.outs.getD 0 (0, .zero)).1, .bit 29 4) }
theorem reject3 : chunkAll (valTest pf3) (rangeZ pf3.lo pf3.hi) 64 0 = false := by decide +kernel

/-- (4) one down entry of the GIVEN unit of layer 15 changed -/
def pf4u : UnitP := let u := units15.getD 1 ⟨[], 0, [], []⟩
  { u with dl := u.dl.set 0 ((u.dl.getD 0 (0, 0)).1, (u.dl.getD 0 (0, 0)).2 + 1) }
theorem reject4 : chunkAll a3chk (List.zip (units15.set 1 pf4u) a3plan) 1 1 = false := by decide +kernel

/-- (5) the first veto entry claimed one larger than the stored veto's -/
def pf5 : List (ℕ × ℤ) := vetoT.set 0 ((vetoT.getD 0 (0, 0)).1, (vetoT.getD 0 (0, 0)).2 + 1)
theorem reject5 : vWalk Models.Qwen3_4B.vq 0 2560 pf5 = false := by decide +kernel

/-- (6) the selectors of x_X claimed the other way round (V1's for slot 1 and slot 1's for V1) -/
def famXXswap (i : ℕ) : Bool :=
  match tables13.filter (writes (colXX.getD i 0)) with
  | [T1, T2, _] =>
      roleB T1 (mods.getD i 0 : ℤ) (valLin (.slot 1)) [(cForm .exact, 1), (cForm .quot, 1)] 0 (colXX.getD i 0)
        (.bal (mods.getD i 0)) &&
      roleB T2 (mods.getD i 0 : ℤ) (valLin .v1) [(cForm .product, 1)] 0 (colXX.getD i 0) (.bal (mods.getD i 0))
  | _ => false
theorem reject6 : famXXswap 0 = false := by decide +kernel

/-- (7) a residue table of layer 13 claimed to compute its residue modulo another modulus -/
def pf7 : RampT := { t13_0 with outs := t13_0.outs.map fun e => (e.1, match e.2 with | .bit _ b => .bit 27 b | f => f) }
theorem reject7 : chunkAll (valTest pf7) (rangeZ pf7.lo pf7.hi) 64 0 = false := by decide +kernel

/-- (8) the kill constant of a product-test table of layer 14 changed -/
def pf8 : RampT := { t14_0 with kc := t14_0.kc + 256 }
theorem reject8 : headOK 1559 pf8 = false := by decide +kernel

end TM.Arith.Planted
