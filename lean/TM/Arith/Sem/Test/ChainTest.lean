/-
TM.Arith.Sem.Test.ChainTest: lemma G's semantic chain (TM.Arith.Sem.PChain, on TM.Arith.Spec) on concrete lines,
checked by the kernel.  For each line the codes are given as the set of columns that hold 1 (every other column 0); the
kernel checks that they are the interface's codes of the line (`IfaceZ`, resp. `MalZ` for a line not held) and that the
arithmetic's columns hold 0, so every hypothesis of `gates_held` / `gates_mal` holds; the unit the theorems say fires is
computed by `decide`.
* `x = 0` (given, fresh): the GIVEN unit fires, layer 15 writes u_GIVEN;
* `x = 11 * 3 = 33` (product, fresh): the YES unit of the product fires;  `x = 11 * 3 = 34`: no unit fires, u_NO;
* `x < 40` with x = 8 on record: the YES unit of < fires;
* a line not held (wf = 0, every other interface code 1): no unit fires, u_NO.
-/
import TM.Arith.Sem.PChain

namespace TM.Arith.Sem.Test

open TM TM.Arith TM.Arith.Data TM.Arith.Sem TM.System1

/-- the codes that are 1 exactly on the columns S -/
def ones (S : List ℕ) (c : ℕ) : ℤ := if c ∈ S then 1 else 0

def nx : Nm := ⟨23, by decide⟩

/-! ### x = 0, fresh: GIVEN -/

def LG : Line Nm := .given nx 0
def lkG : Fin 14 → Option ℕ := fun _ => none
def SG : List ℕ := [cWF, cForm .given, cName 0]

theorem ifaceZ_G : IfaceZ LG lkG (ones SG) where
  wf := by decide +kernel
  form := by intro f; cases f <;> decide +kernel
  name := by decide +kernel
  number := by decide +kernel
  found := by decide +kernel
  minus := by decide +kernel
  bit := by decide +kernel
  v1 := by decide +kernel
  v2 := by decide +kernel

theorem arith0_G : ∀ c ∈ Q4.colArith, ones SG c = 0 := by decide +kernel
theorem small_none : ∀ s v, (fun _ : Fin 14 => (none : Option ℕ)) s = some v → v < 10 ^ 9 := by simp

theorem vUnit_G : vUnit LG lkG = some .given := by decide

theorem gates_G (u : A3U) (hu : u ∈ a3units) :
    max (a3gate (z2 (ones SG)) u) 0 = if u = .given then 1 else 0 := by
  rw [gates_held ifaceZ_G (by decide) small_none arith0_G u hu, vUnit_G]
  by_cases h : u = .given
  · subst h; rfl
  · rw [ite_eq_right (fun e => h (Option.some.inj e).symm), ite_eq_right h]

theorem a3vec_G (c : Fin dq) : a3vec (z2 (ones SG)) c = uVec .given c := by
  rw [a3vec_held ifaceZ_G (by decide) small_none arith0_G c]
  rfl

/-! ### x = 11 * 3 = 33 and = 34, fresh -/

def LP (v : ℕ) : Line Nm := .product nx (.num 11) (.num 3) v

/-- 11: digits 1, 1; 3: digit 3; 33: digits 3, 3 -/
def SP33 : List ℕ := [cWF, cForm .product, cName 0, cNumber 1, cNumber 2, cBit 1 0 0, cBit 1 1 0, cBit 2 0 0, cBit 2 0 1,
  cV1 0 0, cV1 0 1, cV1 1 0, cV1 1 1]

/-- 34: digits 4, 3 -/
def SP34 : List ℕ := [cWF, cForm .product, cName 0, cNumber 1, cNumber 2, cBit 1 0 0, cBit 1 1 0, cBit 2 0 0, cBit 2 0 1,
  cV1 0 2, cV1 1 0, cV1 1 1]

theorem ifaceZ_P33 : IfaceZ (LP 33) lkG (ones SP33) where
  wf := by decide +kernel
  form := by intro f; cases f <;> decide +kernel
  name := by decide +kernel
  number := by decide +kernel
  found := by decide +kernel
  minus := by decide +kernel
  bit := by decide +kernel
  v1 := by decide +kernel
  v2 := by decide +kernel

theorem ifaceZ_P34 : IfaceZ (LP 34) lkG (ones SP34) where
  wf := by decide +kernel
  form := by intro f; cases f <;> decide +kernel
  name := by decide +kernel
  number := by decide +kernel
  found := by decide +kernel
  minus := by decide +kernel
  bit := by decide +kernel
  v1 := by decide +kernel
  v2 := by decide +kernel

theorem arith0_P33 : ∀ c ∈ Q4.colArith, ones SP33 c = 0 := by decide +kernel
theorem arith0_P34 : ∀ c ∈ Q4.colArith, ones SP34 c = 0 := by decide +kernel

theorem vUnit_P33 : vUnit (LP 33) lkG = some (.yes .product) := by decide
theorem vUnit_P34 : vUnit (LP 34) lkG = none := by decide

theorem gates_P33 (u : A3U) (hu : u ∈ a3units) :
    max (a3gate (z2 (ones SP33)) u) 0 = if u = .yes .product then 1 else 0 := by
  rw [gates_held ifaceZ_P33 (by decide) small_none arith0_P33 u hu, vUnit_P33]
  by_cases h : u = .yes .product
  · subst h; rfl
  · rw [ite_eq_right (fun e => h (Option.some.inj e).symm), ite_eq_right h]

theorem gates_P34 (u : A3U) (hu : u ∈ a3units) : max (a3gate (z2 (ones SP34)) u) 0 = 0 := by
  rw [gates_held ifaceZ_P34 (by decide) small_none arith0_P34 u hu, vUnit_P34]
  rfl

theorem a3vec_P34 (c : Fin dq) : a3vec (z2 (ones SP34)) c = uVec .no c := by
  rw [a3vec_held ifaceZ_P34 (by decide) small_none arith0_P34 c]
  rfl

/-! ### x < 40 with x = 8 on record -/

def LL : Line Nm := .less nx (.num 40)
def lkL : Fin 14 → Option ℕ := fun s => if s.val = 0 then some 8 else none

/-- slot 0: the name, found, value 8 (digit 8 = bit 3); slot 1: the number 40 (digit 1 = 4 = bit 2) -/
def SL : List ℕ := [cWF, cForm .lt, cName 0, cFound 0, cBit 0 0 3, cNumber 1, cBit 1 1 2]

theorem ifaceZ_L : IfaceZ LL lkL (ones SL) where
  wf := by decide +kernel
  form := by intro f; cases f <;> decide +kernel
  name := by decide +kernel
  number := by decide +kernel
  found := by decide +kernel
  minus := by decide +kernel
  bit := by decide +kernel
  v1 := by decide +kernel
  v2 := by decide +kernel

theorem arith0_L : ∀ c ∈ Q4.colArith, ones SL c = 0 := by decide +kernel

theorem small_L : ∀ s v, lkL s = some v → v < 10 ^ 9 := by
  intro s v h
  simp only [lkL] at h
  split_ifs at h
  simp at h
  omega

theorem vUnit_L : vUnit LL lkL = some (.yes .lt) := by decide

theorem gates_L (u : A3U) (hu : u ∈ a3units) :
    max (a3gate (z2 (ones SL)) u) 0 = if u = .yes .lt then 1 else 0 := by
  rw [gates_held ifaceZ_L (by decide) small_L arith0_L u hu, vUnit_L]
  by_cases h : u = .yes .lt
  · subst h; rfl
  · rw [ite_eq_right (fun e => h (Option.some.inj e).symm), ite_eq_right h]

/-! ### A line not held -/

/-- wf 0, every other interface code 1, 0 elsewhere -/
def codesMal (c : ℕ) : ℤ := if c = cWF then 0 else if c ∈ ifaceCols then 1 else 0

theorem malZ_M : MalZ codesMal where
  wf := by decide +kernel
  bits := by decide +kernel

theorem arith0_M : ∀ c ∈ Q4.colArith, codesMal c = 0 := by decide +kernel

theorem gates_M (u : A3U) (hu : u ∈ a3units) : max (a3gate (z2 codesMal) u) 0 = 0 := gates_mal malZ_M arith0_M u hu

theorem a3vec_M (c : Fin dq) : a3vec (z2 codesMal) c = uVec .no c := a3vec_mal malZ_M arith0_M c

end TM.Arith.Sem.Test
