/-
TM.Arith.Sem.PChain: **lemma G's semantic chain** on TM.Arith.Spec (layers 13, 14, 15 as whole-number functions of
the codes at the MARK): the AND unit that verdict1 names is the one unit of layer 15 that fires, with gate exactly 1, and the
layer writes u_v for v = verdict1.
* `vUnit L lk`: the unit verdict1 names (GIVEN, YES of the line's form, or none for NO).
* `gates_held` (T1): for the codes of a line the interface holds, max(a3gate (z2 z) u, 0) = [vUnit L lk = some u] for every
  unit u of layer 15.
* `gates_mal` (T2): for the codes of a line it does not hold, max(a3gate (z2 z) u, 0) = 0.
* `a3vec_held`, `a3vec_mal`: layer 15 writes u_(verdict1) (in units of 2^49), resp. u_NO.
* `a3vec_chain`: the same from the interface's `LookRow` at the MARK (Interface 1.2), for the codes z of its row r.
All hypotheses besides the codes: lineOk, look-ups below 10^9, and the arithmetic's columns 0 at the MARK.
-/
import TM.Arith.Sem.PChainF2

open TM.System1

namespace TM.Arith.Sem

open TM TM.Arith TM.Arith.Data

/-- the AND unit of layer 15 that verdict1 names: GIVEN for a given verdict, YES of the line's form for a yes verdict,
none for NO -/
def vUnit (L : Line Nm) (lk : Fin 14 → Option ℕ) : Option A3U :=
  match verdict1 (some L) lk with
  | .given => some .given
  | .yes => some (.yes (lineForm L))
  | .no => none

theorem unitOf_mem (f : Form) : unitOf f ∈ a3units := by
  cases f <;> decide

section held
variable {L : Line Nm} {lk : Fin 14 → Option ℕ} {z : ℕ → ℤ}

/-- verdict1 at a held line, through the conditions of the unit of its form -/
theorem verdict_held (hz : IfaceZ L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    verdict1 (some L) lk = if condP (z2 z) (lineForm L) then (unitOf (lineForm L)).verdict else .no := by
  cases L with
  | given x v => rw [verdict_given hz]; rfl
  | product x a b v => rw [verdict_product hz har hok hsm]; rfl
  | exactDiv x a b v => rw [verdict_exactDiv hz har hok hsm]; rfl
  | divRem x a b q r => rw [verdict_divRem hz har hok hsm]; rfl
  | remDiv x a b r q => rw [verdict_remDiv hz har hok hsm]; rfl
  | sum x p more v => rw [verdict_sum hz har hok hsm]; rfl
  | less x a => rw [verdict_less hz har hok hsm]; rfl
  | greater x a => rw [verdict_greater hz har hok hsm]; rfl
  | equal x y => rw [verdict_equal hz har hok hsm]; rfl

theorem vUnit_held (hz : IfaceZ L lk z) (har : ∀ c ∈ Q4.colArith, z c = 0) (hok : lineOk L = true)
    (hsm : ∀ s v, lk s = some v → v < 10 ^ 9) :
    vUnit L lk = if condP (z2 z) (lineForm L) then some (unitOf (lineForm L)) else none := by
  unfold vUnit
  rw [verdict_held hz har hok hsm]
  by_cases hc : condP (z2 z) (lineForm L)
  · rw [ite_eq_left hc, ite_eq_left hc]
    unfold unitOf
    by_cases hg : lineForm L = .given
    · rw [ite_eq_left hg]
      rw [hg]
      rfl
    · rw [ite_eq_right hg]
      rfl
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- **(T1) the gates at a held line**: exactly the unit verdict1 names fires, with gate 1 -/
theorem gates_held (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (u : A3U) (hu : u ∈ a3units) :
    max (a3gate (z2 z) u) 0 = if vUnit L lk = some u then 1 else 0 := by
  rw [gate_held (heldP_of hz har hok hsm) u hu, vUnit_held hz har hok hsm]
  by_cases hc : condP (z2 z) (lineForm L)
  · rw [ite_eq_left hc]
    by_cases hu0 : u = unitOf (lineForm L)
    · rw [ite_eq_left ⟨hc, hu0⟩, ite_eq_left (by rw [hu0])]
    · rw [ite_eq_right (fun h => hu0 h.2), ite_eq_right (fun h => hu0 (Option.some.inj h).symm)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1), ite_eq_right (by simp)]

/-- **layer 15 at a held line writes u_(verdict1)** -/
theorem a3vec_held (hz : IfaceZ L lk z) (hok : lineOk L = true) (hsm : ∀ s v, lk s = some v → v < 10 ^ 9)
    (har : ∀ c ∈ Q4.colArith, z c = 0) (c : Fin dq) : a3vec (z2 z) c = uVec (verdict1 (some L) lk) c := by
  rw [verdict_held hz har hok hsm]
  by_cases hc : condP (z2 z) (lineForm L)
  · rw [ite_eq_left hc]
    apply a3vec_one (z2 z) (unitOf (lineForm L)) (unitOf_mem _)
    intro u hu
    rw [gate_held (heldP_of hz har hok hsm) u hu]
    by_cases hu0 : u = unitOf (lineForm L)
    · rw [ite_eq_left ⟨hc, hu0⟩, ite_eq_left hu0]
    · rw [ite_eq_right (fun h => hu0 h.2), ite_eq_right hu0]
  · rw [ite_eq_right hc]
    apply a3vec_none
    intro u hu
    rw [gate_held (heldP_of hz har hok hsm) u hu, ite_eq_right (fun h => hc h.1)]

end held

/-- **(T2) the gates at a line not held**: no unit fires -/
theorem gates_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) (u : A3U) (hu : u ∈ a3units) :
    max (a3gate (z2 z) u) 0 = 0 := by
  have := gate_mal (malP_of hz har) u hu
  omega

/-- **layer 15 at a line not held writes u_NO** -/
theorem a3vec_mal {z : ℕ → ℤ} (hz : MalZ z) (har : ∀ c ∈ Q4.colArith, z c = 0) (c : Fin dq) :
    a3vec (z2 z) c = uVec .no c :=
  a3vec_none (z2 z) (gates_mal hz har) c

/-! ### From the interface's LookRow -/

/-- IfaceCodes as Spec's IfaceZ -/
theorem ifaceZ_of_iface {L : Line Nm} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} {z : ℕ → ℤ}
    (hc : IfaceCodes L lk r) (hz : ∀ c ∈ ifaceCols, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)) : IfaceZ L lk z where
  wf := by have h := hc.wf; rw [hz _ mem_wf] at h; exact zb_of_cv h
  form f := by
    have h := hc.form f
    rw [hz _ (mem_form f)] at h
    rw [zb_of_cv h]
    by_cases e : lineForm L = f <;> simp [zb, e]
  name s := by have h := hc.name s; rw [hz _ (mem_name s)] at h; exact zb_of_cv h
  number s := by have h := hc.number s; rw [hz _ (mem_number s)] at h; exact zb_of_cv h
  found s := by have h := hc.found s; rw [hz _ (mem_found s)] at h; exact zb_of_cv h
  minus s hs := by have h := hc.minus s hs; rw [hz _ (mem_minus s hs)] at h; exact zb_of_cv h
  bit s j k := by have h := hc.bit s j k; rw [hz _ (mem_bit s j k)] at h; exact zb_of_cv h
  v1 j k := by have h := hc.v1 j k; rw [hz _ (mem_v1 j k)] at h; exact zb_of_cv h
  v2 j k := by have h := hc.v2 j k; rw [hz _ (mem_v2 j k)] at h; exact zb_of_cv h

/-- MalformedCodes as Spec's MalZ -/
theorem malZ_of_malformed {r : Fin dq → B16} {z : ℕ → ℤ} (hc : MalformedCodes r)
    (hz : ∀ c ∈ ifaceCols, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)) : MalZ z :=
  let h := zMal_of_malformed hc hz
  ⟨h.wf, h.bits⟩

/-- **G's semantic chain from the interface**: at a MARK whose row r holds `LookRow pl lk r` (the line the interface holds
and its look-ups; Interface 1.2), with the whole-number codes z of r on the interface and arithmetic columns, layer 15 writes
u_v for v = verdict1 pl lk -/
theorem a3vec_chain {pl : Option (Line Nm)} {lk : Fin 14 → Option ℕ} {r : Fin dq → B16} {z : ℕ → ℤ}
    (hr : LookRow pl lk r) (hpl : ∀ L, pl = some L → lineOk L = true)
    (hz : ∀ c ∈ ifaceCols ++ Q4.colArith, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ)) (c : Fin dq) :
    a3vec (z2 z) c = uVec (verdict1 pl lk) c := by
  have hzi : ∀ c ∈ ifaceCols, at' r c = (z c : ℝ) * (2:ℝ) ^ (-14:ℤ) := fun c hc => hz c (List.mem_append_left _ hc)
  have har : ∀ c ∈ Q4.colArith, z c = 0 := by
    intro c hc
    have h1 := hz c (List.mem_append_right _ hc)
    rw [hr.arith c hc] at h1
    have := zb_of_cv (b := false) (by simpa [cv] using h1.symm)
    simpa using this
  cases pl with
  | none =>
    have hc : MalformedCodes r := hr.codes
    exact a3vec_mal (malZ_of_malformed hc hzi) har c
  | some L =>
    have hc : IfaceCodes L lk r := hr.codes
    exact a3vec_held (ifaceZ_of_iface hc hzi) (hpl L rfl) hr.small har c

end TM.Arith.Sem

#print axioms TM.Arith.Sem.gates_held
#print axioms TM.Arith.Sem.gates_mal
#print axioms TM.Arith.Sem.a3vec_held
#print axioms TM.Arith.Sem.a3vec_mal
#print axioms TM.Arith.Sem.a3vec_chain
