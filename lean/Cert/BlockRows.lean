/-
Cert.BlockRows: matrices of a block given as data.  A row is 2^k times the veto (on the columns where the veto is not zero) plus a
sparse rest (bit patterns on other columns), or only a sparse rest, or nothing (all zero).  The checker computes, with whole numbers,
an upper bound of the sum of the sizes of a row and of its distance from 2^k * veto; the lemmas here say the bounds are right.
-/
import Cert.Encode

open scoped BigOperators
open B16

namespace Cert

/-- a bit pattern as a bf16 number -/
def bv (b : Nat) : B16 := BitVec.ofNat 16 b

/-- one row of a matrix: its index, optional veto exponent, sparse rest (column, bit pattern) -/
structure RowSpec where
  i : Nat
  vexp : Option Int
  rest : List (Nat × Nat)

/-- the veto entry c as a whole number (field c of vq: |v_c| + 32768 * (v_c < 0)) -/
def vInt (vq c : Nat) : Int := if fld vq c / 32768 = 0 then ((fld vq c % 32768 : Nat) : Int) else -((fld vq c % 32768 : Nat) : Int)

/-- the bit pattern listed for column c (0 if none) -/
def restAt : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: es, c => if e.1 = c then e.2 else restAt es c

/-- entry (i, c) of a matrix, as bits -/
def entryBits (rows : List RowSpec) (vq : Nat) (i c : Nat) : Nat :=
  match rows.find? (fun r => r.i == i) with
  | none => 0
  | some r => match r.vexp with
    | some k => if fld vq c % 32768 = 0 then restAt r.rest c else encode (vInt vq c) k
    | none => restAt r.rest c

/-- entry (i, c) of a matrix -/
def bentry (rows : List RowSpec) (vq : Nat) (i c : Nat) : B16 := bv (entryBits rows vq i c)

theorem vdec_eq_vInt (vq c : Nat) : vdec (fld vq c) = (vInt vq c : ℝ) := by
  unfold vdec vInt; split_ifs <;> push_cast <;> rfl

/-! ### sizes in units of 2^-300 -/

/-- the size of a bit pattern in units of 2^-300 -/
def magU (b : Nat) : Nat := magOf (b % 65536) * 2 ^ 167

theorem abs_val_bv (b : Nat) : |(bv b).val| = (magU b : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  have h1 : (bv b).toNat = b % 65536 := by unfold bv; rw [BitVec.toNat_ofNat]
  have hmag : (bv b).mag = magOf (b % 65536) := by
    unfold B16.mag B16.ex B16.fr magOf; rw [h1]; split_ifs <;> simp_all
  unfold B16.val; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2:ℝ) ^ (-133:ℤ))]
  have := B16.abs_ival (bv b)
  rw [show |((bv b).ival : ℝ)| = (((bv b).mag : ℤ) : ℝ) by rw [← this]; push_cast; rfl, hmag]
  unfold magU
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

theorem bv_zero : bv 0 = 0#16 := rfl

/-- the sum of the sizes of the rest, in units of 2^-300 -/
def restSum (rest : List (Nat × Nat)) : Nat := (rest.map fun e => magU e.2).sum

theorem sum_restAt_le (rest : List (Nat × Nat)) (d : Nat) (S : Finset (Fin d)) :
    ∑ c ∈ S, |(bv (restAt rest c)).val| ≤ (restSum rest : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  induction rest generalizing S with
  | nil =>
    simp only [restAt, restSum, List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul]
    apply le_of_eq; apply Finset.sum_eq_zero; intro c _
    rw [bv_zero, NetSem2.val_zero16, abs_zero]
  | cons e es ih =>
    have hsplit : ∀ c : Fin d, |(bv (restAt (e :: es) c)).val| ≤
        (if (c : Nat) = e.1 then |(bv e.2).val| else 0) + |(bv (restAt es c)).val| := by
      intro c
      simp only [restAt]
      by_cases h : e.1 = (c : Nat)
      · rw [if_pos h, if_pos h.symm]; have := abs_nonneg (bv (restAt es c)).val; linarith
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
    have hone : (∑ c ∈ S, if (c : Nat) = e.1 then |(bv e.2).val| else 0) ≤ |(bv e.2).val| := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (S.filter (fun c : Fin d => (c : Nat) = e.1)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h0 := abs_nonneg (bv e.2).val
      have : ((S.filter (fun c : Fin d => (c : Nat) = e.1)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith
    calc ∑ c ∈ S, |(bv (restAt (e :: es) c)).val|
        ≤ ∑ c ∈ S, ((if (c : Nat) = e.1 then |(bv e.2).val| else 0) + |(bv (restAt es c)).val|) :=
          Finset.sum_le_sum fun c _ => hsplit c
      _ = (∑ c ∈ S, if (c : Nat) = e.1 then |(bv e.2).val| else 0) + ∑ c ∈ S, |(bv (restAt es c)).val| :=
          Finset.sum_add_distrib
      _ ≤ |(bv e.2).val| + (restSum es : ℝ) * (2:ℝ) ^ (-300:ℤ) := add_le_add hone (ih S)
      _ = (restSum (e :: es) : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
          rw [abs_val_bv]; simp only [restSum, List.map_cons, List.sum_cons]; push_cast; ring

/-- sum of f over [a, a + 2^k), by binary splitting (shallow recursion for Lean's kernel) -/
def rangeSum (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => f a
  | k+1, a => rangeSum f k a + rangeSum f k (a + 2 ^ k)

theorem rangeSum_eq (f : Nat → Nat) (k : Nat) : ∀ a, rangeSum f k a = ∑ c ∈ Finset.range (2 ^ k), f (a + c) := by
  induction k with
  | zero => intro a; simp [rangeSum]
  | succ k ih =>
    intro a
    rw [rangeSum, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Nat.add_assoc]

end Cert
