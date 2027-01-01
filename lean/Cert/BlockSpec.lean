/-
Cert.BlockSpec: an added layer given as data (notes/block_format.md) and per-row facts: every entry finite, the sum of the sizes of a row,
and for rows with a veto part the distance from 2^k times the veto.
-/
import Cert.BlockRows
import NetSem2.Compose

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

/-- flattened index of (head or group, (half, pair)) -/
def flatQ {n m : ℕ} (i : Fin n × HD m) : ℕ := i.1.val * (2 * m) + i.2.1.val * m + i.2.2.val
/-- flattened index of (half, pair) -/
def flatF {m : ℕ} (f : HD m) : ℕ := f.1.val * m + f.2.val

/-- a bit pattern is finite (exponent field not 255) -/
def finB (b : Nat) : Bool := decide (b % 65536 / 128 % 256 ≠ 255)

theorem bv_fin {b : Nat} (h : finB b = true) : (bv b).fin := by
  unfold finB at h; unfold B16.fin B16.ex bv
  rw [BitVec.toNat_ofNat]; simpa using h

/-- loop over the channels c < 2^K: all pass -/
def allBelow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | K+1, a => allBelow p K a && allBelow p K (a + 2 ^ K)

theorem allBelow_spec (p : Nat → Bool) (K : Nat) : ∀ a, allBelow p K a = true → ∀ c < 2 ^ K, p (a + c) = true := by
  induction K with
  | zero => intro a h c hc; simp at hc; subst hc; simpa [allBelow] using h
  | succ K ih =>
    intro a h c hc
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hc' : c < 2 ^ K
    · exact ih a h.1 c hc'
    · have := ih (a + 2 ^ K) h.2 (c - 2 ^ K) (by rw [pow_succ] at hc; omega)
      rwa [show a + 2 ^ K + (c - 2 ^ K) = a + c by omega] at this

/-- the checks of one row, against the veto `vq` (K = log2 of a power of two at least d) -/
def rowChkB (vq K : Nat) (r : RowSpec) : Bool :=
  (r.rest.all fun e => finB e.2) &&
  (match r.vexp with
   | none => true
   | some k => allBelow (fun c => fld vq c % 32768 == 0 || encOk (vInt vq c) k) K 0)

theorem restAt_fin {rest : List (Nat × Nat)} (h : (rest.all fun e => finB e.2) = true) (c : Nat) : (bv (restAt rest c)).fin := by
  induction rest with
  | nil => exact bv_fin (show finB 0 = true by decide)
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [restAt]
    split_ifs
    · exact bv_fin h.1
    · exact ih h.2

theorem find_mem {rows : List RowSpec} {i : Nat} {r : RowSpec} (h : rows.find? (fun r => r.i == i) = some r) : r ∈ rows :=
  List.mem_of_find?_eq_some h

/-- every entry of a checked matrix is finite -/
theorem bentry_fin {rows : List RowSpec} {vq K d : Nat} (hK : d ≤ 2 ^ K) (h : (rows.all fun r => rowChkB vq K r) = true)
    (i : Nat) (c : Fin d) : (bentry rows vq i c).fin := by
  unfold bentry entryBits
  split
  · exact bv_fin (by decide)
  · rename_i r hr
    have hr' := List.all_eq_true.mp h r (find_mem hr)
    unfold rowChkB at hr'
    simp only [Bool.and_eq_true] at hr'
    obtain ⟨h1, h2⟩ := hr'
    split
    · rename_i k hk
      rw [hk] at h2
      split_ifs with hv
      · exact restAt_fin h1 c
      · have := allBelow_spec _ K 0 h2 c (lt_of_lt_of_le c.isLt hK)
        simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with h3 | h3
        · exact absurd h3 hv
        · exact (encode_val _ _ h3).1
    · exact restAt_fin h1 c

end Cert
