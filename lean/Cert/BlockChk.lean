/-
Cert.BlockChk: an added layer given as data, one computable check, and the theorem that the check gives BlockOK (relative to the veto
`vq`, the margin Kn / 2^Ks and the thresholds `tq` of a table certificate).
-/
import Cert.BlockSum

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

structure BlockData where
  q : List RowSpec
  k : List RowSpec
  v : List RowSpec
  o : List RowSpec
  g : List RowSpec
  u : List RowSpec
  dn : List RowSpec
  qn : List Nat
  kn : List Nat
  bN : Nat
  bD : Nat

/-- the layer described by the data (norm weights exactly 1 = bits 16256) -/
def layerOf (B : BlockData) (vq d H G m F : Nat) : Layer d H G m F where
  n1 := fun _ => bv 16256
  q := fun i c => bentry B.q vq (flatQ i) c
  k := fun i c => bentry B.k vq (flatQ i) c
  v := fun i c => bentry B.v vq (flatQ i) c
  o := fun c i => bentry B.o vq c (flatQ i)
  qn := fun f => bv (B.qn.getD (flatF f) 0)
  kn := fun f => bv (B.kn.getD (flatF f) 0)
  n2 := fun _ => bv 16256
  g := fun j c => bentry B.g vq j c
  u := fun j c => bentry B.u vq j c
  dn := fun c j => bentry B.dn vq c j

theorem bv_one : (bv 16256).fin ∧ (bv 16256).val = 1 := by
  refine ⟨by decide, ?_⟩
  unfold bv B16.val B16.ival B16.mag B16.ex B16.fr B16.neg
  norm_num [BitVec.toNat_ofNat]

/-- sums of a sparse rest over any index set mapped injectively into the column numbers -/
theorem sum_restAt_inj {ι : Type} [Fintype ι] (φ : ι → ℕ) (hφ : Function.Injective φ) (rest : List (Nat × Nat)) :
    ∑ i, |(bv (restAt rest (φ i))).val| ≤ (restSum rest : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  induction rest with
  | nil =>
    simp only [restAt, restSum, List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul]
    apply le_of_eq; apply Finset.sum_eq_zero; intro c _
    rw [bv_zero, NetSem2.val_zero16, abs_zero]
  | cons e es ih =>
    have hsplit : ∀ i, |(bv (restAt (e :: es) (φ i))).val| ≤ (if φ i = e.1 then |(bv e.2).val| else 0) + |(bv (restAt es (φ i))).val| := by
      intro i
      simp only [restAt]
      by_cases h : e.1 = φ i
      · rw [if_pos h, if_pos h.symm]; have := abs_nonneg (bv (restAt es (φ i))).val; linarith
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]; simp
    have hone : (∑ i, if φ i = e.1 then |(bv e.2).val| else 0) ≤ |(bv e.2).val| := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun i => φ i = e.1)).card ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        exact hφ ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h0 := abs_nonneg (bv e.2).val
      have : ((Finset.univ.filter (fun i => φ i = e.1)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      nlinarith
    calc ∑ i, |(bv (restAt (e :: es) (φ i))).val| ≤ ∑ i, ((if φ i = e.1 then |(bv e.2).val| else 0) + |(bv (restAt es (φ i))).val|) :=
          Finset.sum_le_sum fun i _ => hsplit i
      _ = (∑ i, if φ i = e.1 then |(bv e.2).val| else 0) + ∑ i, |(bv (restAt es (φ i))).val| := Finset.sum_add_distrib
      _ ≤ |(bv e.2).val| + (restSum es : ℝ) * (2:ℝ) ^ (-300:ℤ) := add_le_add hone ih
      _ = (restSum (e :: es) : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
          rw [abs_val_bv]; simp only [restSum, List.map_cons, List.sum_cons]; push_cast; ring

theorem flatQ_inj {n m : ℕ} : Function.Injective (flatQ (n := n) (m := m)) := by
  intro a b h
  unfold flatQ at h
  obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩ := a
  obtain ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩ := b
  simp only at h
  have h2m : a2 * m + a3 < 2 * m := by have : a2 ≤ 1 := by omega
                                       nlinarith
  have h2m' : b2 * m + b3 < 2 * m := by have : b2 ≤ 1 := by omega
                                        nlinarith
  have e1 : a1 = b1 := by
    have := Nat.div_add_mod (a1 * (2 * m) + (a2 * m + a3)) (2 * m)
    have hpos : 0 < 2 * m := by omega
    have k1 : (a1 * (2 * m) + (a2 * m + a3)) / (2 * m) = a1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h2m, zero_add]
    have k2 : (b1 * (2 * m) + (b2 * m + b3)) / (2 * m) = b1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h2m', zero_add]
    rw [← k1, ← k2]; congr 1; omega
  subst e1
  have h' : a2 * m + a3 = b2 * m + b3 := by omega
  have e2 : a2 = b2 := by
    rcases Nat.lt_or_ge a2 b2 with hl | hl
    · exfalso; have : a2 = 0 ∧ b2 = 1 := by omega
      obtain ⟨h0, h1⟩ := this; subst h0; subst h1; omega
    · rcases Nat.lt_or_ge b2 a2 with hl' | hl'
      · exfalso; have : b2 = 0 ∧ a2 = 1 := by omega
        obtain ⟨h0, h1⟩ := this; subst h0; subst h1; omega
      · omega
  subst e2
  have e3 : a3 = b3 := by omega
  subst e3
  rfl

end Cert
