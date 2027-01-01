/-
Cert.BlockOKThm: the computable check of a block and the theorem that it gives BlockOK.
-/
import Cert.BlockChk

open scoped BigOperators
open B16 NetSem NetSem2

namespace Cert

def vexpOK (r : RowSpec) : Bool := match r.vexp with | none => true | some k => decide (-300 ≤ k)
def noVeto (r : RowSpec) : Bool := r.vexp.isNone

def gateOK (B : BlockData) (vq d Kn Ks K : Nat) (r : RowSpec) : Bool :=
  Nat.beq (rowBound B.g vq K r.i) 0 ||
  (match r.vexp with
   | none => false
   | some k => Nat.ble ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks) (2 ^ (k + 300).toNat * Kn))

def ozOK (B : BlockData) (vq tq K : Nat) (r : RowSpec) : Bool :=
  Nat.beq (rowBound B.o vq K r.i) 0 ||
  Nat.ble (10240 * B.bN * rowBound B.o vq K r.i + 1024 * B.bD * 2 ^ 250) (magU (fld tq r.i) * B.bD)

def matOK (vq K : Nat) (L : List RowSpec) : Bool := L.all (rowChkB vq K) && L.all vexpOK

/-- the whole check of a block -/
def blockChkB (B : BlockData) (vq tq d Kn Ks K : Nat) : Bool :=
  matOK vq K B.q && matOK vq K B.k && matOK vq K B.v && matOK vq K B.o && matOK vq K B.g && matOK vq K B.u && matOK vq K B.dn &&
  B.v.all noVeto && B.o.all noVeto && B.u.all noVeto && B.dn.all noVeto &&
  B.q.all (fun r => Nat.ble (rowBound B.q vq K r.i) (2 ^ 314)) &&
  B.k.all (fun r => Nat.ble (rowBound B.k vq K r.i) (2 ^ 314)) &&
  B.qn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) && B.kn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) &&
  B.v.all (fun r => Nat.ble (rowBound B.v vq K r.i * (2 * d) * B.bD) (B.bN * 2 ^ 300)) &&
  Nat.ble B.bD (B.bN * 2 ^ 50) && Nat.ble B.bN (2 ^ 30 * B.bD) && Nat.blt 0 B.bD &&
  B.o.all (fun r => Nat.ble (rowBound B.o vq K r.i) (2 ^ 320) && ozOK B vq tq K r) &&
  B.g.all (fun r => Nat.ble (rowBound B.g vq K r.i) (2 ^ 383) && gateOK B vq d Kn Ks K r) &&
  B.u.all (fun r => Nat.ble (rowBound B.u vq K r.i) (2 ^ 383))

/-- a property checked on every row spec holds for the row spec found for any index -/
theorem rowBound_le {rows : List RowSpec} {vq K : Nat} {P : Nat → Bool} (h : rows.all (fun r => P (rowBound rows vq K r.i)) = true)
    (h0 : P 0 = true) (i : Nat) : P (rowBound rows vq K i) = true := by
  cases hf : rows.find? (fun r => r.i == i) with
  | none => unfold rowBound; rw [hf]; exact h0
  | some r =>
    have := List.all_eq_true.mp h r (find_mem hf)
    have hri : r.i = i := by have := List.find?_some hf; simpa using this
    rwa [hri] at this

/-- rows without a veto part: entries are the rest, for any column numbering -/
theorem bentry_noveto {rows : List RowSpec} {vq : Nat} (hn : rows.all noVeto = true) (i c : Nat) :
    bentry rows vq i c = bv (match rows.find? (fun r => r.i == i) with | none => 0 | some r => restAt r.rest c) := by
  unfold bentry entryBits
  cases hf : rows.find? (fun r => r.i == i) with
  | none => rfl
  | some r =>
    have := List.all_eq_true.mp hn r (find_mem hf)
    unfold noVeto at this
    simp only
    cases hv : r.vexp with
    | none => rfl
    | some k => rw [hv] at this; simp at this

theorem sum_bentry_noveto {rows : List RowSpec} {vq K : Nat} (hn : rows.all noVeto = true) {ι : Type} [Fintype ι] (φ : ι → ℕ)
    (hφ : Function.Injective φ) (i : Nat) : ∑ j, |(bentry rows vq i (φ j)).val| ≤ (rowBound rows vq K i : ℝ) * (2:ℝ) ^ (-300:ℤ) := by
  simp only [bentry_noveto hn]
  unfold rowBound
  cases hf : rows.find? (fun r => r.i == i) with
  | none => simp [bv_zero, NetSem2.val_zero16]
  | some r =>
    simp only
    have := List.all_eq_true.mp hn r (find_mem hf)
    unfold noVeto at this
    cases hv : r.vexp with
    | none => simp only [add_zero]; exact sum_restAt_inj φ hφ r.rest
    | some k => rw [hv] at this; simp at this

theorem bentry_fin_noveto {rows : List RowSpec} {vq K : Nat} (hn : rows.all noVeto = true) (h : (rows.all fun r => rowChkB vq K r) = true)
    (i c : Nat) : (bentry rows vq i c).fin := by
  rw [bentry_noveto hn]
  split
  · exact bv_fin (by decide)
  · rename_i r hr
    have hr' := List.all_eq_true.mp h r (find_mem hr)
    unfold rowChkB at hr'
    simp only [Bool.and_eq_true] at hr'
    exact restAt_fin hr'.1 c

theorem zero_of_sum_le {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∑ j, |f j| ≤ 0) (j : ι) : f j = 0 := by
  have hs : ∑ j, |f j| = 0 := le_antisymm h (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (f j))).mp hs j (Finset.mem_univ _)
  exact abs_eq_zero.mp this

theorem qn_ok {L : List Nat} (h : L.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) = true) (n : Nat) :
    (bv (L.getD n 0)).fin ∧ |(bv (L.getD n 0)).val| ≤ 2 ^ 20 := by
  by_cases hn : n < L.length
  · rw [List.getD_eq_getElem _ _ hn]
    have hm := List.all_eq_true.mp h _ (List.getElem_mem hn)
    simp only [Bool.and_eq_true, Nat.ble_eq] at hm
    refine ⟨bv_fin hm.1, ?_⟩
    rw [abs_val_bv]
    have : (magU L[n] : ℝ) ≤ 2 ^ 320 := by exact_mod_cast hm.2
    calc (magU L[n] : ℝ) * (2:ℝ) ^ (-300:ℤ) ≤ 2 ^ 320 * (2:ℝ) ^ (-300:ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ 20 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; norm_num
  · rw [List.getD_eq_default _ _ (by omega), bv_zero, NetSem2.val_zero16]
    exact ⟨by decide, by norm_num⟩

end Cert
