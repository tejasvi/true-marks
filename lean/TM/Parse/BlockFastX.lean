/-
TM.Parse.BlockFastX: the fast block check for layers whose query and key rows exceed the joint paper's 2^14 (the slot layers 8
and 9), against the generalized check TM.Gen.BlockX.blockChkBX (query and key rows of total size up to 2^X, X <= 37).
`fastChkX`: the fast check of the block without its q and k rows, the veto part of every q and k row, and their bounds 2^(300+X)
in units of 2^-300.  `fastChkX_sound`: it gives blockChkBX, hence BlockOKX.
-/
import TM.Parse.BlockFast
import TM.Gen.BlockX

namespace TM.Parse

open Cert TM.Gen

/-- the fast check for layers with large query and key rows -/
def fastChkX (B : BlockData) (tq d Kn Ks S : Nat) (ks : List Int) (X : Nat) : Bool :=
  Nat.ble X 37 && fastChk { B with q := [], k := [] } tq d Kn Ks S ks &&
  sortedI B.q && sortedI B.k && B.q.all (rowFast ks) && B.k.all (rowFast ks) &&
  B.q.all (fun r => Nat.ble (boundS S r) (2 ^ (300 + X))) &&
  B.k.all (fun r => Nat.ble (boundS S r) (2 ^ (300 + X)))

theorem fastChkX_sound {B : BlockData} {vq tq d Kn Ks K S X : Nat} {ks : List Int} (h : fastChkX B tq d Kn Ks S ks X = true)
    (hS : vSum vq K = S) (hks : ∀ k ∈ ks, vetoAll vq K k = true) : blockChkBX B vq tq d Kn Ks K X = true := by
  unfold fastChkX at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hX, hf, sq, sk, fq, fk, bq, bk⟩ := h
  unfold blockChkBX
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨hX, fastChk_sound hf hS hks, matOK_of_fast hks fq, matOK_of_fast hks fk, ?_, ?_⟩
  · exact all_bound (P := fun x _ => Nat.ble x (2 ^ (300 + X))) sq hS bq
  · exact all_bound (P := fun x _ => Nat.ble x (2 ^ (300 + X))) sk hS bk

end TM.Parse
