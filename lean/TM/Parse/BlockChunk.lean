/-
TM.Parse.BlockChunk: the fast block check split into one predicate per row, so that a large layer can be checked chunk by chunk
(each chunk its own kernel run, as the joint paper's Cert.Join does for the table).  `fastChkX_of_rows`: sorted matrices, every row
of every matrix checked by its row predicate, and the global conditions on beta give `fastChkX`.
-/
import TM.Parse.BlockFastX

namespace TM.Parse

open Cert TM.Gen

/-- the row predicates of the fast check (q and k rows with the bound 2^(300+X)) -/
def qkRow (S : Nat) (ks : List Int) (X : Nat) (r : RowSpec) : Bool := rowFast ks r && Nat.ble (boundS S r) (2 ^ (300 + X))
def vRow (S d bN bD : Nat) (ks : List Int) (r : RowSpec) : Bool :=
  rowFast ks r && noVeto r && Nat.ble (boundS S r * (2 * d) * bD) (bN * 2 ^ 300)
def oRow (B : BlockData) (S tq : Nat) (ks : List Int) (r : RowSpec) : Bool :=
  rowFast ks r && noVeto r && (Nat.ble (boundS S r) (2 ^ 320) && ozFast B S tq r)
def gRow (S d Kn Ks : Nat) (ks : List Int) (r : RowSpec) : Bool :=
  rowFast ks r && (Nat.ble (boundS S r) (2 ^ 383) && gateFast S d Kn Ks r)
def uRow (S : Nat) (ks : List Int) (r : RowSpec) : Bool := rowFast ks r && noVeto r && Nat.ble (boundS S r) (2 ^ 383)
def dnRow (ks : List Int) (r : RowSpec) : Bool := rowFast ks r && noVeto r

theorem all_split {l : List RowSpec} {P Q : RowSpec → Bool} (h : l.all (fun r => P r && Q r) = true) :
    l.all P = true ∧ l.all Q = true := by
  rw [List.all_eq_true] at h
  refine ⟨List.all_eq_true.mpr fun r hr => ?_, List.all_eq_true.mpr fun r hr => ?_⟩
  · have := h r hr; simp only [Bool.and_eq_true] at this; exact this.1
  · have := h r hr; simp only [Bool.and_eq_true] at this; exact this.2

/-- **the fast check from its row predicates** -/
theorem fastChkX_of_rows {B : BlockData} {tq d Kn Ks S X : Nat} {ks : List Int} (hX : Nat.ble X 37 = true)
    (sq : sortedI B.q = true) (sk : sortedI B.k = true) (sv : sortedI B.v = true) (so : sortedI B.o = true)
    (sg : sortedI B.g = true) (su : sortedI B.u = true) (sdn : sortedI B.dn = true)
    (hq : B.q.all (qkRow S ks X) = true) (hk : B.k.all (qkRow S ks X) = true)
    (hv : B.v.all (vRow S d B.bN B.bD ks) = true) (ho : B.o.all (oRow B S tq ks) = true)
    (hg : B.g.all (gRow S d Kn Ks ks) = true) (hu : B.u.all (uRow S ks) = true) (hdn : B.dn.all (dnRow ks) = true)
    (hqn : B.qn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) = true)
    (hkn : B.kn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) = true)
    (b1 : Nat.ble B.bD (B.bN * 2 ^ 50) = true) (b2 : Nat.ble B.bN (2 ^ 30 * B.bD) = true) (b3 : Nat.blt 0 B.bD = true) :
    fastChkX B tq d Kn Ks S ks X = true := by
  obtain ⟨fq, bq⟩ := all_split hq
  obtain ⟨fk, bk⟩ := all_split hk
  obtain ⟨hv1, bv⟩ := all_split hv
  obtain ⟨fv, nv⟩ := all_split hv1
  obtain ⟨ho1, bo⟩ := all_split ho
  obtain ⟨fo, no⟩ := all_split ho1
  obtain ⟨fg, bg⟩ := all_split hg
  obtain ⟨hu1, bu⟩ := all_split hu
  obtain ⟨fu, nu⟩ := all_split hu1
  obtain ⟨fdn, ndn⟩ := all_split hdn
  unfold fastChkX fastChk
  simp only [Bool.and_eq_true, and_assoc]
  exact ⟨hX, rfl, rfl, sv, so, sg, su, sdn, rfl, rfl, fv, fo, fg, fu, fdn, nv, no, nu, ndn, rfl, rfl, hqn, hkn, bv, b1, b2,
    b3, bo, bg, bu, sq, sk, fq, fk, bq, bk⟩

end TM.Parse
