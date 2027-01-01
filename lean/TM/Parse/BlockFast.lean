/-
TM.Parse.BlockFast: a faster kernel check for the joint paper's block conditions (`Cert.blockChkB`), for layers with thousands of
rows.

`Cert.blockChkB` recomputes, for every row with a veto part, the veto's encodings over 2^K channels (`rowChkB`) and the veto's sum
`vSum` (inside `rowBound`, several times per row), and finds every row again by `List.find?`.  Here:
* the rows of every matrix are sorted by index with distinct indices (`sortedI`), so `find?` returns the row itself
  (`find_self`);
* the veto's sum is a parameter S, proved once (`Cert.vSum vq K = S`);
* the veto encodings are checked once per veto exponent k in a list ks (`vetoAll`), and a row only checks that its exponent is
  one of them.
`fastChk_sound`: the fast check, the value of the veto sum and the veto check of every listed exponent give `Cert.blockChkB`,
hence (Cert.blockOK_of_chk) BlockOK.
-/
import Cert.BlockOKThm

namespace TM.Parse

open Cert

/-! ## Sorted rows -/

/-- the indices of the rows strictly increase -/
def sortedI : List RowSpec → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a.i < b.i) && sortedI (b :: l)

theorem sortedI_tail {a : RowSpec} {l : List RowSpec} (h : sortedI (a :: l) = true) : sortedI l = true := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [sortedI, Bool.and_eq_true] at h
    exact h.2

theorem sortedI_lt : ∀ {a : RowSpec} {l : List RowSpec}, sortedI (a :: l) = true → ∀ r ∈ l, a.i < r.i
  | _, [], _, r, hr => absurd hr (by simp)
  | a, b :: l, h, r, hr => by
    simp only [sortedI, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with h1 | h1
    · rw [h1]; exact h.1
    · exact lt_trans h.1 (sortedI_lt h.2 r h1)

/-- in sorted rows, the row found for the index of a row is that row -/
theorem find_self : ∀ {l : List RowSpec}, sortedI l = true → ∀ r ∈ l, l.find? (fun r' => r'.i == r.i) = some r
  | [], _, r, hr => absurd hr (by simp)
  | a :: l, h, r, hr => by
    rcases List.mem_cons.mp hr with h1 | h1
    · subst h1
      simp
    · have hlt := sortedI_lt h r h1
      have hne : (a.i == r.i) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [List.find?_cons, hne]
      exact find_self (sortedI_tail h) r h1

/-! ## The veto, once per exponent -/

/-- the veto encodings at exponent k over the channels c < 2^K (the veto part of `Cert.rowChkB`) -/
def vetoAll (vq K : Nat) (k : Int) : Bool := allBelow (fun c => fld vq c % 32768 == 0 || encOk (vInt vq c) k) K 0

/-- the bound of a row with the veto sum S (the value of `Cert.rowBound` for that row, `rowBound_self`) -/
def boundS (S : Nat) (r : RowSpec) : Nat :=
  restSum r.rest + match r.vexp with
    | none => 0
    | some k => S * 2 ^ (k + 300).toNat

theorem rowBound_self {l : List RowSpec} (h : sortedI l = true) {vq K S : Nat} (hS : vSum vq K = S) {r : RowSpec}
    (hr : r ∈ l) : rowBound l vq K r.i = boundS S r := by
  unfold rowBound boundS
  rw [find_self h r hr]
  simp only
  rw [hS]
  cases r.vexp <;> rfl

/-- the per-row part of `Cert.rowChkB` and `Cert.vexpOK`, with the veto checked once per exponent of ks -/
def rowFast (ks : List Int) (r : RowSpec) : Bool :=
  (r.rest.all fun e => finB e.2) &&
  (match r.vexp with
   | none => true
   | some k => ks.contains k && decide (-300 ≤ k))

theorem rowChkB_of_fast {vq K : Nat} {ks : List Int} (hks : ∀ k ∈ ks, vetoAll vq K k = true) {r : RowSpec}
    (h : rowFast ks r = true) : rowChkB vq K r = true ∧ vexpOK r = true := by
  unfold rowFast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  unfold rowChkB vexpOK
  cases hv : r.vexp with
  | none => simp [h1]
  | some k =>
    rw [hv] at h2
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h2
    have := hks k h2.1
    unfold vetoAll at this
    refine ⟨?_, ?_⟩
    · simp only [h1, this, Bool.and_self]
    · simpa using h2.2

theorem matOK_of_fast {vq K : Nat} {ks : List Int} (hks : ∀ k ∈ ks, vetoAll vq K k = true) {L : List RowSpec}
    (h : L.all (rowFast ks) = true) : matOK vq K L = true := by
  unfold matOK
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun r hr => (rowChkB_of_fast hks (List.all_eq_true.mp h r hr)).1,
    fun r hr => (rowChkB_of_fast hks (List.all_eq_true.mp h r hr)).2⟩

/-! ## The fast check -/

/-- `Cert.gateOK` with the bound of the row itself -/
def gateFast (S d Kn Ks : Nat) (r : RowSpec) : Bool :=
  Nat.beq (boundS S r) 0 ||
  (match r.vexp with
   | none => false
   | some k => Nat.ble ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks) (2 ^ (k + 300).toNat * Kn))

/-- `Cert.ozOK` with the bound of the row itself -/
def ozFast (B : BlockData) (S tq : Nat) (r : RowSpec) : Bool :=
  Nat.beq (boundS S r) 0 ||
  Nat.ble (10240 * B.bN * boundS S r + 1024 * B.bD * 2 ^ 250) (magU (fld tq r.i) * B.bD)

/-- **the fast check** of a block: every matrix sorted, every row checked once (bounds with the veto sum S, veto exponents in ks),
and the same inequalities as `Cert.blockChkB` -/
def fastChk (B : BlockData) (tq d Kn Ks S : Nat) (ks : List Int) : Bool :=
  sortedI B.q && sortedI B.k && sortedI B.v && sortedI B.o && sortedI B.g && sortedI B.u && sortedI B.dn &&
  B.q.all (rowFast ks) && B.k.all (rowFast ks) && B.v.all (rowFast ks) && B.o.all (rowFast ks) &&
  B.g.all (rowFast ks) && B.u.all (rowFast ks) && B.dn.all (rowFast ks) &&
  B.v.all noVeto && B.o.all noVeto && B.u.all noVeto && B.dn.all noVeto &&
  B.q.all (fun r => Nat.ble (boundS S r) (2 ^ 314)) &&
  B.k.all (fun r => Nat.ble (boundS S r) (2 ^ 314)) &&
  B.qn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) && B.kn.all (fun b => finB b && Nat.ble (magU b) (2 ^ 320)) &&
  B.v.all (fun r => Nat.ble (boundS S r * (2 * d) * B.bD) (B.bN * 2 ^ 300)) &&
  Nat.ble B.bD (B.bN * 2 ^ 50) && Nat.ble B.bN (2 ^ 30 * B.bD) && Nat.blt 0 B.bD &&
  B.o.all (fun r => Nat.ble (boundS S r) (2 ^ 320) && ozFast B S tq r) &&
  B.g.all (fun r => Nat.ble (boundS S r) (2 ^ 383) && gateFast S d Kn Ks r) &&
  B.u.all (fun r => Nat.ble (boundS S r) (2 ^ 383))

/-- a check of every row through `rowBound` follows from the same check through `boundS`, on sorted rows -/
theorem all_bound {l : List RowSpec} (hs : sortedI l = true) {vq K S : Nat} (hS : vSum vq K = S) {P : Nat → RowSpec → Bool}
    (h : l.all (fun r => P (boundS S r) r) = true) : l.all (fun r => P (rowBound l vq K r.i) r) = true := by
  rw [List.all_eq_true] at h ⊢
  intro r hr
  rw [rowBound_self hs hS hr]
  exact h r hr

/-- **the fast check gives the joint paper's check** -/
theorem fastChk_sound {B : BlockData} {vq tq d Kn Ks K S : Nat} {ks : List Int} (h : fastChk B tq d Kn Ks S ks = true)
    (hS : vSum vq K = S) (hks : ∀ k ∈ ks, vetoAll vq K k = true) : blockChkB B vq tq d Kn Ks K = true := by
  unfold fastChk at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨sq, sk, sv, so, sg, su, sdn, fq, fk, fv, fo, fg, fu, fdn, nv, no, nu, ndn, bq, bk, bqn, bkn, bv, b1, b2, b3, bo,
    bg, bu⟩ := h
  unfold blockChkB
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨matOK_of_fast hks fq, matOK_of_fast hks fk, matOK_of_fast hks fv, matOK_of_fast hks fo, matOK_of_fast hks fg,
    matOK_of_fast hks fu, matOK_of_fast hks fdn, nv, no, nu, ndn, ?_, ?_, bqn, bkn, ?_, b1, b2, b3, ?_, ?_, ?_⟩
  · exact all_bound (P := fun x _ => Nat.ble x (2 ^ 314)) sq hS bq
  · exact all_bound (P := fun x _ => Nat.ble x (2 ^ 314)) sk hS bk
  · exact all_bound (P := fun x _ => Nat.ble (x * (2 * d) * B.bD) (B.bN * 2 ^ 300)) sv hS bv
  · have := all_bound (P := fun x r => Nat.ble x (2 ^ 320) && (Nat.beq x 0 ||
      Nat.ble (10240 * B.bN * x + 1024 * B.bD * 2 ^ 250) (magU (fld tq r.i) * B.bD))) so hS bo
    exact this
  · have := all_bound (P := fun x r => Nat.ble x (2 ^ 383) && (Nat.beq x 0 ||
      (match r.vexp with
       | none => false
       | some k => Nat.ble ((200 * 2 ^ 300 + 2 * d * restSum r.rest) * 2 ^ Ks) (2 ^ (k + 300).toNat * Kn)))) sg hS bg
    exact this
  · exact all_bound (P := fun x _ => Nat.ble x (2 ^ 383)) su hS bu

end TM.Parse
