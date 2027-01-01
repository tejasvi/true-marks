/-
Cert.Assemble: from the kernel's verdicts on chunks of rows to one statement about every row of a table.
A table is a list of chunks (lists of rows); chunk k holds the rows R*k ... R*k+R-1.  Each chunk is checked in its own module.
-/
import Cert.Sound

namespace Cert

/-- the rows that `allChkFrom` checked pass `rowChk` -/
theorem allChkFrom_spec {Q R d Kn Ks enum eden : Nat} {skip : List Nat} :
    ∀ (L : List Nat) (b : Nat), allChkFrom Q R d Kn Ks enum eden skip b L = true →
      ∀ i < L.length, b + i ∉ skip → rowChk (L.getD i 0) Q R d Kn Ks enum eden = true
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | P :: Ps, b, h, i, hi, hs => by
    simp only [allChkFrom, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      rcases h1 with h1 | h1
      · exfalso; apply hs; simpa using h1
      · simpa using h1
    | succ i =>
      have hi' : i < Ps.length := by simp at hi; omega
      have hs' : b + 1 + i ∉ skip := by rwa [show b + 1 + i = b + (i + 1) by omega]
      simpa using allChkFrom_spec Ps (b + 1) h2 i hi' hs'

/-- a property of every chunk, with its number -/
def AllIdx (P : Nat → List Nat → Prop) : Nat → List (List Nat) → Prop
  | _, [] => True
  | s, L :: Ls => P s L ∧ AllIdx P (s + 1) Ls

theorem AllIdx.get {P : Nat → List Nat → Prop} :
    ∀ (Ls : List (List Nat)) (s : Nat), AllIdx P s Ls → ∀ k < Ls.length, P (s + k) (Ls.getD k [])
  | [], _, _, k, hk => absurd hk (by simp)
  | L :: Ls, s, h, k, hk => by
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero => simpa using h1
    | succ k =>
      have hk' : k < Ls.length := by simp at hk; omega
      have := AllIdx.get Ls (s + 1) h2 k hk'
      simpa [show s + 1 + k = s + (k + 1) by omega] using this

/-- the row of number `t` in a table stored as chunks of `R` rows -/
def tblRow (chunks : List (List Nat)) (R t : Nat) : Nat := (chunks.getD (t / R) []).getD (t % R) 0

/-- every row of the table that is not skipped passes, if every chunk passed -/
theorem tbl_ok {Q Rt d Kn Ks enum eden R V : Nat} {skip : List Nat} {chunks : List (List Nat)} (hR : 0 < R)
    (hlen : V ≤ R * chunks.length)
    (h : AllIdx (fun k L => allChkFrom Q Rt d Kn Ks enum eden skip (R * k) L = true ∧ min R (V - R * k) ≤ L.length) 0 chunks)
    (t : Nat) (ht : t < V) (hs : t ∉ skip) : rowChk (tblRow chunks R t) Q Rt d Kn Ks enum eden = true := by
  have hk : t / R < chunks.length := by
    rw [Nat.div_lt_iff_lt_mul hR]; rw [Nat.mul_comm] at hlen; omega
  obtain ⟨h1, h2⟩ := AllIdx.get chunks 0 h (t / R) hk
  rw [zero_add] at h1 h2
  have hmod : t % R < R := Nat.mod_lt _ hR
  have hdm : R * (t / R) + t % R = t := Nat.div_add_mod t R
  have hi : t % R < (chunks.getD (t / R) []).length := by
    refine lt_of_lt_of_le ?_ h2
    rw [lt_min_iff]; exact ⟨hmod, by omega⟩
  exact allChkFrom_spec _ _ h1 (t % R) hi (by rw [hdm]; exact hs)

end Cert
