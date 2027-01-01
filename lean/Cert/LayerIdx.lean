/-
Cert.LayerIdx (core Lean only): tables stored as chunks of rows, and a property of every chunk with its number, for the survival
certificate.  The same definitions as in Cert.Assemble (table certificate), repeated here so that the survival certificate depends only on
core Lean, Cert.Check and NetSem2's network semantics (not on the modules of the added block).
-/
namespace CertL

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

end CertL
