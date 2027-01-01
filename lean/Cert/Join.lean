/-
Cert.Join (core Lean only): the check of a list of rows splits along appended pieces, so that a chunk of rows can be checked by several
kernel runs (each run keeps its own cache; memory stays small).
-/
import Cert.Check

namespace Cert

theorem allChkFrom_append (Q R d Kn Ks enum eden : Nat) (skip : List Nat) :
    ∀ (L1 L2 : List Nat) (b : Nat), allChkFrom Q R d Kn Ks enum eden skip b (L1 ++ L2) =
      (allChkFrom Q R d Kn Ks enum eden skip b L1 && allChkFrom Q R d Kn Ks enum eden skip (b + L1.length) L2)
  | [], L2, b => by simp [allChkFrom]
  | P :: Ps, L2, b => by
    simp only [List.cons_append, allChkFrom, List.length_cons]
    rw [allChkFrom_append Q R d Kn Ks enum eden skip Ps L2 (b + 1), Bool.and_assoc,
      show b + 1 + Ps.length = b + (Ps.length + 1) by omega]

end Cert
