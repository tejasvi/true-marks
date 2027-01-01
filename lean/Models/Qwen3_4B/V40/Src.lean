/-
Models.Qwen3_4B.V40.Src (core Lean only): the check that a stored row's entries in the 60 source columns of the copy head are at
most 6 rho in size (the host fact `srcMax` of the interface), and its check over a list of rows, split along appended pieces as
`Cert.allChkFrom` is (Cert.Join).  The soundness of the row check is in Models.Qwen3_4B.V40.SrcSound.
-/
import Models.Qwen3_4B.V40.P40

namespace Models.Qwen3_4B.V40

/-- the check of one stored row P (2560 fields): no entry is out of range or -0 (the low part of `Cert.rowGo` with veto and
thresholds 0), and every source column c has 2560 * 10^6 * m_c^2 <= 36 * 10^6 * S + 36 * 2560 * 2^266, where m_c is the
entry's magnitude and S the sum of the squared magnitudes (units 2^-133 and 2^-266): |e_c| <= 6 rho with eps = 10^-6 -/
def srcChk (P : Nat) : Bool :=
  Nat.beq (Cert.rowGo 10 P 0 0 % 2 ^ 512) 0 &&
    srcCols.all (fun c => Nat.ble (2560 * 1000000 * (Cert.magOf (Cert.fld P c) * Cert.magOf (Cert.fld P c)))
      (36 * 1000000 * (Cert.rowGo 10 P 0 0 / 2 ^ 1536) + 36 * 2560 * 2 ^ 266))

/-- the rows of a list, the first one with number `b`; rows whose number is in `skip` are not checked -/
def srcAllFrom (skip : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | b, P :: Ps => (skip.contains b || srcChk P) && srcAllFrom skip (b + 1) Ps

theorem srcAllFrom_append (skip : List Nat) :
    ∀ (L1 L2 : List Nat) (b : Nat), srcAllFrom skip b (L1 ++ L2) = (srcAllFrom skip b L1 && srcAllFrom skip (b + L1.length) L2)
  | [], L2, b => by simp [srcAllFrom]
  | P :: Ps, L2, b => by
    simp only [List.cons_append, srcAllFrom, List.length_cons]
    rw [srcAllFrom_append skip Ps L2 (b + 1), Bool.and_assoc, show b + 1 + Ps.length = b + (Ps.length + 1) by omega]

/-- the rows that `srcAllFrom` checked pass `srcChk` -/
theorem srcAllFrom_spec {skip : List Nat} :
    ∀ (L : List Nat) (b : Nat), srcAllFrom skip b L = true → ∀ i < L.length, b + i ∉ skip → srcChk (L.getD i 0) = true
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | P :: Ps, b, h, i, hi, hs => by
    simp only [srcAllFrom, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      rcases h1 with h1 | h1
      · exfalso; apply hs; simpa using h1
      · simpa using h1
    | succ i =>
      have hi' : i < Ps.length := by simp at hi; omega
      have hs' : b + 1 + i ∉ skip := by rwa [show b + 1 + i = b + (i + 1) by omega]
      simpa using srcAllFrom_spec Ps (b + 1) h2 i hi' hs'

end Models.Qwen3_4B.V40
