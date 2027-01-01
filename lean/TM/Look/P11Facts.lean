/-
TM.Look.P11Facts: two facts that the look-up proof of layer 11 (P11) takes as hypotheses, stated here exactly, to be proven
separately:
* `OrdKeys`: at a row with the host facts of an ordinary token (PlainRow, v40 with the margin K40), every QK-normed key entry of
  layer 11 (groups 0-3, before the rotation) is within 1/50 of -1 (a/lookup/DESIGN_LOOKUP.md section 6; the common term
  2^6 v40 . xhat dominates every row's rest);
* `YesNorm`: at a YES or GIVEN row after layer 10 (`Yes10` over the file's row PYES), the normalised row (layer 11's norm, weight
  1) is 0 at the columns of v40 and at column 17, between 3 and 16/5 at column 10, and at the copy columns: for a record (n, v)
  exactly +-127/2048 at the name copies (by the code bits of n), 127/2048 at copy_found, 127/2048 or 0 at the value copies (by
  the BCD bits of v); without a record at most 2^-36 in size.
-/
import TM.Look.P11Mech

set_option maxRecDepth 100000

open NetSem NetSem2

namespace TM.Look.L11

/-- the QK-normed keys of layer 11 on a stream y, before the rotation (group g, position j, dimension d) -/
def keyN (K : Kernel) {T : ℕ} (y : Fin T → Fin dq → B16) : Fin Gq × Fin T → HD mq → B16 :=
  K.norm A11.kn (fun (i : Fin Gq × Fin T) d => K.lin A11.k (K.norm A11.n1 y) i.2 (i.1, d))

/-- **(a) the keys at an ordinary row**: within 1/50 of -1 -/
def OrdKeys : Prop :=
  ∀ (K : Kernel), KR3 K → ∀ {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T), PlainRow (y j) → VetoMargin veto40 K40 (y j) →
    ∀ g : Fin Gq, g.val < 4 → ∀ d : HD mq, (keyN K y (g, j) d).fin ∧ |(keyN K y (g, j) d).val + 1| ≤ 1 / 50

/-- **(b) the normalised YES or GIVEN row after layer 10** -/
def YesNorm : Prop :=
  ∀ (K : Kernel), KR3 K → ∀ {T : ℕ} (y : Fin T → Fin dq → B16) (j : Fin T) (rec : Option (Nm × ℕ)),
    Yes10 rec (Cert.rowE TM.Parse.PYES dq) (y j) →
    (∀ c, (K.norm A11.n1 y j c).fin) ∧
    (∀ c : Fin dq, (c.val ∈ Q4.v40Cols ∨ c.val = 17) → (K.norm A11.n1 y j c).val = 0) ∧
    (3 ≤ at' (K.norm A11.n1 y j) 10 ∧ at' (K.norm A11.n1 y j) 10 ≤ 16 / 5) ∧
    match rec with
    | some (n, v) =>
      at' (K.norm A11.n1 y j) (cCopy 0) = 127 / 2048 ∧
      (∀ b < 22, at' (K.norm A11.n1 y j) (cCopy (2 + b)) = if codeBitN n b then 127 / 2048 else -(127 / 2048)) ∧
      (∀ i < 36, at' (K.norm A11.n1 y j) (cCopy (24 + i)) = if bcdN v (i / 4) (i % 4) then 127 / 2048 else 0)
    | none => ∀ i < 60, |at' (K.norm A11.n1 y j) (cCopy i)| ≤ (2 : ℝ) ^ (-36 : ℤ)

end TM.Look.L11
