/-
TM.Look.P11Sem: what the look-up heads of layer 11 find, as a statement about records (no layers involved): the records that the
network writes (`recAt` at the YES and GIVEN positions behind a MARK) are the rule system's records that define a name, with
the same name and value; a name is defined by at most one of them; and the rule system's look-up of a name on the records before
a position is the value of the network's record of that name before the position.
-/
import TM.Look.Inner

set_option maxRecDepth 100000

open NetSem NetSem2 TM.System1

namespace TM.Look

/-- **the records in the network and the rule system's look-up**: under the hypotheses of (L) on the rule system and the text,
(1) at most one YES or GIVEN position of the text carries a record of the name n; (2) the look-up of n on the records before p
gives v exactly when a YES or GIVEN position before p carries the record (n, v) -/
def RecSem : Prop :=
  ∀ {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env),
    (∀ l, R.defines l = (parse l).bind lineDefines) → (∀ rs l, R.check rs l ≠ .no → (okParse parse l).isSome) →
    R.DefinesOnce → ∀ (T : ℕ) (ts : Fin T → Fin Vq), R.Made (recordsBefore q4 ts T) → ∀ n : Nm,
      (∀ q q' : Fin T, (ts q = q4.YES ∨ ts q = q4.GIVEN) → (ts q' = q4.YES ∨ ts q' = q4.GIVEN) → ∀ v v' : ℕ,
        recAt parse ts q = some (n, v) → recAt parse ts q' = some (n, v') → q = q') ∧
      (∀ (p : Fin T) (v : ℕ), R.lookup (recordsBefore q4 ts p.val) n = some v ↔
        ∃ q : Fin T, q < p ∧ (ts q = q4.YES ∨ ts q = q4.GIVEN) ∧ recAt parse ts q = some (n, v))

end TM.Look
