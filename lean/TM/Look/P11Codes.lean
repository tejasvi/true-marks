/-
TM.Look.P11Codes: the two facts about the name codes (TM.Q4Data.nameCode, a/lookup/name_codes.json) that the look-up levels use:
every code word has weight 11 (11 bits 1 among its 22), and two different names have code words at distance at least 8.
-/
import TM.Look.Inner

namespace TM.Look

/-- **every code word has weight 11** -/
def CodeWeight : Prop :=
  ∀ n : Nm, (Finset.univ.filter fun b : Fin 22 => codeBitN n b.val = true).card = 11

/-- **two different names are at code distance at least 8** -/
def CodeDist : Prop :=
  ∀ n n' : Nm, n ≠ n' → 8 ≤ (Finset.univ.filter fun b : Fin 22 => codeBitN n b.val ≠ codeBitN n' b.val).card

end TM.Look
