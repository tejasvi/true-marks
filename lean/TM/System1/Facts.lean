/-
TM.System1.Facts: that the givens can always hold, and what an approved line of System 1 says, form by form, in plain
arithmetic.  For the rule system `system2 pl pr` with `Compat pl pr` (so also for `system1 parse` and for the interface's
rule system of TM.System1.Iface).

* `givensHold_givensEnv`, `givens_can_hold`: if the checker made the records, the environment that gives each name the value
  of its record makes every given true, so "given that the givens are as written" is never empty.
* `den_givensEnv`: in that environment every name with a record has the value its record holds.
* `yes_product` to `yes_equal`: if the checker made the records, the givens are as written in env, and the checker approves a
  line, then the plain statement of its form holds: an equation in the natural numbers, a sum in the integers, or a relation,
  about the values of the names and the numbers written in the line.  The value of a name is its expression in the givens
  (`den`): no checker, look-up or recorded value enters these statements.
-/
import TM.System1.Sound

namespace TM
namespace System1

variable {V : ℕ} {Name : Type}

theorem Line.isGiven_of_check_eq_given {look : Name → Option ℕ} {L : Line Name} (h : Line.check look L = .given) :
    L.isGiven = true := by
  unfold Line.check at h
  split_ifs at h with hc hg
  exact hg

variable [DecidableEq Name]

/-! ## 1. Look-ups -/

section Records

variable (pr : List (Fin V) → Option (Line Name))

theorem look_append' (rs rs' : List (Record V)) (n : Name) :
    look pr (rs ++ rs') n = (look pr rs n).or (look pr rs' n) := by
  unfold look
  rw [List.findSome?_append]

theorem look_cons_of_defines {r : Record V} {rs : List (Record V)} {n : Name} {v : ℕ}
    (h : defines pr r.line = some (n, v)) : look pr (r :: rs) n = some v := by
  unfold look
  rw [List.findSome?_cons, h]
  simp

/-- the environment of the givens as the records write them: each name gets the value its record holds, 0 without one -/
def givensEnv (rs : List (Record V)) : Name → ℕ := fun n => (look pr rs n).getD 0

end Records

/-! ## 2. The givens can always hold -/

variable {pl pr : List (Fin V) → Option (Line Name)}

/-- **The givens can hold**: if the checker made the records, the environment of the records makes every given true -/
theorem givensHold_givensEnv (hcp : Compat pl pr) {rs : List (Record V)} (hm : (system2 pl pr).Made rs) :
    (system2 pl pr).GivensHold rs (givensEnv pr rs) := by
  intro i hi hk
  have hmi := hm i hi
  rw [hk] at hmi
  change check pl pr (rs.take i) rs[i].line = .given at hmi
  cases hp : pl rs[i].line with
  | none => simp [check, hp] at hmi
  | some L =>
    have hc : Line.check (look pr (rs.take i)) L = .given := by simpa [check, hp] using hmi
    have hg := Line.isGiven_of_check_eq_given hc
    have hfr := (Line.cond_of_check_ne_no (show Line.check (look pr (rs.take i)) L ≠ .no by rw [hc]; decide)).2.1
    have hq : pr rs[i].line = some L := hcp _ _ hp
    cases L
    case given x v =>
      change meaning pl pr (rs.take i) rs[i].line (givensEnv pr rs)
      simp only [meaning, hp, Line.meaning]
      have hx : look pr (rs.take i) x = none := by simpa [Line.Fresh, Line.defName] using hfr
      have hd : defines pr rs[i].line = some (x, v) := by simp [defines, hq, Line.defines]
      have hrs : rs = rs.take i ++ rs[i] :: rs.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hi]
        exact (List.take_append_drop i rs).symm
      have hl : look pr rs x = some v := by
        rw [hrs, look_append', hx, Option.none_or]
        exact look_cons_of_defines pr hd
      simp [givensEnv, hl]
    all_goals simp [Line.isGiven] at hg

/-- the givens can hold: some environment makes every given true -/
theorem givens_can_hold (hcp : Compat pl pr) {rs : List (Record V)} (hm : (system2 pl pr).Made rs) :
    ∃ env, (system2 pl pr).GivensHold rs env :=
  ⟨givensEnv pr rs, givensHold_givensEnv hcp hm⟩

/-- with the givens as the records write them, every name with a record has the value its record holds -/
theorem den_givensEnv (hcp : Compat pl pr) {rs : List (Record V)} (hm : (system2 pl pr).Made rs) {n : Name} {v : ℕ}
    (hl : look pr rs n = some v) : den pr rs (givensEnv pr rs) n = v :=
  den_eq_of_look hcp hm (RuleSystem.holds_of_made (sound2 hcp) hm _ (givensHold_givensEnv hcp hm)) hl

/-! ## 3. What an approved line says, form by form -/

section Forms

variable {rs : List (Record V)} {l : List (Fin V)} {env : Name → ℕ}

/-- what an approved line states holds for the values of the names, in every environment in which the givens are as written -/
theorem holds_of_yes {L : Line Name} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes) (hp : pl l = some L) :
    L.Holds (den pr rs env) := by
  have h := holds_of_givens2 hcp hm hc hg
  change meaning pl pr rs l env at h
  have hc' : Line.check (look pr rs) L = .yes := by
    change check pl pr rs l = .yes at hc
    simpa [check, hp] using hc
  simp only [meaning, hp] at h
  rwa [Line.meaning_eq_holds (Line.isGiven_false_of_check_eq_yes hc')] at h

/-- **an approved product line** `x = a * b = v`: a * b = v in the natural numbers -/
theorem yes_product {x : Name} {a b : Operand Name} {v : ℕ} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes)
    (hp : pl l = some (.product x a b v)) :
    a.val (den pr rs env) * b.val (den pr rs env) = v :=
  holds_of_yes hcp hm hg hc hp

/-- **an approved exact division line** `x = a / b = v`: b is not 0 and v * b = a, so a / b = v, in the natural numbers -/
theorem yes_exactDiv {x : Name} {a b : Operand Name} {v : ℕ} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes)
    (hp : pl l = some (.exactDiv x a b v)) :
    b.val (den pr rs env) ≠ 0 ∧ v * b.val (den pr rs env) = a.val (den pr rs env) ∧
      a.val (den pr rs env) / b.val (den pr rs env) = v := by
  have h : b.val (den pr rs env) ≠ 0 ∧ v * b.val (den pr rs env) = a.val (den pr rs env) :=
    holds_of_yes hcp hm hg hc hp
  exact ⟨h.1, h.2, Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero h.1) h.2.symm⟩

/-- **an approved division line** `x = a // b = q, r`: a = q * b + r with r < b, so a / b = q and a % b = r -/
theorem yes_divRem {x : Name} {a b : Operand Name} {q r : ℕ} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes)
    (hp : pl l = some (.divRem x a b q r)) :
    a.val (den pr rs env) = q * b.val (den pr rs env) + r ∧ r < b.val (den pr rs env) ∧
      a.val (den pr rs env) / b.val (den pr rs env) = q ∧ a.val (den pr rs env) % b.val (den pr rs env) = r := by
  have h : a.val (den pr rs env) = q * b.val (den pr rs env) + r ∧ r < b.val (den pr rs env) :=
    holds_of_yes hcp hm hg hc hp
  exact ⟨h.1, h.2, div_mod_of_eq h.1 h.2⟩

/-- **an approved division line** `x = a % b = r, q`: a = q * b + r with r < b, so a % b = r and a / b = q -/
theorem yes_remDiv {x : Name} {a b : Operand Name} {r q : ℕ} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes)
    (hp : pl l = some (.remDiv x a b r q)) :
    a.val (den pr rs env) = q * b.val (den pr rs env) + r ∧ r < b.val (den pr rs env) ∧
      a.val (den pr rs env) % b.val (den pr rs env) = r ∧ a.val (den pr rs env) / b.val (den pr rs env) = q := by
  have h : a.val (den pr rs env) = q * b.val (den pr rs env) + r ∧ r < b.val (den pr rs env) :=
    holds_of_yes hcp hm hg hc hp
  exact ⟨h.1, h.2, (div_mod_of_eq h.1 h.2).2, (div_mod_of_eq h.1 h.2).1⟩

/-- **an approved sum line** `x = p s₂ p₂ ... = v`: the sum, evaluated from left to right in the integers, is v -/
theorem yes_sum {x : Name} {p : Operand Name} {more : List (Sign × Operand Name)} {v : ℕ} (hcp : Compat pl pr)
    (hm : (system2 pl pr).Made rs) (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes)
    (hp : pl l = some (.sum x p more v)) :
    sumVal (den pr rs env) p more = (v : ℤ) :=
  holds_of_yes hcp hm hg hc hp

/-- **an approved relation line** `x < a` -/
theorem yes_less {x : Name} {a : Operand Name} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes) (hp : pl l = some (.less x a)) :
    den pr rs env x < a.val (den pr rs env) :=
  holds_of_yes hcp hm hg hc hp

/-- **an approved relation line** `x > a` -/
theorem yes_greater {x : Name} {a : Operand Name} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes) (hp : pl l = some (.greater x a)) :
    a.val (den pr rs env) < den pr rs env x :=
  holds_of_yes hcp hm hg hc hp

/-- **an approved relation line** `x = y` -/
theorem yes_equal {x y : Name} (hcp : Compat pl pr) (hm : (system2 pl pr).Made rs)
    (hg : (system2 pl pr).GivensHold rs env) (hc : (system2 pl pr).check rs l = .yes) (hp : pl l = some (.equal x y)) :
    den pr rs env x = den pr rs env y :=
  holds_of_yes hcp hm hg hc hp

end Forms

end System1
end TM

#print axioms TM.System1.givensHold_givensEnv
#print axioms TM.System1.givens_can_hold
#print axioms TM.System1.den_givensEnv
#print axioms TM.System1.holds_of_yes
#print axioms TM.System1.yes_product
#print axioms TM.System1.yes_exactDiv
#print axioms TM.System1.yes_divRem
#print axioms TM.System1.yes_remDiv
#print axioms TM.System1.yes_sum
#print axioms TM.System1.yes_less
#print axioms TM.System1.yes_greater
#print axioms TM.System1.yes_equal
