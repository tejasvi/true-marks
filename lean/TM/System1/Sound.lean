/-
TM.System1.Sound: the obligations of System 1 as a rule system of TM.Statement, proven for every token-level parser:
`sound` (RuleSystem.Sound), `definesOnce` (RuleSystem.DefinesOnce) and `byName` (RuleSystem.ByName).  Then what the
specification of the token-level part gives: at most one parser meets it, and it fixes the verdict on every token line.

The heart of the soundness proof is `den_eq_of_look`: if the checker made the records and every record holds in env, then
every name with a record stands, in env, for the value its record holds.  So the checker's arithmetic with the recorded
values is the arithmetic of the line's meaning.
-/
import TM.System1.Defs

namespace TM
namespace System1

/-! ## 1. Records added one at a time (for every rule system) -/

section General

variable {V : ℕ} {Name Val Env : Type} {R : RuleSystem V Name Val Env}

/-- the checker made the records rs ++ [r] exactly when it made rs and its verdict on the line of r is the kind of r -/
theorem made_snoc_iff {rs : List (Record V)} {r : Record V} :
    R.Made (rs ++ [r]) ↔ R.Made rs ∧ R.check rs r.line = r.kind.verdict := by
  refine ⟨fun h => ⟨fun i hi => ?_, ?_⟩, fun h => RuleSystem.made_snoc h.1 h.2⟩
  · have h' := h i (by rw [List.length_append, List.length_singleton]; omega)
    rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at h'
  · have h' := h rs.length (by simp)
    have e1 : (rs ++ [r]).take rs.length = rs := by simp
    have e2 : (rs ++ [r])[rs.length] = r := by simp
    rwa [e1, e2] at h'

/-- every record of rs ++ [r] holds exactly when every record of rs holds and r holds in the context of rs -/
theorem allHold_snoc_iff {rs : List (Record V)} {r : Record V} {env : Env} :
    R.AllHold (rs ++ [r]) env ↔ R.AllHold rs env ∧ R.meaning rs r.line env := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h' := h i (by rw [List.length_append, List.length_singleton]; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at h'
    · have h' := h rs.length (by simp)
      have e1 : (rs ++ [r]).take rs.length = rs := by simp
      have e2 : (rs ++ [r])[rs.length] = r := by simp
      rwa [e1, e2] at h'
  · rintro ⟨h1, h2⟩ i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i rs.length with hlt | hge
    · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
      exact h1 i hlt
    · obtain rfl : i = rs.length := by omega
      have e1 : (rs ++ [r]).take rs.length = rs := by simp
      have e2 : (rs ++ [r])[rs.length] = r := by simp
      rw [e1, e2]
      exact h2

end General

/-! ## 2. Facts on parsed lines -/

section Lines

variable {Name : Type}

/-- division with remainder: a = q * b + r with r < b gives the quotient q and the remainder r -/
theorem div_mod_of_eq {a b q r : ℕ} (h : a = q * b + r) (hr : r < b) : a / b = q ∧ a % b = r :=
  (Nat.div_mod_unique (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)).2 ⟨by rw [h]; ring, hr⟩

theorem Operand.val_congr {f g : Name → ℕ} (a : Operand Name) (h : ∀ n ∈ a.names, f n = g n) :
    a.val f = a.val g := by
  cases a with
  | name n => exact h n (by simp [Operand.names])
  | num k => rfl

theorem sumFrom_congr {f g : Name → ℕ} (more : List (Sign × Operand Name))
    (h : ∀ n ∈ more.flatMap (fun sq => sq.2.names), f n = g n) (acc : ℤ) :
    sumFrom f acc more = sumFrom g acc more := by
  induction more generalizing acc with
  | nil => rfl
  | cons sq rest ih =>
    obtain ⟨s, q⟩ := sq
    rw [List.flatMap_cons] at h
    have hq : q.val f = q.val g := q.val_congr fun n hn => h n (List.mem_append_left _ hn)
    have hr : ∀ acc, sumFrom f acc rest = sumFrom g acc rest := ih fun n hn => h n (List.mem_append_right _ hn)
    cases s <;> simp only [sumFrom, hq, hr]

namespace Line

/-- what a line states depends only on the values of the names that must have a record -/
theorem holds_congr {f g : Name → ℕ} (L : Line Name) (h : ∀ n ∈ L.opNames, f n = g n) :
    L.Holds f ↔ L.Holds g := by
  cases L with
  | given x v => exact Iff.rfl
  | product x a b v =>
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    have hb := b.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, ha, hb]
  | exactDiv x a b v =>
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    have hb := b.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, ha, hb]
  | divRem x a b q r =>
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    have hb := b.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, ha, hb]
  | remDiv x a b r q =>
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    have hb := b.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, ha, hb]
  | sum x p more v =>
    have hp := p.val_congr fun n hn => h n (by simp [opNames, hn])
    have hm := sumFrom_congr more fun n hn => h n (by simp only [opNames]; exact List.mem_append_right _ hn)
    simp only [Holds, sumVal, hp, hm]
  | less x a =>
    have hx := h x (by simp [opNames])
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, hx, ha]
  | greater x a =>
    have hx := h x (by simp [opNames])
    have ha := a.val_congr fun n hn => h n (by simp [opNames, hn])
    simp only [Holds, hx, ha]
  | equal x y =>
    have hx := h x (by simp [opNames])
    have hy := h y (by simp [opNames])
    simp only [Holds, hx, hy]

/-- the checker's verdict depends only on the look-up of the names that the line uses -/
theorem check_congr {look look' : Name → Option ℕ} (L : Line Name) (h : ∀ n ∈ L.uses, look n = look' n) :
    check look L = check look' L := by
  have hf : Fresh look L ↔ Fresh look' L := by
    unfold Fresh
    cases hd : L.defName with
    | none => exact Iff.rfl
    | some x =>
      have hx : look x = look' x := h x (by simp [uses, hd])
      simp [hx]
  have hk : Known look L ↔ Known look' L := by
    unfold Known
    exact forall₂_congr fun n hn => by rw [h n (by simp [uses, hn])]
  have hh : L.Holds (valOf look) ↔ L.Holds (valOf look') :=
    L.holds_congr fun n hn => by simp only [valOf, h n (by simp [uses, hn])]
  unfold check
  exact if_congr (and_congr Iff.rfl (and_congr hf (and_congr hk hh))) rfl rfl

theorem defName_of_defines {L : Line Name} {n : Name} {v : ℕ} (h : L.defines = some (n, v)) :
    L.defName = some n := by
  cases L <;> simp_all [defines, defName]

theorem defName_of_exprVal {env f : Name → ℕ} {L : Line Name} {x : Name} {e : ℕ}
    (h : L.exprVal env f = some (x, e)) : L.defName = some x := by
  cases L <;> simp_all [exprVal, defName]

/-- a verdict other than NO: the line is well formed, its defined name has no record, every name it needs has one, and what
it states holds with the recorded values -/
theorem cond_of_check_ne_no {look : Name → Option ℕ} {L : Line Name} (h : check look L ≠ .no) :
    L.WF ∧ Fresh look L ∧ Known look L ∧ L.Holds (valOf look) := by
  unfold check at h
  split_ifs at h with hc hg <;> first | exact hc | exact absurd rfl h

/-- the verdict YES is never given to a line of the given form -/
theorem isGiven_false_of_check_eq_yes {look : Name → Option ℕ} {L : Line Name} (h : check look L = .yes) :
    L.isGiven = false := by
  unfold check at h
  split_ifs at h with hc hg
  simpa using hg

/-- a line that is not of the given form means what it states -/
theorem meaning_eq_holds {env f : Name → ℕ} {L : Line Name} (h : L.isGiven = false) :
    L.meaning env f = L.Holds f := by
  cases L <;> first | rfl | simp [isGiven] at h

variable [DecidableEq Name]

theorem step_apply {env f : Name → ℕ} {L : Line Name} {x : Name} {e : ℕ} (h : L.exprVal env f = some (x, e))
    (n : Name) : L.step env f n = if n = x then e else f n := by
  simp only [step, h, Function.update_apply]

/-- a line changes no value but that of the name it defines -/
theorem step_other {env f : Name → ℕ} {L : Line Name} {n : Name} (h : ∀ x, L.defName = some x → x ≠ n) :
    L.step env f n = f n := by
  cases hx : L.exprVal env f with
  | none => simp only [step, hx]
  | some p =>
    obtain ⟨x, e⟩ := p
    rw [step_apply hx, ite_eq_right fun hnx => h x (defName_of_exprVal hx) hnx.symm]

/-- **the value of a newly defined name**: if the line holds (its meaning, with the names valued by f), its defined name gets
the value that its record holds -/
theorem step_of_defines {env f : Name → ℕ} {L : Line Name} {n : Name} {v : ℕ} (hd : L.defines = some (n, v))
    (hm : L.meaning env f) : L.step env f n = v := by
  cases L with
  | given x w =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simpa [step, exprVal, meaning] using hm
  | product x a b w =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simpa [step, exprVal, meaning, Holds] using hm
  | exactDiv x a b w =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [meaning, Holds] at hm
    simp only [step, exprVal, Function.update_self]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm.1) hm.2.symm
  | divRem x a b q r =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [meaning, Holds] at hm
    simp only [step, exprVal, Function.update_self]
    exact (div_mod_of_eq hm.1 hm.2).1
  | remDiv x a b r q =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [meaning, Holds] at hm
    simp only [step, exprVal, Function.update_self]
    exact (div_mod_of_eq hm.1 hm.2).2
  | sum x p more w =>
    simp only [defines, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [meaning, Holds] at hm
    simp only [step, exprVal, Function.update_self]
    rw [hm, Int.toNat_natCast]
  | less x a => simp [defines] at hd
  | greater x a => simp [defines] at hd
  | equal x y => simp [defines] at hd

end Line

end Lines

/-! ## 3. The look-up and the values of the names -/

section Tokens

variable {V : ℕ} {Name : Type} [DecidableEq Name]

section Records

variable (pr : List (Fin V) → Option (Line Name))

theorem look_append (rs : List (Record V)) (r : Record V) (n : Name) :
    look pr (rs ++ [r]) n = (look pr rs n).or (look pr [r] n) := by
  unfold look
  rw [List.findSome?_append]

/-- a name has no record exactly when no record defines it -/
theorem look_eq_none_iff (rs : List (Record V)) (n : Name) :
    look pr rs n = none ↔ ∀ r ∈ rs, ∀ v, defines pr r.line ≠ some (n, v) := by
  unfold look
  rw [List.findSome?_eq_none_iff]
  refine forall₂_congr fun r _ => ?_
  cases hd : defines pr r.line with
  | none => simp
  | some p =>
    obtain ⟨n', v'⟩ := p
    by_cases hn : n' = n
    · subst hn
      constructor
      · intro h
        simp at h
      · intro h
        exact absurd rfl (h v')
    · constructor
      · intro _ v hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        exact hn hv.1
      · intro _
        simp [hn]

theorem look_singleton_eq_some {r : Record V} {n : Name} {v : ℕ} (h : look pr [r] n = some v) :
    defines pr r.line = some (n, v) := by
  unfold look at h
  rw [List.findSome?_cons, List.findSome?_nil] at h
  cases hd : defines pr r.line with
  | none => simp [hd] at h
  | some p =>
    obtain ⟨n', v'⟩ := p
    rw [hd] at h
    by_cases hn : n' = n
    · subst hn
      simp at h
      rw [h]
    · simp [hn] at h

theorem den_append_some {rs : List (Record V)} {r : Record V} {L : Line Name} (env : Name → ℕ)
    (h : pr r.line = some L) : den pr (rs ++ [r]) env = L.step env (den pr rs env) := by
  simp only [den, List.foldl_append, List.foldl_cons, List.foldl_nil, h]

theorem den_append_none {rs : List (Record V)} {r : Record V} (env : Name → ℕ) (h : pr r.line = none) :
    den pr (rs ++ [r]) env = den pr rs env := by
  simp only [den, List.foldl_append, List.foldl_cons, List.foldl_nil, h]

/-- **Every value is a function of the givens** (FORMAT.md section 7): two environments that agree on the names of the given
lines among the records give every name the same value -/
theorem den_congr_env {env env' : Name → ℕ} : ∀ {rs : List (Record V)},
    (∀ r ∈ rs, ∀ x v, pr r.line = some (.given x v) → env x = env' x) → den pr rs env = den pr rs env' := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton rs r ih =>
    intro h
    have ih' := ih fun r' hr' => h r' (List.mem_append_left _ hr')
    cases hp : pr r.line with
    | none => rw [den_append_none pr env hp, den_append_none pr env' hp, ih']
    | some L =>
      rw [den_append_some pr env hp, den_append_some pr env' hp, ih']
      cases L
      case given x v =>
        have hx := h r (List.mem_append_right _ (by simp)) x v hp
        simp only [Line.step, Line.exprVal, hx]
      all_goals rfl

end Records

variable (pl pr : List (Fin V) → Option (Line Name))

/-- the look-up of the rule system `system2 pl pr` is `look pr` -/
theorem lookup_eq (rs : List (Record V)) (n : Name) : (system2 pl pr).lookup rs n = look pr rs n := by
  unfold RuleSystem.lookup look
  congr 1
  funext r
  have e : (system2 pl pr).defines r.line = defines pr r.line := rfl
  rw [e]
  cases defines pr r.line with
  | none => rfl
  | some p =>
    obtain ⟨n', v⟩ := p
    rfl

variable {pl pr}

/-- **The values of the names are the recorded values.**  If the checker made the records rs and every record holds in env,
then every name with a record stands, in env and in the context of rs, for the value its record holds. -/
theorem den_eq_of_look (hcp : Compat pl pr) {env : Name → ℕ} : ∀ {rs : List (Record V)}, (system2 pl pr).Made rs →
    (system2 pl pr).AllHold rs env → ∀ {n : Name} {v : ℕ}, look pr rs n = some v → den pr rs env n = v := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro _ _ n v h
    simp [look] at h
  | append_singleton rs r ih =>
    intro hm ha n v hl
    obtain ⟨hm1, hm2⟩ := made_snoc_iff.1 hm
    obtain ⟨ha1, ha2⟩ := allHold_snoc_iff.1 ha
    have hne : check pl pr rs r.line ≠ .no := by
      change check pl pr rs r.line = r.kind.verdict at hm2
      rw [hm2]
      cases r.kind <;> decide
    cases hp : pl r.line with
    | none => exact absurd (by simp [check, hp]) hne
    | some L =>
      have hq : pr r.line = some L := hcp _ _ hp
      have hc : Line.check (look pr rs) L ≠ .no := by simpa [check, hp] using hne
      have hfr : Line.Fresh (look pr rs) L := (Line.cond_of_check_ne_no hc).2.1
      rw [den_append_some pr env hq]
      rw [look_append] at hl
      cases hlr : look pr rs n with
      | none =>
        rw [hlr, Option.none_or] at hl
        have hd : L.defines = some (n, v) := by
          have h1 := look_singleton_eq_some pr hl
          simpa [defines, hq] using h1
        have hmean : L.meaning env (den pr rs env) := by
          have h1 : meaning pl pr rs r.line env := ha2
          simpa [meaning, hp] using h1
        exact Line.step_of_defines hd hmean
      | some v' =>
        rw [hlr, Option.some_or] at hl
        cases hl
        rw [Line.step_other]
        · exact ih hm1 ha1 hlr
        · intro x hx hxn
          subst hxn
          simp [Line.Fresh, hx, hlr] at hfr

/-! ## 4. The obligations -/

/-- **Soundness of System 1** (RuleSystem.Sound): if the checker made the records, says YES on a line, and every record holds
in env, then the line holds in env, each name standing for its value in the context of the records. -/
theorem sound2 (hcp : Compat pl pr) : (system2 pl pr).Sound := by
  intro rs l env hm hc ha
  change check pl pr rs l = .yes at hc
  change meaning pl pr rs l env
  cases hp : pl l with
  | none => simp [check, hp] at hc
  | some L =>
    have hc' : Line.check (look pr rs) L = .yes := by simpa [check, hp] using hc
    have hcond := Line.cond_of_check_ne_no (show Line.check (look pr rs) L ≠ .no by rw [hc']; decide)
    simp only [meaning, hp]
    rw [Line.meaning_eq_holds (Line.isGiven_false_of_check_eq_yes hc')]
    refine (L.holds_congr fun n hn => ?_).1 hcond.2.2.2
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hcond.2.2.1 n hn)
    rw [Line.valOf, hv, Option.getD_some, den_eq_of_look hcp hm ha hv]

/-- **System 1 is sound, given the givens**: if the checker made the records and approves a line, the line holds in every
environment in which the givens are as written (the meaning of every GIVEN record holds); by `RuleSystem.holds_of_made` -/
theorem holds_of_givens2 (hcp : Compat pl pr) {rs : List (Record V)} {l : List (Fin V)} {env : Name → ℕ}
    (hm : (system2 pl pr).Made rs) (hc : (system2 pl pr).check rs l = .yes) (hg : (system2 pl pr).GivensHold rs env) :
    (system2 pl pr).meaning rs l env :=
  sound2 hcp rs l env hm hc (RuleSystem.holds_of_made (sound2 hcp) hm env hg)

/-- **A name is defined at most once** (RuleSystem.DefinesOnce): a line that defines a name with a record gets NO -/
theorem definesOnce2 (hcp : Compat pl pr) : (system2 pl pr).DefinesOnce := by
  intro rs l n v hc hd r hr v' hdr
  change check pl pr rs l ≠ .no at hc
  change defines pr l = some (n, v) at hd
  change defines pr r.line = some (n, v') at hdr
  cases hp : pl l with
  | none => simp [check, hp] at hc
  | some L =>
    have hq : pr l = some L := hcp _ _ hp
    have hc' : Line.check (look pr rs) L ≠ .no := by simpa [check, hp] using hc
    have hd' : L.defines = some (n, v) := by simpa [defines, hq] using hd
    have hfr := (Line.cond_of_check_ne_no hc').2.1
    have hnone : look pr rs n = none := by
      simpa [Line.Fresh, Line.defName_of_defines hd'] using hfr
    exact (look_eq_none_iff pr rs n).1 hnone r hr v' hdr

variable (pl pr) in
/-- **The checker reads the records by name only** (RuleSystem.ByName), for any two parses -/
theorem byName2 : (system2 pl pr).ByName := by
  intro rs rs' l h
  change check pl pr rs l = check pl pr rs' l
  cases hp : pl l with
  | none => simp [check, hp]
  | some L =>
    simp only [check, hp]
    apply Line.check_congr
    intro n hn
    have hu : n ∈ (system2 pl pr).uses l := by
      change n ∈ uses pl l
      simp [uses, hp, hn]
    simpa only [lookup_eq] using h n hu

/-! ### With one parse -/

variable (parse : List (Fin V) → Option (Line Name))

omit [DecidableEq Name] in
/-- one parse for both: the condition `Compat` holds -/
theorem compat_self : Compat parse parse := fun _ _ h => h

/-- **Soundness of System 1** for one parse -/
theorem sound : (system1 parse).Sound := sound2 (compat_self parse)

/-- **A name is defined at most once**, for one parse -/
theorem definesOnce : (system1 parse).DefinesOnce := definesOnce2 (compat_self parse)

/-- **The checker reads the records by name only**, for one parse -/
theorem byName : (system1 parse).ByName := byName2 parse parse

/-- **System 1 is sound, given the givens**, for one parse -/
theorem holds_of_givens {rs : List (Record V)} {l : List (Fin V)} {env : Name → ℕ} (hm : (system1 parse).Made rs)
    (hc : (system1 parse).check rs l = .yes) (hg : (system1 parse).GivensHold rs env) :
    (system1 parse).meaning rs l env :=
  holds_of_givens2 (compat_self parse) hm hc hg

end Tokens

/-! ## 5. What the specification of the token-level part gives -/

namespace Alphabet

variable {V : ℕ} {Name : Type} {A : Alphabet V Name}

/-- at most one parser meets the specification -/
theorem ParseSpec.unique {p₁ p₂ : List (Fin V) → Option (Line Name)} (h₁ : A.ParseSpec p₁) (h₂ : A.ParseSpec p₂) :
    p₁ = p₂ := by
  funext l
  cases hq : p₂ l with
  | none =>
    cases hp : p₁ l with
    | none => rfl
    | some L =>
      have h3 := (h₂ l L).2 ((h₁ l L).1 hp)
      rw [hq] at h3
      cases h3
  | some L => exact (h₁ l L).2 ((h₂ l L).1 hq)

variable [DecidableEq Name]

/-- under the specification, a break token followed by a written line of at most 31 tokens gets the checker's verdict on the
parsed line -/
theorem ParseSpec.check_eq {parse : List (Fin V) → Option (Line Name)} (hs : A.ParseSpec parse)
    (rs : List (Record V)) {b : Fin V} (hb : b ∈ A.breaks) {L : Line Name} (hlen : (A.render L).length ≤ 31) :
    check parse parse rs (b :: A.render L) = Line.check (look parse rs) L := by
  have hp : parse (b :: A.render L) = some L := (hs _ L).2 ⟨b, hb, rfl, hlen⟩
  simp [check, hp]

/-- under the specification, every other token line gets NO -/
theorem ParseSpec.check_eq_no {parse : List (Fin V) → Option (Line Name)} (hs : A.ParseSpec parse)
    (rs : List (Record V)) {l : List (Fin V)}
    (hl : ¬ ∃ b ∈ A.breaks, ∃ L : Line Name, l = b :: A.render L ∧ (A.render L).length ≤ 31) :
    check parse parse rs l = .no := by
  cases hp : parse l with
  | none => simp [check, hp]
  | some L =>
    obtain ⟨b, hb, h1, h2⟩ := (hs l L).1 hp
    exact absurd ⟨b, hb, L, h1, h2⟩ hl

end Alphabet

end System1
end TM

#print axioms TM.System1.sound2
#print axioms TM.System1.definesOnce2
#print axioms TM.System1.byName2
#print axioms TM.System1.holds_of_givens2
#print axioms TM.System1.sound
#print axioms TM.System1.definesOnce
#print axioms TM.System1.byName
#print axioms TM.System1.den_eq_of_look
#print axioms TM.System1.den_congr_env
#print axioms TM.System1.Alphabet.ParseSpec.unique
#print axioms TM.System1.Alphabet.ParseSpec.check_eq
#print axioms TM.System1.Alphabet.ParseSpec.check_eq_no
