/-
TM.Look.P11SemPf: the proof of `RecSem` (TM.Look.P11Sem).  The records that the network writes at the YES and GIVEN positions
behind a MARK (`recAt`) are the rule system's records (`recordAt`) seen through the parse: a record that the checker made has a
line the interface holds, so the parse the interface keeps (`okParse`) is the whole parse there, and `recAt` gives what the rule
system's `defines` gives on the record's line.  Two records that define the same name contradict `DefinesOnce` (the later one
has a verdict other than NO), so a name has at most one record, and the look-up finds exactly it.
-/
import TM.Look.P11Sem

set_option maxRecDepth 100000

open NetSem NetSem2 TM.System1

namespace TM.Look

namespace RS

/-- the verdict of a record's kind is never NO -/
theorem kind_verdict_ne_no (k : Kind) : k.verdict ≠ .no := by
  cases k <;> simp [Kind.verdict]

/-- a record before position p is the record of some position before p -/
theorem mem_recordsBefore {T : ℕ} (ts : Fin T → Fin Vq) (r : Record Vq) (p : ℕ) :
    r ∈ recordsBefore q4 ts p ↔ ∃ q : Fin T, q.val < p ∧ recordAt q4 ts q = some r := by
  induction p with
  | zero => simp [recordsBefore]
  | succ p ih =>
    simp only [recordsBefore, List.mem_append]
    rw [ih]
    constructor
    · rintro (⟨q, hq, h⟩ | h)
      · exact ⟨q, by omega, h⟩
      · by_cases hp : p < T
        · rw [dif_pos hp] at h
          refine ⟨⟨p, hp⟩, by simp, ?_⟩
          cases hrec : recordAt q4 ts ⟨p, hp⟩ with
          | none => rw [hrec] at h; simp at h
          | some r' =>
            rw [hrec] at h
            simp at h
            rw [h]
        · rw [dif_neg hp] at h
          simp at h
    · rintro ⟨q, hq, h⟩
      rcases Nat.lt_or_ge q.val p with hlt | hge
      · exact Or.inl ⟨q, hlt, h⟩
      · right
        have hqp : q.val = p := by omega
        have hp : p < T := hqp ▸ q.isLt
        rw [dif_pos hp]
        have hq' : (⟨p, hp⟩ : Fin T) = q := Fin.ext hqp.symm
        rw [hq', h]
        simp

/-- the checker made the record of position j from the records before j -/
theorem check_at {Env : Type} {R : RuleSystem Vq Nm ℕ Env} {T : ℕ} {ts : Fin T → Fin Vq}
    (hmade : R.Made (recordsBefore q4 ts T)) (j : Fin T) {r : Record Vq} (hr : recordAt q4 ts j = some r) :
    R.check (recordsBefore q4 ts j.val) r.line = r.kind.verdict := by
  have hnext : recordsBefore q4 ts (j.val + 1) = recordsBefore q4 ts j.val ++ [r] := by
    simp only [recordsBefore, j.isLt, dite_true]
    rw [show (⟨j.val, j.isLt⟩ : Fin T) = j from rfl, hr]
    rfl
  obtain ⟨tl, htl⟩ := recordsBefore_prefix ts (show j.val + 1 ≤ T from j.isLt)
  rw [hnext] at htl
  have hlen : (recordsBefore q4 ts j.val).length < (recordsBefore q4 ts T).length := by
    rw [← htl]; simp
  have hget : (recordsBefore q4 ts T)[(recordsBefore q4 ts j.val).length]'hlen = r := by
    simp only [← htl, List.append_assoc, List.singleton_append]
    simp
  have htake : (recordsBefore q4 ts T).take (recordsBefore q4 ts j.val).length = recordsBefore q4 ts j.val := by
    rw [← htl]; simp
  have hm2 := hmade (recordsBefore q4 ts j.val).length hlen
  rw [hget, htake] at hm2
  exact hm2

/-- a prefix of a list of records that the checker made was made by the checker -/
theorem made_prefix {Env : Type} {R : RuleSystem Vq Nm ℕ Env} {l rs : List (Record Vq)} (hm : R.Made rs) (hp : l <+: rs) :
    R.Made l := by
  obtain ⟨t, rfl⟩ := hp
  intro i hi
  have h := hm i (by rw [List.length_append]; omega)
  rw [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at h
  exact h

/-- in a list of records that the checker made, at most one record defines a given name -/
theorem once_idx {Env : Type} {R : RuleSystem Vq Nm ℕ Env} {rs : List (Record Vq)} (hm : R.Made rs)
    (honce : R.DefinesOnce) {n : Nm} {v v' : ℕ} {i j : ℕ} (hi : i < rs.length) (hj : j < rs.length)
    (h1 : R.defines rs[i].line = some (n, v)) (h2 : R.defines rs[j].line = some (n, v')) : i = j := by
  have key : ∀ (a b : ℕ) (ha : a < rs.length) (hb : b < rs.length) (va vb : ℕ), a < b →
      R.defines rs[a].line = some (n, va) → R.defines rs[b].line = some (n, vb) → False := by
    intro a b ha hb va vb hab da db
    have hc : R.check (rs.take b) rs[b].line ≠ .no := by
      rw [hm b hb]; exact kind_verdict_ne_no _
    have hlt : a < (rs.take b).length := by rw [List.length_take]; exact lt_min hab ha
    have hmem : rs[a] ∈ rs.take b := by
      have h := List.getElem_mem hlt
      rwa [List.getElem_take] at h
    exact honce (rs.take b) rs[b].line n vb hc db rs[a] hmem va da
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key i j hi hj v v' h h1 h2).elim
  · exact h
  · exact (key j i hj hi v' v h h2 h1).elim

/-- the look-up on a list whose head defines the name n gives the head's value -/
theorem lookup_cons_def {Env : Type} (R : RuleSystem Vq Nm ℕ Env) {r : Record Vq} {n : Nm} {v : ℕ}
    (rs : List (Record Vq)) (h : R.defines r.line = some (n, v)) : R.lookup (r :: rs) n = some v := by
  simp [RuleSystem.lookup, List.findSome?, h]

/-- the look-up on a list whose head does not define the name n is the look-up on the rest -/
theorem lookup_cons_not {Env : Type} (R : RuleSystem Vq Nm ℕ Env) {r : Record Vq} {n : Nm} (rs : List (Record Vq))
    (h : ∀ v, R.defines r.line ≠ some (n, v)) : R.lookup (r :: rs) n = R.lookup rs n := by
  simp only [RuleSystem.lookup, List.findSome?]
  cases hd : R.defines r.line with
  | none => simp
  | some p =>
    obtain ⟨n', v'⟩ := p
    have hn : n' ≠ n := fun e => h v' (by rw [hd, e])
    simp [hn]

/-- the look-up finds a record that defines n with the value v, if every record that defines n gives it v -/
theorem lookup_of_uniq {Env : Type} (R : RuleSystem Vq Nm ℕ Env) {n : Nm} {v : ℕ} {r : Record Vq}
    (hr : R.defines r.line = some (n, v)) :
    ∀ rs : List (Record Vq), r ∈ rs → (∀ x ∈ rs, ∀ v', R.defines x.line = some (n, v') → v' = v) →
      R.lookup rs n = some v := by
  intro rs
  induction rs with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro hmem hu
    by_cases hx : ∃ v', R.defines x.line = some (n, v')
    · obtain ⟨v', hv'⟩ := hx
      have hvv : v' = v := hu x (by simp) v' hv'
      rw [hvv] at hv'
      exact lookup_cons_def R xs hv'
    · push_neg at hx
      rw [lookup_cons_not R xs hx]
      apply ih
      · rcases List.mem_cons.mp hmem with h | h
        · rw [h] at hr
          exact absurd hr (hx v)
        · exact h
      · intro y hy v' hv'
        exact hu y (List.mem_cons_of_mem _ hy) v' hv'

/-- what the look-up finds is the value of a record that defines n -/
theorem mem_of_lookup {Env : Type} (R : RuleSystem Vq Nm ℕ Env) {n : Nm} {v : ℕ} :
    ∀ rs : List (Record Vq), R.lookup rs n = some v → ∃ r ∈ rs, R.defines r.line = some (n, v) := by
  intro rs
  induction rs with
  | nil => intro h; simp [RuleSystem.lookup] at h
  | cons x xs ih =>
    intro h
    by_cases hx : ∃ v', R.defines x.line = some (n, v')
    · obtain ⟨v', hv'⟩ := hx
      rw [lookup_cons_def R xs hv'] at h
      obtain rfl : v' = v := Option.some.inj h
      exact ⟨x, by simp, hv'⟩
    · push_neg at hx
      rw [lookup_cons_not R xs hx] at h
      obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, by simp [hr], hd⟩

/-- on a line with a verdict other than NO, the rule system's `defines` is the interface's parse, through `lineDefines` -/
theorem defines_eq {Env : Type} {parse : List (Fin Vq) → Option (Line Nm)} {R : RuleSystem Vq Nm ℕ Env}
    (hdef : ∀ l, R.defines l = (parse l).bind lineDefines)
    (hchk : ∀ rs l, R.check rs l ≠ .no → (okParse parse l).isSome)
    {rs : List (Record Vq)} {l : List (Fin Vq)} (hne : R.check rs l ≠ .no) :
    R.defines l = (okParse parse l).bind lineDefines := by
  have hs := hchk rs l hne
  rw [hdef l]
  unfold okParse at hs ⊢
  cases hp : parse l with
  | none => rw [hp] at hs; simp at hs
  | some L =>
    rw [hp] at hs
    by_cases hl : lineOk L = true
    · simp [Option.filter, hl]
    · simp [Option.filter, hl] at hs

/-- the network's record at a position with a rule-system record is read from that record's line -/
theorem recAt_of_rec (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (q : Fin T)
    {r : Record Vq} (hr : recordAt q4 ts q = some r) : recAt parse ts q = (okParse parse r.line).bind lineDefines := by
  unfold recordAt at hr
  unfold recAt
  split_ifs at hr ⊢
  all_goals (cases hr; try rfl)

/-- a YES or GIVEN position with a network record has a rule-system record -/
theorem rec_of_recAt (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (q : Fin T)
    (hq : ts q = q4.YES ∨ ts q = q4.GIVEN) {x : Nm × ℕ} (h : recAt parse ts q = some x) :
    ∃ r, recordAt q4 ts q = some r := by
  by_cases h0 : 0 < q.val
  · by_cases hm : ts ⟨q.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩ = q4.MARK
    · rcases hq with hy | hg
      · exact ⟨⟨.yes, lineAt q4 ts (q.val - 1)⟩, by simp [recordAt, h0, hm, hy]⟩
      · have hgy : q4.GIVEN ≠ q4.YES := by decide
        exact ⟨⟨.given, lineAt q4 ts (q.val - 1)⟩, by simp [recordAt, h0, hm, hg, hgy]⟩
    · simp [recAt, h0, hm] at h
  · simp [recAt, h0] at h

/-- a position with a rule-system record holds YES or GIVEN -/
theorem tok_of_rec {T : ℕ} (ts : Fin T → Fin Vq) (q : Fin T) {r : Record Vq} (hr : recordAt q4 ts q = some r) :
    ts q = q4.YES ∨ ts q = q4.GIVEN := by
  by_contra hne
  push_neg at hne
  unfold recordAt at hr
  simp [hne.1, hne.2] at hr

end RS

open RS in
/-- **RecSem holds**: under the hypotheses of (L) on the rule system and the text, a name has at most one network record among
the YES and GIVEN positions, and the look-up of a name on the records before p is the value of its network record before p -/
theorem recSem : RecSem := by
  intro Env parse R hdef hchk honce T ts hmade n
  have hdefs : ∀ (q : Fin T) (r : Record Vq), recordAt q4 ts q = some r → R.defines r.line = recAt parse ts q := by
    intro q r hr
    rw [recAt_of_rec parse ts q hr]
    apply defines_eq hdef hchk (rs := recordsBefore q4 ts q.val)
    rw [check_at hmade q hr]
    exact kind_verdict_ne_no _
  refine ⟨?_, ?_⟩
  · intro q q' hq hq' v v' h1 h2
    obtain ⟨r, hr⟩ := rec_of_recAt parse ts q hq h1
    obtain ⟨r', hr'⟩ := rec_of_recAt parse ts q' hq' h2
    have d1 : R.defines r.line = some (n, v) := (hdefs q r hr).trans h1
    have d2 : R.defines r'.line = some (n, v') := (hdefs q' r' hr').trans h2
    have key : ∀ (a b : Fin T) (ra rb : Record Vq) (va vb : ℕ), a.val < b.val → recordAt q4 ts a = some ra →
        recordAt q4 ts b = some rb → R.defines ra.line = some (n, va) → R.defines rb.line = some (n, vb) → False := by
      intro a b ra rb va vb hab ha hb da db
      have hc : R.check (recordsBefore q4 ts b.val) rb.line ≠ .no := by
        rw [check_at hmade b hb]; exact kind_verdict_ne_no _
      have hmem : ra ∈ recordsBefore q4 ts b.val := (mem_recordsBefore ts ra b.val).mpr ⟨a, hab, ha⟩
      exact honce _ _ n vb hc db ra hmem va da
    rcases Nat.lt_trichotomy q.val q'.val with h | h | h
    · exact (key q q' r r' v v' h hr hr' d1 d2).elim
    · exact Fin.ext h
    · exact (key q' q r' r v' v h hr' hr d2 d1).elim
  · intro p v
    constructor
    · intro h
      obtain ⟨r, hr, hd⟩ := mem_of_lookup R _ h
      obtain ⟨q, hqp, hq⟩ := (mem_recordsBefore ts r p.val).mp hr
      exact ⟨q, hqp, tok_of_rec ts q hq, (hdefs q r hq).symm.trans hd⟩
    · rintro ⟨q, hqp, hq, h⟩
      obtain ⟨r, hr⟩ := rec_of_recAt parse ts q hq h
      have d : R.defines r.line = some (n, v) := (hdefs q r hr).trans h
      have hmem : r ∈ recordsBefore q4 ts p.val := (mem_recordsBefore ts r p.val).mpr ⟨q, hqp, hr⟩
      have hmp : R.Made (recordsBefore q4 ts p.val) := made_prefix hmade (recordsBefore_prefix ts p.isLt.le)
      apply lookup_of_uniq R d _ hmem
      intro x hx v' hv'
      obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨j, hj, hrj⟩ := List.mem_iff_getElem.mp hmem
      have h1' : R.defines (recordsBefore q4 ts p.val)[i].line = some (n, v') := by rw [hxi]; exact hv'
      have h2' : R.defines (recordsBefore q4 ts p.val)[j].line = some (n, v) := by rw [hrj]; exact d
      have hij := once_idx hmp honce hi hj h1' h2'
      subst hij
      have hxr : x = r := hxi.symm.trans hrj
      rw [hxr, d] at hv'
      simp at hv'
      exact hv'.symm

end TM.Look
