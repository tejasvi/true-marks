/-
TM.Parse.Sem.Alpha: the line alphabet of the true-marks file on Qwen3-4B (`qAlpha`, from TM.Q4Data) and a token-level parser
that meets System 1's specification (`parseQ`, `parseQ_spec : qAlpha.ParseSpec parseQ`) (lemma P, part P5).

* `qAlpha`: name n is the pair n of Q4.nameIds (plain form, spaced form); the lone space, the digits, the ten signs and the
  nine breaks are the tokens of Q4.spaceId, Q4.digitIds, Q4.signIds and Q4.breakIds.
* What the parse layers see of a line written in these tokens: `symLine L` (the symbols of TM.Parse.Sem.Sym), with
  `render_sym : (qAlpha.render L).map (tokSym ∘ val) = symLine L`.
* A decoder on symbols (`decL`) reads every written line back: `decL_symLine : decL (symLine L) = some L`.  So `render` is
  one to one, and `parseQ` (the break in front, at most 31 tokens, the decoded line written back to the same tokens) meets
  the specification.
-/
import TM.Parse.Sem.Tok
import TM.Parse.Sem.Lex1
import TM.Interface

namespace TM.Parse.Sem

open TM TM.System1

/-! ## The alphabet -/

theorem nameIds_lt : ∀ n < 474, (Q4.nameIds.getD n (0, 0)).1 < Vq ∧ (Q4.nameIds.getD n (0, 0)).2 < Vq := by
  decide +kernel

theorem digitIds_lt : ∀ d < 10, Q4.digitIds.getD d 0 < Vq := by decide

/-- **the line alphabet of the true-marks file** -/
def qAlpha : Alphabet Vq Nm where
  plain n := ⟨(Q4.nameIds.getD n.val (0, 0)).1, (nameIds_lt n.val n.isLt).1⟩
  spaced n := ⟨(Q4.nameIds.getD n.val (0, 0)).2, (nameIds_lt n.val n.isLt).2⟩
  space := ⟨220, by decide⟩
  digit d := ⟨Q4.digitIds.getD d.val 0, digitIds_lt d.val d.isLt⟩
  eqSign := ⟨284, by decide⟩
  plusSign := ⟨488, by decide⟩
  minusSign := ⟨481, by decide⟩
  timesSign := ⟨353, by decide⟩
  divSign := ⟨608, by decide⟩
  quotSign := ⟨442, by decide⟩
  remSign := ⟨1018, by decide⟩
  ltSign := ⟨366, by decide⟩
  gtSign := ⟨861, by decide⟩
  comma := ⟨11, by decide⟩
  breaks := [⟨198, by decide⟩, ⟨271, by decide⟩, ⟨715, by decide⟩, ⟨2303, by decide⟩, ⟨18611, by decide⟩,
    ⟨510, by decide⟩, ⟨1447, by decide⟩, ⟨624, by decide⟩, ⟨382, by decide⟩]

/-- the tokens of the space, the signs and the breaks are those of TM.Q4Data -/
theorem qAlpha_space : qAlpha.space.val = Q4.spaceId := rfl
theorem qAlpha_signs : [qAlpha.eqSign.val, qAlpha.plusSign.val, qAlpha.minusSign.val, qAlpha.timesSign.val,
    qAlpha.divSign.val, qAlpha.quotSign.val, qAlpha.remSign.val, qAlpha.ltSign.val, qAlpha.gtSign.val, qAlpha.comma.val] =
    Q4.signIds := by decide
theorem qAlpha_breaks : qAlpha.breaks.map (·.val) = Q4.breakIds := by decide

/-! ## The symbols of the alphabet's tokens -/

/-- the plain id of name n and its spaced id -/
def plainId (n : ℕ) : ℕ := (Q4.nameIds.getD n (0, 0)).1
def spacedId (n : ℕ) : ℕ := (Q4.nameIds.getD n (0, 0)).2

theorem plain_idx : ∀ n < 474, idxIn (Q4.nameIds.map Prod.fst) (plainId n) = some n := by decide +kernel
theorem plain_dig : ∀ n < 474, idxIn Q4.digitIds (plainId n) = none := by decide +kernel
theorem plain_sp : ∀ n < 474, plainId n ≠ Q4.spaceId := by decide +kernel
theorem plain_sg : ∀ n < 474, idxIn Q4.signIds (plainId n) = none := by decide +kernel
theorem plain_br : ∀ n < 474, plainId n ∉ Q4.breakIds := by decide +kernel
theorem spaced_idx : ∀ n < 474, idxIn (Q4.nameIds.map Prod.snd) (spacedId n) = some n := by decide +kernel
theorem spaced_pl : ∀ n < 474, idxIn (Q4.nameIds.map Prod.fst) (spacedId n) = none := by decide +kernel
theorem spaced_dig : ∀ n < 474, idxIn Q4.digitIds (spacedId n) = none := by decide +kernel
theorem spaced_sp : ∀ n < 474, spacedId n ≠ Q4.spaceId := by decide +kernel
theorem spaced_sg : ∀ n < 474, idxIn Q4.signIds (spacedId n) = none := by decide +kernel
theorem spaced_br : ∀ n < 474, spacedId n ∉ Q4.breakIds := by decide +kernel

theorem tokSym_plain (n : Fin 474) : tokSym (qAlpha.plain n).val = .pn n := by
  show tokSym (plainId n.val) = .pn n
  simp [tokSym, plain_dig n.val n.isLt, plain_sp n.val n.isLt, plain_sg n.val n.isLt, plain_br n.val n.isLt,
    plain_idx n.val n.isLt]

theorem tokSym_spaced (n : Fin 474) : tokSym (qAlpha.spaced n).val = .sn n := by
  show tokSym (spacedId n.val) = .sn n
  simp [tokSym, spaced_dig n.val n.isLt, spaced_sp n.val n.isLt, spaced_sg n.val n.isLt, spaced_br n.val n.isLt,
    spaced_pl n.val n.isLt, spaced_idx n.val n.isLt]
theorem tokSym_digit : ∀ d : Fin 10, tokSym (qAlpha.digit d).val = .dig d := by decide +kernel
theorem tokSym_space : tokSym qAlpha.space.val = .sp := by decide +kernel
theorem tokSym_eq : tokSym qAlpha.eqSign.val = .eq := by decide +kernel
theorem tokSym_pl : tokSym qAlpha.plusSign.val = .pl := by decide +kernel
theorem tokSym_mi : tokSym qAlpha.minusSign.val = .mi := by decide +kernel
theorem tokSym_ti : tokSym qAlpha.timesSign.val = .ti := by decide +kernel
theorem tokSym_dv : tokSym qAlpha.divSign.val = .dv := by decide +kernel
theorem tokSym_fd : tokSym qAlpha.quotSign.val = .fd := by decide +kernel
theorem tokSym_mo : tokSym qAlpha.remSign.val = .mo := by decide +kernel
theorem tokSym_lt : tokSym qAlpha.ltSign.val = .lt := by decide +kernel
theorem tokSym_gt : tokSym qAlpha.gtSign.val = .gt := by decide +kernel
theorem tokSym_cm : tokSym qAlpha.comma.val = .cm := by decide +kernel

theorem signSym_ne_br (i : ℕ) : signSym i ≠ .br := by
  unfold signSym; split <;> simp

/-- a token that is not one of the nine breaks does not have the symbol of a break -/
theorem tokSym_ne_br (t : ℕ) (hn : t ∉ Q4.breakIds) : tokSym t ≠ .br := by
  unfold tokSym
  split
  · split <;> simp
  · split
    · simp
    · split
      · exact signSym_ne_br _
      · try rw [if_neg hn]
        split
        · split <;> simp
        · split
          · split <;> simp
          · simp

theorem tokSym_of_break : ∀ t ∈ Q4.breakIds, tokSym t = .br := by decide +kernel

theorem tokSym_breaks (b : Fin Vq) (hb : b ∈ qAlpha.breaks) : tokSym b.val = .br :=
  tokSym_of_break b.val (by rw [← qAlpha_breaks]; exact List.mem_map_of_mem hb)

/-- a token has the symbol of a break exactly when it is one of the nine break tokens -/
theorem tokSym_br_iff (t : ℕ) : tokSym t = .br ↔ t ∈ Q4.breakIds :=
  ⟨fun h => by by_contra hn; exact tokSym_ne_br t hn h, tokSym_of_break t⟩

/-! ## Lines as symbols -/

/-- an operand as symbols -/
def opSym : Operand Nm → List Sym
  | .name n => [.sn n]
  | .num k => valS k

/-- the symbol of the sign of a sum's later part -/
def signS : Sign → Sym
  | .plus => .pl
  | .minus => .mi

/-- **a line as the parse layers see it** -/
def symLine : Line Nm → List Sym
  | .given x v => [.pn x, .eq] ++ valS v
  | .product x a b v => [.pn x, .eq] ++ opSym a ++ [.ti] ++ opSym b ++ [.eq] ++ valS v
  | .exactDiv x a b v => [.pn x, .eq] ++ opSym a ++ [.dv] ++ opSym b ++ [.eq] ++ valS v
  | .divRem x a b q r => [.pn x, .eq] ++ opSym a ++ [.fd] ++ opSym b ++ [.eq] ++ valS q ++ [.cm] ++ valS r
  | .remDiv x a b r q => [.pn x, .eq] ++ opSym a ++ [.mo] ++ opSym b ++ [.eq] ++ valS r ++ [.cm] ++ valS q
  | .sum x p more v => [.pn x, .eq] ++ opSym p ++ (more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ [.eq] ++ valS v
  | .less x a => [.pn x, .lt] ++ opSym a
  | .greater x a => [.pn x, .gt] ++ opSym a
  | .equal x y => [.pn x, .eq, .sn y]

/-- the symbols of a list of tokens -/
def symsOf (l : List (Fin Vq)) : List Sym := l.map fun t => tokSym t.val

theorem symsOf_append (l l' : List (Fin Vq)) : symsOf (l ++ l') = symsOf l ++ symsOf l' := List.map_append

theorem symsOf_cons (t : Fin Vq) (l : List (Fin Vq)) : symsOf (t :: l) = tokSym t.val :: symsOf l := rfl

theorem symsOf_value (v : ℕ) : symsOf (qAlpha.value v) = valS v := by
  unfold symsOf Alphabet.value valS decS
  rw [List.map_cons, List.map_map, tokSym_space]
  congr 1
  apply List.map_congr_left
  intro d _
  exact tokSym_digit d

theorem symsOf_operand (a : Operand Nm) : symsOf (qAlpha.operand a) = opSym a := by
  cases a with
  | name n =>
    show [tokSym (qAlpha.spaced n).val] = [Sym.sn n]
    rw [tokSym_spaced]
  | num k => exact symsOf_value k

theorem tokSym_sign (s : Sign) : tokSym (qAlpha.sign s).val = signS s := by
  cases s
  · exact tokSym_pl
  · exact tokSym_mi

theorem symsOf_more (more : List (Sign × Operand Nm)) :
    symsOf (more.flatMap fun sq => qAlpha.sign sq.1 :: qAlpha.operand sq.2) =
      more.flatMap fun sq => signS sq.1 :: opSym sq.2 := by
  induction more with
  | nil => rfl
  | cons sq more ih =>
    rw [List.flatMap_cons, List.flatMap_cons, symsOf_append, ih, symsOf_cons, tokSym_sign, symsOf_operand]

/-- **what the parse layers see of a written line** -/
theorem render_sym (L : Line Nm) : symsOf (qAlpha.render L) = symLine L := by
  cases L <;>
    simp only [Alphabet.render, symLine, symsOf_append, symsOf_cons, symsOf_value, symsOf_operand, symsOf_more,
      tokSym_plain, tokSym_spaced, tokSym_eq, tokSym_ti, tokSym_dv, tokSym_fd, tokSym_mo, tokSym_lt, tokSym_gt, tokSym_cm] <;>
    rfl

/-! ## Reading a line back from its symbols -/

/-- the digits at the head of a list of symbols, and the rest -/
def digRun : List Sym → List (Fin 10) × List Sym
  | [] => ([], [])
  | s :: r => match s with
    | .dig d => (d :: (digRun r).1, (digRun r).2)
    | _ => ([], s :: r)

/-- the value of decimal digits, the first digit first -/
def ofDec (l : List (Fin 10)) : ℕ := l.foldl (fun a d => 10 * a + d.val) 0

/-- a VALUE at the head: the lone space and at least one digit -/
def decVal (r : List Sym) : Option (ℕ × List Sym) :=
  match r with
  | [] => none
  | s :: r' => if s = .sp ∧ (digRun r').1 ≠ [] then some (ofDec (digRun r').1, (digRun r').2) else none

/-- an operand at the head -/
def decOpnd (r : List Sym) : Option (Operand Nm × List Sym) :=
  match r with
  | .sn n :: r' => some (.name n, r')
  | _ => (decVal r).map fun p => (.num p.1, p.2)

/-- the tail ␣= VALUE -/
def decTail1 (r : List Sym) : Option ℕ :=
  match r with
  | [] => none
  | s :: r' => if s = .eq then (decVal r').bind fun p => if p.2 = [] then some p.1 else none else none

/-- the rest ", VALUE" of the tail ␣= VALUE , VALUE -/
def decComma (q : ℕ) (r : List Sym) : Option (ℕ × ℕ) :=
  match r with
  | [] => none
  | c :: r' => if c = .cm then (decVal r').bind fun p => if p.2 = [] then some (q, p.1) else none else none

/-- the tail ␣= VALUE , VALUE -/
def decTail2 (r : List Sym) : Option (ℕ × ℕ) :=
  match r with
  | [] => none
  | s :: r' => if s = .eq then (decVal r').bind fun p => decComma p.1 p.2 else none

/-- the later parts of a sum (at most f of them) -/
def decMore : ℕ → List Sym → Option (List (Sign × Operand Nm) × List Sym)
  | 0, r => some ([], r)
  | _ + 1, [] => some ([], [])
  | f + 1, s :: r =>
    if s = .pl then (decOpnd r).bind fun p => (decMore f p.2).map fun q => ((.plus, p.1) :: q.1, q.2)
    else if s = .mi then (decOpnd r).bind fun p => (decMore f p.2).map fun q => ((.minus, p.1) :: q.1, q.2)
    else some ([], s :: r)

/-- the rest of a line after x ␣= and its first operand a -/
def decAfter (x : Nm) (a : Operand Nm) (r : List Sym) : Option (Line Nm) :=
  match r with
  | [] => match a with
    | .num v => some (.given x v)
    | .name y => some (.equal x y)
  | s :: r2 =>
    if s = .ti then (decOpnd r2).bind fun p => (decTail1 p.2).map fun v => .product x a p.1 v
    else if s = .dv then (decOpnd r2).bind fun p => (decTail1 p.2).map fun v => .exactDiv x a p.1 v
    else if s = .fd then (decOpnd r2).bind fun p => (decTail2 p.2).map fun qr => .divRem x a p.1 qr.1 qr.2
    else if s = .mo then (decOpnd r2).bind fun p => (decTail2 p.2).map fun rq => .remDiv x a p.1 rq.1 rq.2
    else (decMore (s :: r2).length (s :: r2)).bind fun p => (decTail1 p.2).map fun v => .sum x a p.1 v

/-- **the decoder**: a line from its symbols -/
def decL (l : List Sym) : Option (Line Nm) :=
  match l with
  | .pn x :: s :: r =>
    if s = .lt then (decOpnd r).bind fun p => if p.2 = [] then some (.less x p.1) else none
    else if s = .gt then (decOpnd r).bind fun p => if p.2 = [] then some (.greater x p.1) else none
    else if s = .eq then (decOpnd r).bind fun p => decAfter x p.1 p.2
    else none
  | _ => none

/-- a list that does not start with a digit -/
def NoDigHead (r : List Sym) : Prop := ∀ s ∈ r.head?, s.isDig = false

theorem noDigHead_nil : NoDigHead [] := by simp [NoDigHead]

theorem noDigHead_cons {s : Sym} (r : List Sym) (h : s.isDig = false) : NoDigHead (s :: r) := by
  simpa [NoDigHead] using h

theorem digRun_dec (ds : List (Fin 10)) (r : List Sym) (hr : NoDigHead r) : digRun (ds.map Sym.dig ++ r) = (ds, r) := by
  induction ds with
  | nil =>
    cases r with
    | nil => rfl
    | cons s r' =>
      have hs : s.isDig = false := hr s (by simp)
      cases s <;> first | rfl | simp [Sym.isDig] at hs
  | cons d ds ih => simp only [List.map_cons, List.cons_append, digRun, ih]

theorem ofDec_snoc (l : List (Fin 10)) (d : Fin 10) : ofDec (l ++ [d]) = 10 * ofDec l + d.val := by
  simp [ofDec, List.foldl_append]

theorem ofDec_decimal (v : ℕ) : ofDec (Alphabet.decimal v) = v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v < 10
    · have h1 := decimal_single ⟨v, hv⟩
      simp only at h1
      rw [h1]
      simp [ofDec]
    · have h1 : 0 < v / 10 := by omega
      have key := decimal_snoc (v / 10) h1 ⟨v % 10, Nat.mod_lt _ (by norm_num)⟩
      have e : 10 * (v / 10) + (⟨v % 10, Nat.mod_lt _ (by norm_num)⟩ : Fin 10).val = v := by simp only; omega
      rw [e] at key
      rw [key, ofDec_snoc, ih _ (by omega)]
      simp only
      omega

theorem decVal_valS (v : ℕ) (r : List Sym) (hr : NoDigHead r) : decVal (valS v ++ r) = some (v, r) := by
  have e : valS v ++ r = .sp :: ((Alphabet.decimal v).map Sym.dig ++ r) := rfl
  rw [e]
  simp [decVal, digRun_dec _ r hr, decimal_ne_nil v, ofDec_decimal]

theorem decOpnd_opSym (a : Operand Nm) (r : List Sym) (hr : NoDigHead r) : decOpnd (opSym a ++ r) = some (a, r) := by
  cases a with
  | name n => rfl
  | num k =>
    have e : decOpnd (opSym (.num k) ++ r) = (decVal (valS k ++ r)).map fun p => (Operand.num p.1, p.2) := rfl
    rw [e, decVal_valS k r hr]
    rfl

theorem decTail1_eq (v : ℕ) : decTail1 (.eq :: valS v) = some v := by
  have e := decVal_valS v [] noDigHead_nil
  rw [List.append_nil] at e
  simp [decTail1, e]

theorem decTail2_eq (q r : ℕ) : decTail2 ([.eq] ++ valS q ++ [.cm] ++ valS r) = some (q, r) := by
  have e1 : [Sym.eq] ++ valS q ++ [.cm] ++ valS r = .eq :: (valS q ++ .cm :: valS r) := by simp
  have e2 := decVal_valS q (.cm :: valS r) (noDigHead_cons _ rfl)
  have e3 := decVal_valS r [] noDigHead_nil
  rw [List.append_nil] at e3
  rw [e1]
  simp [decTail2, e2, decComma, e3]

theorem noDigHead_more (more : List (Sign × Operand Nm)) (r : List Sym) (hr : NoDigHead r) :
    NoDigHead ((more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ r) := by
  cases more with
  | nil => simpa using hr
  | cons sq _ =>
    rw [List.flatMap_cons, List.cons_append]
    apply noDigHead_cons
    cases sq.1 <;> rfl

theorem signS_plus : signS .plus = .pl := rfl
theorem signS_minus : signS .minus = .mi := rfl

theorem decMore_eq (more : List (Sign × Operand Nm)) (r' : List Sym) (f : ℕ) (hf : more.length ≤ f) :
    decMore f ((more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ .eq :: r') = some (more, .eq :: r') := by
  induction more generalizing f with
  | nil =>
    cases f with
    | zero => rfl
    | succ f => simp [decMore]
  | cons sq more ih =>
    cases f with
    | zero => simp at hf
    | succ f =>
      obtain ⟨s, o⟩ := sq
      have hnd := noDigHead_more more (.eq :: r') (noDigHead_cons _ rfl)
      have hf' : more.length ≤ f := by simp at hf; omega
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc]
      cases s with
      | plus =>
        simp only [decMore, signS_plus, if_true, decOpnd_opSym o _ hnd, Option.bind_some, ih f hf', Option.map_some]
      | minus =>
        simp only [decMore, signS_minus, reduceCtorEq, if_false, if_true, decOpnd_opSym o _ hnd, Option.bind_some,
          ih f hf', Option.map_some]

theorem length_more_le (more : List (Sign × Operand Nm)) (r : List Sym) :
    more.length ≤ ((more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ r).length := by
  induction more with
  | nil => simp
  | cons sq more ih => simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; omega

theorem decAfter_sum (x : Nm) (p : Operand Nm) (more : List (Sign × Operand Nm)) (v : ℕ) :
    decAfter x p ((more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ .eq :: valS v) = some (.sum x p more v) := by
  have hm := decMore_eq more (valS v) _ (length_more_le more (.eq :: valS v))
  cases more with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append] at hm ⊢
    simp only [decAfter, reduceCtorEq, if_false]
    rw [hm]
    simp [decTail1_eq]
  | cons sq more' =>
    obtain ⟨s, o⟩ := sq
    have hl : ((((s, o) :: more').flatMap fun sq => signS sq.1 :: opSym sq.2) ++ .eq :: valS v) =
        signS s :: (opSym o ++ ((more'.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ .eq :: valS v)) := by simp
    rw [hl] at hm ⊢
    cases s
    · simp only [decAfter, signS_plus, reduceCtorEq, if_false] at hm ⊢
      rw [hm]
      simp [decTail1_eq]
    · simp only [decAfter, signS_minus, reduceCtorEq, if_false] at hm ⊢
      rw [hm]
      simp [decTail1_eq]

/-- **the decoder reads every written line back** -/
theorem decL_symLine (L : Line Nm) : decL (symLine L) = some L := by
  have nd := fun (s : Sym) (r : List Sym) (h : s.isDig = false) => noDigHead_cons (s := s) r h
  cases L with
  | given x v =>
    have e := decOpnd_opSym (.num v) [] noDigHead_nil
    rw [List.append_nil] at e
    simp only [symLine, List.cons_append, List.nil_append, decL, reduceCtorEq, if_false, if_true]
    rw [show valS v = opSym (.num v) from rfl, e]
    rfl
  | product x a b v =>
    simp only [symLine, List.cons_append, List.nil_append, List.append_assoc, decL, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym a _ (nd _ _ rfl)]
    simp only [Option.bind_some, decAfter, if_true]
    rw [decOpnd_opSym b _ (nd _ _ rfl)]
    simp [decTail1_eq]
  | exactDiv x a b v =>
    simp only [symLine, List.cons_append, List.nil_append, List.append_assoc, decL, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym a _ (nd _ _ rfl)]
    simp only [Option.bind_some, decAfter, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym b _ (nd _ _ rfl)]
    simp [decTail1_eq]
  | divRem x a b q r =>
    simp only [symLine, List.cons_append, List.nil_append, List.append_assoc, decL, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym a _ (nd _ _ rfl)]
    simp only [Option.bind_some, decAfter, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym b _ (nd _ _ rfl)]
    have := decTail2_eq q r
    simp only [List.cons_append, List.nil_append, List.append_assoc] at this
    simp [this]
  | remDiv x a b r q =>
    simp only [symLine, List.cons_append, List.nil_append, List.append_assoc, decL, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym a _ (nd _ _ rfl)]
    simp only [Option.bind_some, decAfter, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym b _ (nd _ _ rfl)]
    have := decTail2_eq r q
    simp only [List.cons_append, List.nil_append, List.append_assoc] at this
    simp [this]
  | sum x p more v =>
    have hnd := noDigHead_more more (.eq :: valS v) (noDigHead_cons _ rfl)
    have e1 : symLine (.sum x p more v) =
        .pn x :: .eq :: (opSym p ++ ((more.flatMap fun sq => signS sq.1 :: opSym sq.2) ++ .eq :: valS v)) := by
      simp [symLine]
    rw [e1]
    simp only [decL, reduceCtorEq, if_false, if_true]
    rw [decOpnd_opSym p _ hnd]
    simp only [Option.bind_some]
    exact decAfter_sum x p more v
  | less x a =>
    have e := decOpnd_opSym a [] noDigHead_nil
    rw [List.append_nil] at e
    simp [symLine, decL, e]
  | greater x a =>
    have e := decOpnd_opSym a [] noDigHead_nil
    rw [List.append_nil] at e
    simp [symLine, decL, e]
  | equal x y => rfl

/-! ## The parser -/

/-- **the token-level parser**: a break token in front, at most 31 tokens after it, and the line the decoder reads from their
symbols, if `render` writes it as exactly these tokens -/
def parseQ (l : List (Fin Vq)) : Option (Line Nm) :=
  match l with
  | [] => none
  | b :: rest =>
    if b ∈ qAlpha.breaks ∧ rest.length ≤ 31 then
      (decL (symsOf rest)).bind fun L => if qAlpha.render L = rest then some L else none
    else none

/-- **the parser meets System 1's specification** -/
theorem parseQ_spec : qAlpha.ParseSpec parseQ := by
  intro l L
  constructor
  · intro h
    cases l with
    | nil => simp [parseQ] at h
    | cons b rest =>
      simp only [parseQ] at h
      split_ifs at h with hc
      obtain ⟨L', _, hL'⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at hL' with hr
      cases hL'
      exact ⟨b, hc.1, by rw [hr], by rw [hr]; exact hc.2⟩
  · rintro ⟨b, hb, rfl, hlen⟩
    simp only [parseQ, if_pos (And.intro hb hlen), render_sym, decL_symLine, Option.bind_some, if_true]

end TM.Parse.Sem

