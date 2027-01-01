/-
TM.System1.Defs: System 1 of FORMAT.md version 1.0 (whole numbers with names) as a rule system of TM.Statement.

1. Parsed lines: the type `Line` of TM.System1.Line (shared with TM.Interface), one constructor per form of FORMAT.md
   section 4 (given, product, exact division, division with remainder in its two spellings, sum, relation), with names in a
   type `Name` and the numbers as natural numbers.
2. The checker on a parsed line (`Line.check`), from the look-up of the records before it (FORMAT.md section 5), and the
   meaning of a parsed line (FORMAT.md section 7).
3. The token level: the line alphabet (`Alphabet`), how a parsed line is written in tokens (`Alphabet.render`), and what the
   token-level parser must meet (`Alphabet.ParseSpec`, `Alphabet.Fits`).  The parser itself is a parameter: it is the
   token-level part of the proof.
4. The rule system `system2 pl pr` for a parse `pl` of the line being checked and a parse `pr` of the records' lines (check,
   meaning, defines, uses), and `system1 parse = system2 parse parse`.  The interface uses `pl = okParse parse`, the parse
   restricted to the lines it can hold, and `pr = parse` (TM.System1.Iface).

The obligations Sound, DefinesOnce and ByName are proven in TM.System1.Sound, for every parse (Sound and DefinesOnce when `pl`
gives no line that `pr` does not give).
-/
import TM.Statement
import TM.System1.Line

namespace TM
namespace System1

/-! ## 1. Parsed lines (the type is in TM.System1.Line) -/

deriving instance Repr for Operand
deriving instance Repr for Sign
deriving instance Repr for Line

variable {Name : Type}

namespace Operand

/-- the value of an operand, with the names valued by f -/
def val (f : Name → ℕ) : Operand Name → ℕ
  | .name n => f n
  | .num k => k

/-- the names in an operand -/
def names : Operand Name → List Name
  | .name n => [n]
  | .num _ => []

/-- the numbers in an operand -/
def nums : Operand Name → List ℕ
  | .name _ => []
  | .num k => [k]

end Operand

/-- the parts of a sum after the first, evaluated from left to right in the integers, from the running value `acc` -/
def sumFrom (f : Name → ℕ) : ℤ → List (Sign × Operand Name) → ℤ
  | acc, [] => acc
  | acc, (.plus, q) :: rest => sumFrom f (acc + (q.val f : ℤ)) rest
  | acc, (.minus, q) :: rest => sumFrom f (acc - (q.val f : ℤ)) rest

/-- the value of the sum `p s₂ p₂ s₃ p₃ ...` in the integers, with the names valued by f (a running value below zero is
allowed: 3 - 5 + 4 = 2) -/
def sumVal (f : Name → ℕ) (p : Operand Name) (more : List (Sign × Operand Name)) : ℤ :=
  sumFrom f (p.val f) more

namespace Line

/-- the name the line defines: the first name of a given, product, division or sum line -/
def defName : Line Name → Option Name
  | .given x _ => some x
  | .product x _ _ _ => some x
  | .exactDiv x _ _ _ => some x
  | .divRem x _ _ _ _ => some x
  | .remDiv x _ _ _ _ => some x
  | .sum x _ _ _ => some x
  | .less _ _ => none
  | .greater _ _ => none
  | .equal _ _ => none

/-- the name the line defines and the value its record holds: the value written last, but the quotient after `//` and the
remainder after `%` -/
def defines : Line Name → Option (Name × ℕ)
  | .given x v => some (x, v)
  | .product x _ _ v => some (x, v)
  | .exactDiv x _ _ v => some (x, v)
  | .divRem x _ _ q _ => some (x, q)
  | .remDiv x _ _ r _ => some (x, r)
  | .sum x _ _ v => some (x, v)
  | .less _ _ => none
  | .greater _ _ => none
  | .equal _ _ => none

/-- the names that must have a record: the names of the operands, and the first name of a relation line -/
def opNames : Line Name → List Name
  | .given _ _ => []
  | .product _ a b _ => a.names ++ b.names
  | .exactDiv _ a b _ => a.names ++ b.names
  | .divRem _ a b _ _ => a.names ++ b.names
  | .remDiv _ a b _ _ => a.names ++ b.names
  | .sum _ p more _ => p.names ++ more.flatMap fun sq => sq.2.names
  | .less x a => x :: a.names
  | .greater x a => x :: a.names
  | .equal x y => [x, y]

/-- the names the line mentions, in order, the defined name included -/
def uses (L : Line Name) : List Name := L.defName.toList ++ L.opNames

/-- the numbers written in the line -/
def nums : Line Name → List ℕ
  | .given _ v => [v]
  | .product _ a b v => a.nums ++ b.nums ++ [v]
  | .exactDiv _ a b v => a.nums ++ b.nums ++ [v]
  | .divRem _ a b q r => a.nums ++ b.nums ++ [q, r]
  | .remDiv _ a b r q => a.nums ++ b.nums ++ [r, q]
  | .sum _ p more v => p.nums ++ (more.flatMap fun sq => sq.2.nums) ++ [v]
  | .less _ a => a.nums
  | .greater _ a => a.nums
  | .equal _ _ => []

/-- a sum line with one part only (no form of FORMAT.md section 4) -/
def oneTermSum : Line Name → Bool
  | .sum _ _ [] _ => true
  | _ => false

/-- **well formed**: every number written has at most 9 digits (FORMAT.md section 3), and a sum has two or more parts
(section 4) -/
def WF (L : Line Name) : Prop := (∀ k ∈ L.nums, k < 10 ^ 9) ∧ L.oneTermSum = false

/-- the given form -/
def isGiven : Line Name → Bool
  | .given _ _ => true
  | _ => false

/-- **what the line states**, with the names valued by f (FORMAT.md section 5): the product, the exact division (by a number
that is not 0), the division with remainder, the sum in the integers, the relation -/
def Holds (f : Name → ℕ) : Line Name → Prop
  | .given _ _ => True
  | .product _ a b v => a.val f * b.val f = v
  | .exactDiv _ a b v => b.val f ≠ 0 ∧ v * b.val f = a.val f
  | .divRem _ a b q r => a.val f = q * b.val f + r ∧ r < b.val f
  | .remDiv _ a b r q => a.val f = q * b.val f + r ∧ r < b.val f
  | .sum _ p more v => sumVal f p more = (v : ℤ)
  | .less x a => f x < a.val f
  | .greater x a => a.val f < f x
  | .equal x y => f x = f y

instance (L : Line Name) : Decidable L.WF :=
  inferInstanceAs (Decidable ((∀ k ∈ L.nums, k < 10 ^ 9) ∧ L.oneTermSum = false))

instance (f : Name → ℕ) (L : Line Name) : Decidable (L.Holds f) := by
  cases L <;> dsimp only [Holds] <;> infer_instance

/-- **what the line means** in the environment env (the values of the given names), with the names valued by f
(FORMAT.md section 7): a given line `x = v` says that env gives x the value v; a line of another form says what it states -/
def meaning (env f : Name → ℕ) (L : Line Name) : Prop :=
  match L with
  | .given x v => env x = v
  | _ => L.Holds f

/-- the value that the line gives its defined name, as its expression with the names valued by f; for a given line `x = v`,
the value env x of x in the environment -/
def exprVal (env f : Name → ℕ) : Line Name → Option (Name × ℕ)
  | .given x _ => some (x, env x)
  | .product x a b _ => some (x, a.val f * b.val f)
  | .exactDiv x a b _ => some (x, a.val f / b.val f)
  | .divRem x a b _ _ => some (x, a.val f / b.val f)
  | .remDiv x a b _ _ => some (x, a.val f % b.val f)
  | .sum x p more _ => some (x, (sumVal f p more).toNat)
  | .less _ _ => none
  | .greater _ _ => none
  | .equal _ _ => none

/-- a look-up as values: the value of the record, and 0 for a name without one (the checker first asks that every name it
needs has a record, so this 0 never enters a line it approves) -/
def valOf (look : Name → Option ℕ) (n : Name) : ℕ := (look n).getD 0

/-- the defined name, if the line has one, has no record -/
def Fresh (look : Name → Option ℕ) (L : Line Name) : Prop := L.defName.bind look = none

/-- every name that must have a record has one -/
def Known (look : Name → Option ℕ) (L : Line Name) : Prop := ∀ n ∈ L.opNames, look n ≠ none

instance (look : Name → Option ℕ) (L : Line Name) : Decidable (Fresh look L) :=
  inferInstanceAs (Decidable (L.defName.bind look = none))

instance (look : Name → Option ℕ) (L : Line Name) : Decidable (Known look L) :=
  inferInstanceAs (Decidable (∀ n ∈ L.opNames, look n ≠ none))

/-- **The checker on a parsed line** (FORMAT.md section 5), from the look-up of the records before it: if the line is well
formed, its defined name (if any) has no record, every name it needs has one, and what it states holds with the recorded
values, then GIVEN for a given line and YES for a line of another form; NO otherwise. -/
def check (look : Name → Option ℕ) (L : Line Name) : Verdict :=
  if L.WF ∧ Fresh look L ∧ Known look L ∧ L.Holds (valOf look) then
    if L.isGiven then .given else .yes
  else .no

variable [DecidableEq Name]

/-- the values of the names after the line, from their values f before it: the defined name gets `exprVal` -/
def step (env f : Name → ℕ) (L : Line Name) : Name → ℕ :=
  match L.exprVal env f with
  | some (x, e) => Function.update f x e
  | none => f

end Line

/-! ## 2. The token level -/

variable {V : ℕ}

/-- **The line alphabet** (FORMAT.md sections 2 and 3; the file alphabet.json gives its token ids in the tokenizer of
Qwen3-4B): the two forms of every name, the lone space, the ten digits, the signs, the comma and the nine break tokens. -/
structure Alphabet (V : ℕ) (Name : Type) where
  /-- a name at the start of a line, as `c` -/
  plain : Name → Fin V
  /-- a name everywhere else, as `␣c` -/
  spaced : Name → Fin V
  /-- the lone space `␣`, the first token of a value -/
  space : Fin V
  /-- the digits -/
  digit : Fin 10 → Fin V
  /-- `␣=` -/
  eqSign : Fin V
  /-- `␣+` -/
  plusSign : Fin V
  /-- `␣-` -/
  minusSign : Fin V
  /-- `␣*` -/
  timesSign : Fin V
  /-- `␣/` -/
  divSign : Fin V
  /-- `␣//` -/
  quotSign : Fin V
  /-- `␣%` -/
  remSign : Fin V
  /-- `␣<` -/
  ltSign : Fin V
  /-- `␣>` -/
  gtSign : Fin V
  /-- `,` -/
  comma : Fin V
  /-- the nine break tokens `\n`, `\n\n`, `␣\n`, `␣␣\n`, `␣␣\n\n`, `:\n`, `:\n\n`, `.\n` and `.\n\n` -/
  breaks : List (Fin V)

namespace Alphabet

variable (A : Alphabet V Name)

/-- the decimal digits of k, the first digit first, without a leading zero (the one digit 0 for k = 0) -/
def decimal (k : ℕ) : List (Fin 10) :=
  if k = 0 then [0] else (Nat.digits 10 k).reverse.map fun d => ⟨d % 10, Nat.mod_lt d (by norm_num)⟩

/-- a value as written: the lone space, then its digits (FORMAT.md section 3) -/
def value (k : ℕ) : List (Fin V) := A.space :: (decimal k).map A.digit

/-- an operand as written -/
def operand : Operand Name → List (Fin V)
  | .name n => [A.spaced n]
  | .num k => A.value k

/-- the token of a sign -/
def sign : Sign → Fin V
  | .plus => A.plusSign
  | .minus => A.minusSign

/-- **a parsed line as written in tokens** (FORMAT.md section 4), without the break token in front -/
def render : Line Name → List (Fin V)
  | .given x v => [A.plain x, A.eqSign] ++ A.value v
  | .product x a b v => [A.plain x, A.eqSign] ++ A.operand a ++ [A.timesSign] ++ A.operand b ++ [A.eqSign] ++ A.value v
  | .exactDiv x a b v => [A.plain x, A.eqSign] ++ A.operand a ++ [A.divSign] ++ A.operand b ++ [A.eqSign] ++ A.value v
  | .divRem x a b q r =>
      [A.plain x, A.eqSign] ++ A.operand a ++ [A.quotSign] ++ A.operand b ++ [A.eqSign] ++ A.value q ++ [A.comma] ++
        A.value r
  | .remDiv x a b r q =>
      [A.plain x, A.eqSign] ++ A.operand a ++ [A.remSign] ++ A.operand b ++ [A.eqSign] ++ A.value r ++ [A.comma] ++
        A.value q
  | .sum x p more v =>
      [A.plain x, A.eqSign] ++ A.operand p ++ (more.flatMap fun sq => A.sign sq.1 :: A.operand sq.2) ++ [A.eqSign] ++
        A.value v
  | .less x a => [A.plain x, A.ltSign] ++ A.operand a
  | .greater x a => [A.plain x, A.gtSign] ++ A.operand a
  | .equal x y => [A.plain x, A.eqSign, A.spaced y]

/-- **What the token-level parser must meet.**  Its argument is a line as `lineAt` gives it: the break token in front, then the
tokens up to the mark.  `parse l = some L` exactly when l is one of the nine break tokens followed by the tokens of L as
`render` writes them, at most 31 of them (FORMAT.md sections 2 and 4).  At most one parser meets it
(`ParseSpec.unique` in TM.System1.Sound). -/
def ParseSpec (parse : List (Fin V) → Option (Line Name)) : Prop :=
  ∀ l L, parse l = some L ↔ ∃ b ∈ A.breaks, l = b :: A.render L ∧ (A.render L).length ≤ 31

/-- the tokens of the line alphabet: the two forms of the names, the lone space, the digits, the signs and the comma -/
def IsLineToken (t : Fin V) : Prop :=
  (∃ n, t = A.plain n) ∨ (∃ n, t = A.spaced n) ∨ (∃ d, t = A.digit d) ∨
    t ∈ [A.space, A.eqSign, A.plusSign, A.minusSign, A.timesSign, A.divSign, A.quotSign, A.remSign, A.ltSign, A.gtSign,
      A.comma]

/-- **What the alphabet must meet against the format of the statement** (data checks on alphabet.json): the nine break tokens
are line-break tokens, and no token of the line alphabet is a line-break token or a new token.  Then the line that `lineAt`
cuts at the last line-break token before a mark is the line of FORMAT.md section 2 (read backwards from the mark over the
line alphabet, up to a break token), and a mark directly behind a mark or a verdict gets NO. -/
def Fits (Fm : Format V) : Prop :=
  (∀ b ∈ A.breaks, Fm.brk b = true) ∧ ∀ t, A.IsLineToken t → Fm.brk t = false ∧ ¬ Fm.isNew t

end Alphabet

/-! ## 3. System 1 as a rule system

Two parses enter: `pr`, the parse of the records' lines (what a record defines, the look-up, the values of the names), and
`pl`, the parse of the line being checked (its verdict, the names it uses, its meaning).  With one parse for both,
`system1 parse = system2 parse parse`. -/

variable [DecidableEq Name]

section Records

variable (pr : List (Fin V) → Option (Line Name))

/-- the name that a token line defines and the value its record holds -/
def defines (l : List (Fin V)) : Option (Name × ℕ) := (pr l).bind Line.defines

/-- the look-up of the records: the value held by the first record whose line defines n (this is `RuleSystem.lookup` of
`system2 pl pr`, see `lookup_eq` in TM.System1.Sound) -/
def look (rs : List (Record V)) (n : Name) : Option ℕ :=
  rs.findSome? fun r => match defines pr r.line with
    | some (n', v) => if n' = n then some v else none
    | none => none

/-- **The values of the names** in the context of the records rs, in the environment env (the values of the given names):
0 before a record; for a given name, its value in env; for a name defined by a product, division or sum line, the line's
expression in the values of the names before it.  So every name stands for its expression in the givens (FORMAT.md
section 7: every value is a function of the givens and of numbers written in approved lines). -/
def den (rs : List (Record V)) (env : Name → ℕ) : Name → ℕ :=
  rs.foldl (fun f r => match pr r.line with
    | some L => Line.step env f L
    | none => f) fun _ => 0

end Records

variable (pl pr : List (Fin V) → Option (Line Name))

/-- the names that a token line mentions, in order (none if it does not parse) -/
def uses (l : List (Fin V)) : List Name := ((pl l).map Line.uses).getD []

/-- **The checker on a token line**: NO if the line does not parse, else the checker on the parsed line, from the look-up of
the records before it -/
def check (rs : List (Record V)) (l : List (Fin V)) : Verdict :=
  match pl l with
  | some L => Line.check (look pr rs) L
  | none => .no

/-- **The meaning of a token line** in the context of the records rs before it, in the environment env: what its parsed line
means, each name standing for its value in the context; a line that does not parse means nothing true -/
def meaning (rs : List (Record V)) (l : List (Fin V)) (env : Name → ℕ) : Prop :=
  match pl l with
  | some L => L.meaning env (den pr rs env)
  | none => False

/-- **System 1 as a rule system** of TM.Statement, for the parse pl of the line being checked and the parse pr of the records'
lines: names in `Name`, values natural numbers, environments the values of the names -/
def system2 : RuleSystem V Name ℕ (Name → ℕ) where
  check := check pl pr
  meaning := meaning pl pr
  defines := defines pr
  uses := uses pl

/-- the parse of the checked line gives no line that the parse of the records does not give (so a record's line defines what
the checker approved) -/
def Compat : Prop := ∀ l L, pl l = some L → pr l = some L

/-- **System 1 as a rule system** for one token-level parse -/
abbrev system1 (parse : List (Fin V) → Option (Line Name)) : RuleSystem V Name ℕ (Name → ℕ) := system2 parse parse

end System1
end TM
