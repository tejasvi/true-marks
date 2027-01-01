/-
TM.System1.Tests: System 1 on the examples of FORMAT.md, with a toy alphabet.

The verdicts are computed by the rule system `system1 P` itself (its field `check`, from the records that the earlier lines
made), on token lines.  `P` stands in for the token-level part, for these tests only: it finds, among the parsed lines of the
tests, the one whose tokens (behind one of the nine break tokens, at most 31) are the given ones, so on these lines it meets
`Alphabet.ParseSpec`; a token line that is not such a written line does not parse.  The token ids of the toy alphabet are made
up; they are not those of the real tokenizer.

Every test is checked when the file is compiled: `#eval expect ...` stops the compilation with an error if a result differs
from the one FORMAT.md demands, and the `example`s at the end are checked by the kernel (`decide`).
-/
import TM.System1.Facts

namespace TM.System1.Tests

open TM System1

deriving instance Repr for Verdict

/-- the toy alphabet: names are characters (only letters are used), and the token ids are made up -/
def A : Alphabet 256 Char where
  plain c := ⟨c.toNat % 64, by omega⟩
  spaced c := ⟨64 + c.toNat % 64, by omega⟩
  space := 140
  digit d := ⟨128 + d.val, by have := d.isLt; omega⟩
  eqSign := 141
  plusSign := 142
  minusSign := 143
  timesSign := 144
  divSign := 145
  quotSign := 146
  remSign := 147
  ltSign := 148
  gtSign := 149
  comma := 150
  breaks := [200, 201, 202, 203, 204, 205, 206, 207, 208]

/-- stops the compilation with an error if `got` differs from `want` -/
def expect {α : Type} [BEq α] [Repr α] (name : String) (got want : α) : IO Unit := do
  if got == want then IO.println s!"{name}: ok, {repr got}"
  else throw (IO.userError s!"{name}: FAILED, got {repr got}, FORMAT.md demands {repr want}")

/-! ## The texts -/

/-- every form of FORMAT.md section 4 with a right line (the examples of the format; a name already taken is changed) -/
def text1 : List (Line Char) :=
  [.given 'x' 2021,                                                 -- x = 2021                GIVEN
   .given 'c' 11,                                                   -- c = 11                  GIVEN
   .product 'd' (.name 'c') (.num 3) 33,                            -- d = c * 3 = 33          YES
   .exactDiv 'h' (.num 438) (.num 2) 219,                           -- h = 438 / 2 = 219       YES
   .given 'a' 87,                                                   -- a = 87                  GIVEN
   .divRem 'q' (.name 'a') (.num 7) 12 3,                           -- q = a // 7 = 12, 3      YES
   .given 'e' 260972,                                               -- e = 260972              GIVEN
   .remDiv 'r' (.name 'e') (.num 63) 26 4142,                       -- r = e % 63 = 26, 4142   YES
   .given 's' 8,                                                    -- s = 8                   GIVEN
   .given 't' 17,                                                   -- t = 17                  GIVEN
   .sum 'u' (.name 's') [(.plus, .name 't'), (.minus, .num 4)] 21,  -- u = s + t - 4 = 21      YES
   .sum 'w' (.num 3) [(.minus, .num 5), (.plus, .num 4)] 2,         -- w = 3 - 5 + 4 = 2       YES (running value -2)
   .less 's' (.num 40),                                             -- s < 40                  YES
   .given 'y' 2021,                                                 -- y = 2021                GIVEN
   .equal 'x' 'y',                                                  -- x = y                   YES
   .greater 't' (.name 's'),                                        -- t > s                   YES
   .given 'g' 123456789]                                            -- g = 123456789           GIVEN (9 digits)

def verdicts1 : List Verdict :=
  [.given, .given, .yes, .yes, .given, .yes, .given, .yes, .given, .given, .yes, .yes, .yes, .given, .yes, .yes, .given]

/-- the example of the display in FORMAT.md section 7, 219 = (3 * 146) / 2 -/
def text2 : List (Line Char) :=
  [.given 'k' 146,                                                  -- k = 146                 GIVEN
   .product 'm' (.num 3) (.name 'k') 438,                           -- m = 3 * k = 438         YES
   .exactDiv 'n' (.name 'm') (.num 2) 219]                          -- n = m / 2 = 219         YES

/-- refused lines, after the records of text1 -/
def text3 : List (Line Char) :=
  [.product 'p' (.name 'c') (.num 3) 34,                            -- p = c * 3 = 34          NO  false product
   .product 'p' (.name 'c') (.num 3) 33,                            -- p = c * 3 = 33          YES a NO makes no record
   .given 'x' 2021,                                                 -- x = 2021                NO  x has a record (same value)
   .product 'x' (.num 5) (.num 2) 10,                               -- x = 5 * 2 = 10          NO  x has a record
   .product 'v' (.name 'z') (.num 2) 4,                             -- v = z * 2 = 4           NO  operand z without a record
   .exactDiv 'v' (.num 0) (.num 0) 5,                               -- v = 0 / 0 = 5           NO  division by 0
   .divRem 'v' (.num 7) (.num 0) 0 7,                               -- v = 7 // 0 = 0, 7       NO  division by 0
   .remDiv 'v' (.num 7) (.num 0) 7 0,                               -- v = 7 % 0 = 7, 0        NO  division by 0
   .exactDiv 'v' (.num 7) (.num 2) 3,                               -- v = 7 / 2 = 3           NO  not exact
   .divRem 'v' (.num 17) (.num 5) 2 7,                              -- v = 17 // 5 = 2, 7      NO  remainder 7 >= 5
   .given 'v' 1234567890,                                           -- v = 1234567890          NO  a value of 10 digits
   .product 'v' (.num 1234567890) (.num 1) 1234567890,              -- v = 1234567890 * 1 = 1234567890   NO  10 digits
   .sum 'v' (.num 3) [(.minus, .num 5)] 2,                          -- v = 3 - 5 = 2           NO  3 - 5 = -2
   .greater 's' (.num 40),                                          -- s > 40                  NO  false relation
   .less 'z' (.num 5),                                              -- z < 5                   NO  z without a record
   .equal 'x' 'z',                                                  -- x = z                   NO  z without a record
   .equal 's' 't',                                                  -- s = t                   NO  8 is not 17
   .sum 'v' (.name 'v') [(.plus, .num 1)] 3,                        -- v = v + 1 = 3           NO  v without a record
   .given 'v' 5]                                                    -- v = 5                   GIVEN v is still free

def verdicts3 : List Verdict :=
  [.no, .yes, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .no, .given]

/-- the sum 1 + 1 + ... + 1 = k of k parts -/
def ones (x : Char) (k : ℕ) : Line Char :=
  .sum x (.num 1) (List.replicate (k - 1) (Sign.plus, Operand.num 1)) k

/-- the lines of the tests -/
def lines : List (Line Char) := text1 ++ text2 ++ text3 ++ [ones 'P' 9, ones 'Q' 10]

/-- the stand-in for the token-level part (tests only): the line of the tests whose tokens these are -/
def P (l : List (Fin 256)) : Option (Line Char) :=
  lines.find? fun L => decide (∃ b ∈ A.breaks, l = b :: A.render L) && decide ((A.render L).length ≤ 31)

/-- System 1 with the stand-in parser -/
def S : RuleSystem 256 Char ℕ (Char → ℕ) := system1 P

/-- a line behind the break token `\n` (id 200) -/
def tok (L : Line Char) : List (Fin 256) := 200 :: A.render L

/-- the checker run over a text of token lines, as the file runs at each mark: the verdict on each line from the records of
the lines before it; a YES or a GIVEN makes a record, a NO makes none -/
def run (R : RuleSystem 256 Char ℕ (Char → ℕ)) :
    List (Record 256) → List (List (Fin 256)) → List Verdict × List (Record 256)
  | rs, [] => ([], rs)
  | rs, l :: ls =>
    let v := R.check rs l
    let rs' := match v with
      | .yes => rs ++ [⟨.yes, l⟩]
      | .given => rs ++ [⟨.given, l⟩]
      | .no => rs
    let res := run R rs' ls
    (v :: res.1, res.2)

/-- the records of text1 -/
def rs1 : List (Record 256) := (run S [] (text1.map tok)).2

/-- the records of text2 -/
def rs2 : List (Record 256) := (run S [] (text2.map tok)).2

/-! ## The tests, on token lines -/

#eval expect "text1: every form, right lines" (run S [] (text1.map tok)).1 verdicts1
#eval expect "text1: number of records" rs1.length 17
#eval expect "text2: the display example" (run S [] (text2.map tok)).1 [.given, .yes, .yes]
#eval expect "text3: refused lines after text1" (run S rs1 (text3.map tok)).1 verdicts3

-- the look-ups: the value of each name is that of its record
#eval expect "look-ups after text1" ([ 'x', 'c', 'd', 'h', 'q', 'r', 'u', 'w', 'g', 'z' ].map (S.lookup rs1))
  [some 2021, some 11, some 33, some 219, some 12, some 26, some 21, some 2, some 123456789, none]
#eval expect "defines and uses of q = a // 7 = 12, 3"
  (S.defines (tok (.divRem 'q' (.name 'a') (.num 7) 12 3)), S.uses (tok (.divRem 'q' (.name 'a') (.num 7) 12 3)))
  (some ('q', 12), ['q', 'a'])
#eval expect "defines and uses of r = e % 63 = 26, 4142"
  (S.defines (tok (.remDiv 'r' (.name 'e') (.num 63) 26 4142)), S.uses (tok (.remDiv 'r' (.name 'e') (.num 63) 26 4142)))
  (some ('r', 26), ['r', 'e'])
#eval expect "defines and uses of t > s" (S.defines (tok (.greater 't' (.name 's'))), S.uses (tok (.greater 't' (.name 's'))))
  (none, ['t', 's'])

-- the token level (FORMAT.md sections 2 to 4)
#eval expect "token counts of the sums of 9 and 10 parts" ((A.render (ones 'P' 9)).length, (A.render (ones 'Q' 10)).length)
  (31, 35)
#eval expect "a sum of 9 parts: 31 tokens" (S.check rs1 (tok (ones 'P' 9))) .yes
#eval expect "a sum of 10 parts: 35 tokens, too long" (S.check rs1 (tok (ones 'Q' 10))) .no
#eval expect "v = 5 behind a break of the nine" (S.check rs1 (tok (.given 'v' 5))) .given
#eval expect "v = 5 behind every break of the nine" (A.breaks.map fun b => S.check rs1 (b :: A.render (.given 'v' 5)))
  (List.replicate 9 .given)
#eval expect "v = 5 behind a token that is not a break of the nine" (S.check rs1 (199 :: A.render (.given 'v' 5))) .no
#eval expect "v = 05: a leading zero" (S.check rs1 [200, A.plain 'v', A.eqSign, A.space, A.digit 0, A.digit 5]) .no
#eval expect "v =  5: a doubled space" (S.check rs1 [200, A.plain 'v', A.eqSign, A.space, A.space, A.digit 5]) .no
#eval expect "v = 5 and a token outside the alphabet (a mark behind a mark)" (S.check rs1 (tok (.given 'v' 5) ++ [250])) .no
#eval expect "an empty line" (S.check rs1 [200]) .no
#eval expect "x = y, right" (S.check rs1 (tok (.equal 'x' 'y'))) .yes
#eval expect "x = y with the plain form of y" (S.check rs1 [200, A.plain 'x', A.eqSign, A.plain 'y']) .no

-- the values of the names and the meaning (FORMAT.md section 7): n stands for (3 * k) / 2
def envRight : Char → ℕ := fun c => if c = 'k' then 146 else 0
def envWrong : Char → ℕ := fun c => if c = 'k' then 100 else 0

#eval expect "value of n, the given k as written (146)" (den P rs2 envRight 'n') 219
#eval expect "value of n, with k = 100 instead" (den P rs2 envWrong 'n') 150
#eval expect "look-up of n" (S.lookup rs2 'n') (some 219)
#eval expect "meaning of n = m / 2 = 219 before its record, k as written"
  (decide ((Line.exactDiv 'n' (.name 'm') (.num 2) 219).Holds (den P (rs2.take 2) envRight))) true
#eval expect "meaning of n = m / 2 = 219 before its record, k = 100"
  (decide ((Line.exactDiv 'n' (.name 'm') (.num 2) 219).Holds (den P (rs2.take 2) envWrong))) false

-- the environment of the givens as the records write them (TM.System1.Facts)
/-- the meaning of a parsed line, as a truth value -/
def meaningB (env f : Char → ℕ) : Line Char → Bool
  | .given x v => env x == v
  | L => decide (L.Holds f)

#eval expect "givensEnv of text2 at k" (givensEnv P rs2 'k') 146
#eval expect "values of k, m, n with the givens of text2" ([ 'k', 'm', 'n' ].map (den P rs2 (givensEnv P rs2)))
  [146, 438, 219]
#eval expect "values of the names of text1 with its givens = the recorded values"
  ([ 'x', 'c', 'd', 'h', 'a', 'q', 'e', 'r', 's', 't', 'u', 'w', 'y', 'g' ].map (den P rs1 (givensEnv P rs1)))
  [2021, 11, 33, 219, 87, 12, 260972, 26, 8, 17, 21, 2, 2021, 123456789]
#eval expect "every line of text1 holds in the context of the records before it, with the givens of text1"
  (text1.mapIdx fun i L => meaningB (givensEnv P rs1) (den P (rs1.take i) (givensEnv P rs1)) L)
  (List.replicate 17 true)

/-! ## The tests on parsed lines, checked by the kernel -/

/-- a look-up from a list of names and values -/
def lk (xs : List (Char × ℕ)) (c : Char) : Option ℕ := (xs.find? fun p => p.1 == c).map Prod.snd

example : Line.check (lk []) (.given 'x' 2021) = .given := by decide
example : Line.check (lk [('x', 2021)]) (.given 'x' 2021) = .no := by decide
example : Line.check (lk [('c', 11)]) (.product 'd' (.name 'c') (.num 3) 33) = .yes := by decide
example : Line.check (lk [('c', 11)]) (.product 'd' (.name 'c') (.num 3) 34) = .no := by decide
example : Line.check (lk [('c', 11), ('d', 33)]) (.product 'd' (.name 'c') (.num 3) 33) = .no := by decide
example : Line.check (lk []) (.product 'd' (.name 'z') (.num 2) 4) = .no := by decide
example : Line.check (lk []) (.exactDiv 'h' (.num 438) (.num 2) 219) = .yes := by decide
example : Line.check (lk []) (.exactDiv 'h' (.num 0) (.num 0) 5) = .no := by decide
example : Line.check (lk []) (.exactDiv 'h' (.num 7) (.num 2) 3) = .no := by decide
example : Line.check (lk [('a', 87)]) (.divRem 'q' (.name 'a') (.num 7) 12 3) = .yes := by decide
example : Line.check (lk []) (.divRem 'q' (.num 7) (.num 0) 0 7) = .no := by decide
example : Line.check (lk [('e', 260972)]) (.remDiv 'r' (.name 'e') (.num 63) 26 4142) = .yes := by decide
example : Line.check (lk []) (.given 'g' 999999999) = .given := by decide
example : Line.check (lk []) (.given 'g' 1000000000) = .no := by decide
example : Line.check (lk []) (.sum 'w' (.num 3) [(.minus, .num 5), (.plus, .num 4)] 2) = .yes := by decide
example : Line.check (lk []) (.sum 'w' (.num 3) [(.minus, .num 5)] 2) = .no := by decide
example : Line.check (lk []) (.sum 'w' (.num 5) [] 5) = .no := by decide
example : Line.check (lk [('s', 8)]) (.less 's' (.num 40)) = .yes := by decide
example : Line.check (lk [('s', 8)]) (.greater 's' (.num 40)) = .no := by decide
example : Line.check (lk []) (.less 'z' (.num 5)) = .no := by decide
example : Line.check (lk [('x', 2021), ('y', 2021)]) (.equal 'x' 'y') = .yes := by decide

end TM.System1.Tests

#print axioms TM.System1.sound
#print axioms TM.System1.definesOnce
#print axioms TM.System1.byName
