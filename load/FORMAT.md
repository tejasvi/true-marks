# FORMAT: the form of a checked line (version 1.0, FROZEN 2026-12-31T20:30:17Z)

Status: frozen on 31 December 2026, before anything was built. Never edited; a change would be a new version with its own file.

All token statements refer to the public tokenizer of Qwen3-4B. "␣X" is the ONE token made of a space and X (for example
␣= or ␣a); "␣" alone is the lone space token. Digits are always single tokens.

## 1. New tokens
Four tokens that no ordinary text can produce. They are special tokens of the tokenizer, so a user's text, tokenized with
special tokens switched off, never contains them.

| token | id | text in the tokenizer | role |
|---|---|---|---|
| MARK | 151669 | `<\|check\|>` | asks the file to check the line in front of it |
| YES | 151670 | `<\|yes\|>` | the line is proven from the rules and earlier approved lines |
| NO | 151671 | `<\|no\|>` | the line is not approved |
| GIVEN | 151672 | `<\|given\|>` | the line is accepted as a given: an assumption, never shown as proven |

## 2. What a line is
The line of a MARK is EVERYTHING between the last line break before the MARK and the MARK. Reading backwards from the
MARK, every token must belong to the line alphabet (section 3), and the token in front of the line must be one of the
break tokens of the alphabet file: `\n`, `\n\n`, `␣\n`, `␣␣\n`, `␣␣\n\n`, `:\n`, `:\n\n`, `.\n`, `.\n\n`. Each ends with a
line feed, so what it carries before the line feed belongs to the line above. Any other token in front of the line gives
NO. (In our runs, about 99% of the model's lines stand behind one of these nine; 93% behind `␣␣\n`.)

Rule of sight: what a person sees is what was checked. Any token in the line that is not in the alphabet gives NO, also an
extra or doubled space, a sign that looks like another one (− for -, ＝ for =), a letter of another script, or a name
joined to its sign. So a line can never say more than what was checked: a word such as "not" in front of it makes the line
malformed.

## 3. Line alphabet
- NAME: one of the 474 names of the alphabet file: the 49 single letters a-z and A-Z without the look-alikes l, I and O,
  and the 425 pairs of capital letters that contain neither I nor O and are one token in both forms. Each name has two
  forms, both one token: plain at the start of a line (`c`) and with a space (`␣c`) everywhere else; the plain form
  anywhere else (for example directly behind a digit or a sign) gives NO.
- VALUE: ␣ followed by 1 to 9 digit tokens, without a leading zero unless the value is 0. Values are natural numbers;
  there is no minus sign in a value.
- OPERAND: ␣NAME or VALUE: a name or a number as written.
- Signs: ␣=  ␣+  ␣-  ␣*  ␣/  ␣//  ␣%  ␣<  ␣>  and the comma `,` of a division with remainder.

## 4. The forms (value last)
`\n` stands for the break token in front of the line. A, B, P1, P2, ... are operands. A line has at most 31 tokens; its
break stands at most W = 32 places before the MARK.

| form | tokens | example | verdict when right |
|---|---|---|---|
| given | NAME ␣= VALUE | `\nx = 2021<\|check\|>` | GIVEN |
| product | NAME ␣= A ␣* B ␣= VALUE | `\nd = c * 3 = 33<\|check\|>` | YES |
| exact division | NAME ␣= A ␣/ B ␣= VALUE | `\nh = 438 / 2 = 219<\|check\|>` | YES |
| division with remainder | NAME ␣= A ␣// B ␣= VALUE , VALUE (quotient, then remainder), or NAME ␣= A ␣% B ␣= VALUE , VALUE (remainder, then quotient) | `\nq = a // 7 = 12, 3<\|check\|>`, `\nr = c % 63 = 26, 4142<\|check\|>` | YES |
| sum | NAME ␣= P1 S P2 [S P3 ...] ␣= VALUE, each S in ␣+ ␣-, two or more parts, signs mixed in any order | `\nd = a + b - 4 = 17<\|check\|>` | YES |
| relation | NAME ␣< OPERAND, NAME ␣> OPERAND, or NAME ␣= ␣NAME | `\na < 40<\|check\|>` | YES |

- NAME ␣= VALUE is always the given form, also when the name already has a record (it then gets NO).
- The first NAME of a given, product, division or sum line is the defined name. A relation line defines nothing.
- One operation kind per line: a product or a division has exactly two operands; a sum has two or more parts joined by
  ␣+ and ␣- only.

## 5. When the file answers what
The token directly after every MARK is forced to exactly one of YES, NO and GIVEN.
- GIVEN: a given line whose defined name has no record yet (a name with a record gets NO, also with the same value).
- YES, when the line has one of the forms of section 4, every name it uses (its operands, and the first name of a relation
  line) has a record, the defined name (if any) has none, and, with val(name) the value in its record and val(number) the number as written:
  - product: val(A) * val(B) = VALUE;
  - exact division: val(B) is not 0 and VALUE * val(B) = val(A);
  - division with remainder: with Q the quotient and R the remainder (written Q, R after ␣//, and R, Q after ␣%),
    val(A) = Q * val(B) + R and R < val(B); the defined name gets Q after ␣// and R after ␣%;
  - sum: P1 S P2 S ... evaluated in the integers equals VALUE (a running value below zero is allowed: 3 - 5 + 4 = 2);
  - relation: the relation holds.
- NO: everything else. In particular:
  - a line longer than 31 tokens, a malformed line, a token outside the alphabet, a break not in the list;
  - an operand without a record, or a defined name that already has a record (a name is defined once);
  - a value with more than 9 digits or with a leading zero;
  - a false equation or relation, or a division by 0;
  - a MARK whose previous token is a MARK or a verdict.

## 6. Records (the checker's memory)
- A record exists exactly at a YES or GIVEN token whose previous token is a MARK. It holds the defined name and its value.
  Relation lines leave no record; numbers in a line make no record.
- A YES, NO or GIVEN anywhere else means nothing and makes no record. A NO makes no record, so the name of a refused line
  may be used again.
- Look-ups find a name's record at any distance in the text. Since a name is defined once, a name has at most one record.

## 7. Meaning (for the theorem)
- The givens of a text: the map from the names of its approved given lines to their written values.
- An approved product or division line means its equation in the natural numbers; an approved sum line means its equation
  in the integers; an approved relation line means its relation. Each is about the values of its names and the numbers
  written in it. Every value is a function of the givens and of numbers that the reader sees in approved lines.
- Claim: for every text of the domain and every token the sampler takes, every line with YES directly after its MARK is
  true, given that the givens are as written. A person checks only the givens against the request. The display of an
  approved last line lists the givens it rests on and shows the line's whole expression with its numbers put in, for
  example 219 = (3 * 146) / 2.

## 8. Domain, machine and sampler
- A text is the whole token sequence: chat template, user turns and the model's turns. Length at most 4,096 tokens.
- Every new token (MARK, YES, NO, GIVEN) in the text was sampled from the file at its place. In particular the user's turns
  contain none, and a server that drops old tokens from a long chat leaves the domain.
- The file ships with a chat template whose fixed first lines have at least W = 32 tokens, so every mark has W real places
  in front of it.
- The sampler: logits in fp32; probabilities exp((z - max)/T) in fp32, normalised; temperature T at most T0 (T0 at least 1,
  2 if the gap allows it); top-k and top-p only remove tokens. The sampler never returns a token whose probability is
  exactly 0 (a named assumption, tested with at least 10^9 draws on GPU and CPU). A bf16 softmax is outside the claim.
- Machine: the tested rules of the joint paper, plus any rule that this file needs, each named and tested at every shape.

## 9. Fixed numbers and the alphabet file
- W = 32. A line has at most 31 tokens; a longer line gets NO, and the model then names a long number first.
- Values: at most 9 digits. Names: 474.
- The alphabet file alphabet.json, beside this file, generated by script: every token of sections 1 to 3 with its id, its
  decoded text and its class. Data checks: each id decodes to exactly its stated text; each name is one token in both
  forms; no two entries share an id; each break token ends with a line feed; the four new tokens are special and absent
  from ordinary tokenization. Its sha256 at the freeze: 8d059ab6428e65c795bbb982be73200204883439ca94853a1c97696aee0bc9ca. The part on the compiler and the proofs checked it
  independently against the real tokenizer (a/format/check_alphabet.py: every check passes).

## 10. System 2 (reach)
Its line forms come in a section of their own, frozen later; they do not change sections 1 to 9.
