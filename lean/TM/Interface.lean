/-
TM.Interface: the interface between the layer groups of the true-marks file on Qwen3-4B, version 1.3.

The file's added layers come in three groups (compiler/layout.json, compiler/layout_b.json, the design of the arithmetic layers), each a
list of layers of any length (`TMFile`):
* P: the reading and the parse (layers 1-9; lemma (P));
* L: the record copy, the look-up and its conversion (layers 10-12: 10 the record copy, 11 the look-up heads, 12 the conversion
  of the results and the final wf; lemma (L), the look-up lemma of decisive test A);
* A: the arithmetic and the decision (layers 13-15; lemma (G));
then the host's 36 layers and the head (lemma (V)).
This file fixes what holds between the groups, as predicates on the residual stream of a text (the text up to the MARK in
question, as one full pass reads it):
* `ParseOK`: after P, every MARK row holds the codes of its parsed line (form, wf, slot flags, number operands in BCD, minus
  flags, V1, V2), the parse's HASNAME flags, the slot names' signed code words and the record payload, with POOL_A and the veto
  support empty and within the norm budget; every other row is its token's input row;
* `LookOK`: after L, every MARK row holds the codes of its parsed line with the look-up of every name slot (found and value,
  the rule system's look-up on the records before that MARK), within the norm budget of the arithmetic; every other row is its
  token's input row, YES and GIVEN rows apart from their 60 copy columns; every row but a MARK's is plain (`PlainRow`);
* `DecideOK`: after A, the last MARK holds exactly 2^49 u_v on the support of the verdict v and at most 2^35 elsewhere, every
  entry of every row at most 63 2^49 + 2^20 (the joint paper's `Held`).
The four lemmas are propositions about one layer group each (`LemmaP`, `LemmaL`, `LemmaG`, `LemmaV`); (P), (L) and (G) assume
the host facts (`HostFacts`), a certificate about the host's table and the file's new rows.  The glue (`GlueLookUp`,
`GlueGate`, `GlueCorrect`) states how Statement.lean's `LookUpLemma`, `GateLemma` and `Compiler.Correct` follow from them and
from the facts of System 1; it is proven in a separate file.  The parse of System 1 enters as a parameter `parse`; its type of
a parsed line is shared (TM.System1.Line).  The verdict that the arithmetic computes is fixed here (`verdict1`, the table of
the arithmetic layers); the glue asks System 1's checker to agree with it.

Data: TM.Q4Data, generated from the frozen JSON files whose sha256 it records; the full veto is the joint paper's
(Models.Qwen3_4B, copied unchanged).

Changes from version 1.2 (kept in versions/Interface_1_2.lean.txt):
9. The margin of v40: K40 = 109727/10 (it was 116107/10).  In the joint paper's form of the veto condition, the smallest
   margin of v40 over the host's stored rows is 10,972.75 (row 151643; the look-up design's veto check); 11,610.7 was a margin in a
   different error model.  The frozen layers pass with the new value.
10. After P every column of a MARK row outside the anchors, the interface and the parse's own columns holds 0
   (`ParseRow.rest`): layer 10's record units read the copy columns with large weights, and the norm budget after L needs it.
11. Two host facts on the rows of tokens other than MARK, YES and GIVEN (`HostFacts.srcMax`, `HostFacts.thrOrd`): the 60
   source columns of the copy head are at most 6 rho in size (the column maxima: at most 5.37 rho over the host's table), and
   every entry is at least the joint table certificate's threshold of its column (not zeroed).
12. The key-value groups of the host's attention: head h reads group h / 4 (`HostFacts.grp`, `grp4`), as Qwen3 does.
13. MARK's input row, bit for bit: 1.0 at the ten anchors, +0 elsewhere (`HostFacts.mark`).

Changes from version 1.1 (kept in versions/Interface_1_1.lean.txt):
7. Thresholds in the host facts: every entry of a plain row is at least, in size, the joint table certificate's threshold of
   its column, with the 101 reserved columns at 0 (`PlainRow.thr`, `Q4.tqZ`).  This is the condition `TableOK` asks
   (NetSem2.Compose); the silence of an attention head at a plain row needs it.
8. After P, on a line the interface does not hold, a slot with the name flag has its HASNAME flag (`ParseMalformed.nameHas`):
   layer 12's erasure sums HASNAME_s - name.s over the slots, which detects a missing name only if no term is negative.
Facts about the host that only one lemma uses are not part of the interface: the owner of that lemma proves it under them, and
the final theorem for the real file carries them (the class gates of the parse; the certificates of the host's layers for (V)).

Changes from version 1.0 (kept in versions/Interface_1_0.lean.txt):
1. Signed slot codes: a name slot holds (2 b - 1) 2^-14 for each bit b of its name's code word, an empty slot 0 (`sv`).
2. DB and DV as the layers write them: phase B writes them only on a line that defines a name (gated by DF), so the payload
   clause of 1.0 stands unchanged.
3. V1 and V2 as the layers write them: phase B writes V1 = 0 on a relation and V2 = 0 off // and %, so 1.0's `lineV1` and
   `lineV2` stand unchanged (the arithmetic layers' design confirms that its verdict on a relation reads neither).
4. The host facts at the rows of tokens other than MARK (`PlainRow`, `HostFacts`): every entry finite, at most 2^20, not -0, 0
   or at least 2^-126 in size; the full veto with the margin Kn / 2^65; the margin 39,000 at YES and GIVEN; v40 with the margin
   11,610.7 at every row but those of MARK, YES and GIVEN.  `HostFacts` is a hypothesis of (P), (L), (G) and of the glue;
   `LookOK` says that every row but a MARK's is plain after L.
5. The line that the interface does not hold: after L only wf = 0 and every interface code 0 or 2^-14 (the arithmetic layers' invariant
   (i); its invariant (vi) is `LookRow`'s anchors, veto, arith, fin and budget) (`MalformedCodes`); after P the parse leaves wf
   (which holds the parse's WS there) at 0 or in a state that layer 12 erases, with the HASNAME flags (`ParseMalformed`).
   A line the interface holds keeps wf = 2^-14 after P, and its HASNAME flags mark its name slots.  The final wf and minus
   flags exist only after layer 12 (the look-up layers' phase B).
6. The look-up read is strict (`lookRead1`, the vacuity attack's note 5): found and digit bits exactly 0 give none, exactly
   2^-14 with digit bits exactly 0 or 2^-14 give the value, anything else gives 10^9, a value that no look-up has.
-/
import TM.Statement
import TM.Q4Data
import TM.System1.Line
import Cert.Sound
import Models.Qwen3_4B.P

open NetSem NetSem2 TM.System1

namespace TM

/-! ## 1. The host's sizes, the names, the format of the real file -/

/-- Qwen3-4B: vocabulary, width, query heads, key-value groups, half the head size, hidden units -/
abbrev Vq : ℕ := 151936
abbrev dq : ℕ := 2560
abbrev Hq : ℕ := 32
abbrev Gq : ℕ := 8
abbrev mq : ℕ := 64
abbrev Fq : ℕ := 9728

/-- a name: its index in the frozen list of 474 names (alphabet.json) -/
abbrev Nm : Type := Fin 474

/-- the format of the real file: the four new tokens of FORMAT.md 1.0 and, as line breaks, the nine break tokens.  For every
verdict and every record this is the same as FORMAT.md's "every token whose text ends with a line feed": a line that is
approved or accepted stands behind one of the nine and contains no line feed, so both rules cut it at the same place; every
other line gets NO under both. -/
def q4 : Format Vq where
  MARK := ⟨Q4.markId, by decide⟩
  YES := ⟨Q4.yesId, by decide⟩
  NO := ⟨Q4.noId, by decide⟩
  GIVEN := ⟨Q4.givenId, by decide⟩
  brk t := decide (t.val ∈ Q4.breakIds)
  distinct := by decide

/-! ## 2. A parsed line, as the interface holds it -/

/-- the forms, in the order of the interface's form flags: given, product, exact division, // (Q, R), % (R, Q), sum, <, >, = -/
inductive Form
  | given
  | product
  | exact
  | quot
  | rem
  | sum
  | lt
  | gt
  | eq
  deriving DecidableEq

/-- the index of a form among the form flags -/
def Form.idx : Form → ℕ
  | .given => 0
  | .product => 1
  | .exact => 2
  | .quot => 3
  | .rem => 4
  | .sum => 5
  | .lt => 6
  | .gt => 7
  | .eq => 8

/-- the form of a parsed line -/
def lineForm : Line Nm → Form
  | .given .. => .given
  | .product .. => .product
  | .exactDiv .. => .exact
  | .divRem .. => .quot
  | .remDiv .. => .rem
  | .sum .. => .sum
  | .less .. => .lt
  | .greater .. => .gt
  | .equal .. => .eq

/-- the first NAME of a line (slot 0) -/
def lineX : Line Nm → Nm
  | .given x _ => x
  | .product x _ _ _ => x
  | .exactDiv x _ _ _ => x
  | .divRem x _ _ _ _ => x
  | .remDiv x _ _ _ _ => x
  | .sum x _ _ _ => x
  | .less x _ => x
  | .greater x _ => x
  | .equal x _ => x

/-- the operands of a line from left to right (slots 1, 2, ...) -/
def lineOps : Line Nm → List (Operand Nm)
  | .given _ _ => []
  | .product _ a b _ => [a, b]
  | .exactDiv _ a b _ => [a, b]
  | .divRem _ a b _ _ => [a, b]
  | .remDiv _ a b _ _ => [a, b]
  | .sum _ p more _ => p :: more.map Prod.snd
  | .less _ a => [a]
  | .greater _ a => [a]
  | .equal _ y => [.name y]

/-- slot s of a line: slot 0 the first NAME, slots 1 to 13 the operands; none: unused -/
def lineSlot (L : Line Nm) (s : Fin 14) : Option (Operand Nm) :=
  if s.val = 0 then some (.name (lineX L)) else (lineOps L)[s.val - 1]?

/-- the minus flag of slot s: the sign in front of a sum's part s (s >= 2) is ␣- -/
def lineMinus (L : Line Nm) (s : Fin 14) : Bool :=
  match L with
  | .sum _ _ more _ => decide (2 ≤ s.val) && decide ((more[s.val - 2]?).map Prod.fst = some Sign.minus)
  | _ => false

/-- V1: the value after the last ␣= (the quotient after //, the remainder after %); 0 for a relation (the parse writes 0 there) -/
def lineV1 : Line Nm → ℕ
  | .given _ v => v
  | .product _ _ _ v => v
  | .exactDiv _ _ _ v => v
  | .divRem _ _ _ q _ => q
  | .remDiv _ _ _ r _ => r
  | .sum _ _ _ v => v
  | _ => 0

/-- V2: the second value of // (the remainder) and of % (the quotient); 0 otherwise -/
def lineV2 : Line Nm → ℕ
  | .divRem _ _ _ _ r => r
  | .remDiv _ _ _ _ q => q
  | _ => 0

/-- the name a line defines and the value it gives it: the first NAME and V1, for every form but the relations -/
def lineDefines (L : Line Nm) : Option (Nm × ℕ) :=
  match L with
  | .less .. => none
  | .greater .. => none
  | .equal .. => none
  | _ => some (lineX L, lineV1 L)

/-- the names a line uses, slot by slot (the first NAME first) -/
def lineUses (L : Line Nm) : List Nm :=
  (List.finRange 14).filterMap fun s => match lineSlot L s with
    | some (.name n) => some n
    | _ => none

/-- the lines the interface can hold: every number and value below 10^9, a sum of at least two parts, at most 13 operands -/
def lineOk (L : Line Nm) : Bool :=
  (lineOps L).all (fun o => match o with | .num k => decide (k < 10 ^ 9) | .name _ => true) &&
    decide (lineV1 L < 10 ^ 9) && decide (lineV2 L < 10 ^ 9) &&
    (decide (lineForm L ≠ .sum) || decide (2 ≤ (lineOps L).length)) && decide ((lineOps L).length ≤ 13)

/-- the parsed line as the interface holds it: the parse's line if the interface can hold it, otherwise none (wf = 0) -/
def okParse (parse : List (Fin Vq) → Option (Line Nm)) (l : List (Fin Vq)) : Option (Line Nm) :=
  (parse l).filter lineOk

/-- the look-up of every name slot on the records rs (none for a slot without a name) -/
def lookups {Env : Type} (R : RuleSystem Vq Nm ℕ Env) (rs : List (Record Vq)) (L : Line Nm) : Fin 14 → Option ℕ :=
  fun s => match lineSlot L s with
    | some (.name n) => R.lookup rs n
    | _ => none

/-- the look-ups at the position p of a text: those of the line of p, if the interface holds it -/
def lookupsAt {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) {T : ℕ}
    (ts : Fin T → Fin Vq) (p : ℕ) : Fin 14 → Option ℕ :=
  match okParse parse (lineAt q4 ts p) with
  | some L => lookups R (recordsBefore q4 ts p) L
  | none => fun _ => none

/-- **the verdict the arithmetic computes** (the arithmetic layers' table), from the line the interface holds and the look-ups: with
val(s) the number of slot s, or the looked-up value of its name; fresh = the first NAME has no record; names = every later name
slot has a record:
GIVEN for a given line with fresh; YES for product (fresh, names, A B = V1), exact division (fresh, names, B ≠ 0, V1 B = A),
// (fresh, names, V2 < B, A = V1 B + V2), % (fresh, names, V1 < B, A = V2 B + V1), sum (fresh, names, the signed sum of the
parts = V1 in the integers), and the relations (the first NAME has a record, names, the relation holds), where A and B are
slots 1 and 2; NO otherwise, and NO for a line the interface does not hold. -/
def verdict1 (pl : Option (Line Nm)) (lk : Fin 14 → Option ℕ) : Verdict :=
  match pl with
  | none => .no
  | some L =>
    let val : Fin 14 → ℕ := fun s => match lineSlot L s with
      | some (.num k) => k
      | some (.name _) => (lk s).getD 0
      | none => 0
    let fresh : Bool := (lk 0).isNone
    let names : Bool := (List.finRange 14).all fun s =>
      decide (s.val = 0) || (match lineSlot L s with | some (.name _) => (lk s).isSome | _ => true)
    let sumZ : ℤ := ((List.finRange 14).filter fun s => decide (1 ≤ s.val)).foldl
      (fun z s => if lineMinus L s then z - (val s : ℤ) else z + (val s : ℤ)) 0
    let yesIf (b : Bool) : Verdict := if b then .yes else .no
    match L with
    | .given .. => if fresh then .given else .no
    | .product .. => yesIf (fresh && names && decide (val 1 * val 2 = lineV1 L))
    | .exactDiv .. => yesIf (fresh && names && decide (val 2 ≠ 0) && decide (lineV1 L * val 2 = val 1))
    | .divRem .. => yesIf (fresh && names && decide (lineV2 L < val 2) && decide (val 1 = lineV1 L * val 2 + lineV2 L))
    | .remDiv .. => yesIf (fresh && names && decide (lineV1 L < val 2) && decide (val 1 = lineV2 L * val 2 + lineV1 L))
    | .sum .. => yesIf (fresh && names && decide (sumZ = (lineV1 L : ℤ)))
    | .less .. => yesIf (!fresh && names && decide (val 0 < val 1))
    | .greater .. => yesIf (!fresh && names && decide (val 1 < val 0))
    | .equal .. => yesIf (!fresh && names && decide (val 0 = val 1))

/-! ## 3. Columns and codes -/

/-- the value of column c of a row (0 for a column out of range) -/
noncomputable def at' (r : Fin dq → B16) (c : ℕ) : ℝ := if h : c < dq then (r ⟨c, h⟩).val else 0

/-- a code: z 2^-14 for the bit z -/
noncomputable def cv (b : Bool) : ℝ := if b then (2 : ℝ) ^ (-14 : ℤ) else 0

/-- a signed code (the slot codes): +2^-14 for the bit 1, -2^-14 for the bit 0 -/
noncomputable def sv (b : Bool) : ℝ := if b then (2 : ℝ) ^ (-14 : ℤ) else -(2 : ℝ) ^ (-14 : ℤ)

/-- a payload code: z 2^-6 for the bit z -/
noncomputable def pv (b : Bool) : ℝ := if b then (2 : ℝ) ^ (-6 : ℤ) else 0

/-- bit k of digit j (weight 10^j) of a whole number -/
def bcd (n : ℕ) (j : Fin 9) (k : Fin 4) : Bool := (n / 10 ^ j.val % 10).testBit k.val

/-- bit b of the code word of a name -/
def codeBit (n : Nm) (b : Fin 22) : Bool := (Q4.nameCode.getD n.val []).getD b.val false

/-- the columns (TM.Q4Data, from compiler/layout.json and compiler/layout_b.json) -/
def cWF : ℕ := Q4.colWF
def cForm (f : Form) : ℕ := Q4.colForm.getD f.idx 0
def cName (s : Fin 14) : ℕ := Q4.colName.getD s.val 0
def cNumber (s : Fin 14) : ℕ := Q4.colNumber.getD s.val 0
def cFound (s : Fin 14) : ℕ := Q4.colFound.getD s.val 0
def cMinus (s : Fin 14) : ℕ := Q4.colMinus.getD s.val 0
def cBit (s : Fin 14) (j : Fin 9) (k : Fin 4) : ℕ := (Q4.colBit.getD s.val []).getD (4 * j.val + k.val) 0
def cV1 (j : Fin 9) (k : Fin 4) : ℕ := Q4.colV1.getD (4 * j.val + k.val) 0
def cV2 (j : Fin 9) (k : Fin 4) : ℕ := Q4.colV2.getD (4 * j.val + k.val) 0
def cCode (s : Fin 14) (b : Fin 22) : ℕ := (Q4.colSlotCode.getD s.val []).getD b.val 0
def cDF : ℕ := Q4.colDF
def cDB (b : Fin 22) : ℕ := Q4.colDB.getD b.val 0
def cDV (j : Fin 9) (k : Fin 4) : ℕ := Q4.colDV.getD (4 * j.val + k.val) 0
/-- the parse's flag HASNAME_s (slots 1..13): the place of slot s holds a token that is not part of the skeleton -/
def cHas (s : Fin 14) : ℕ := Q4.colHasName.getD s.val 0

/-- the interface proper: wf, the form flags, the slot flags (name, number, found, minus) and the BCD bits of the slots, of V1
and of V2 (640 columns) -/
def ifaceCols : List ℕ :=
  [Q4.colWF] ++ Q4.colForm ++ Q4.colName ++ Q4.colNumber ++ Q4.colFound ++ (Q4.colMinus.drop 2) ++ Q4.colBit.flatten ++
    Q4.colV1 ++ Q4.colV2

/-- the columns the parse fills besides the interface proper: the slot codes, the record payload and the HASNAME flags -/
def parseOnlyCols : List ℕ := Q4.colSlotCode.flatten ++ [Q4.colDF] ++ Q4.colDB ++ Q4.colDV ++ Q4.colHasName.drop 1

/-! ## 4. What a MARK row holds -/

/-- the interface codes of the line L with the look-ups lk (after the parse every look-up reads as absent) -/
structure IfaceCodes (L : Line Nm) (lk : Fin 14 → Option ℕ) (r : Fin dq → B16) : Prop where
  wf : at' r cWF = cv true
  form : ∀ f, at' r (cForm f) = cv (decide (lineForm L = f))
  name : ∀ s, at' r (cName s) = cv (match lineSlot L s with | some (.name _) => true | _ => false)
  number : ∀ s, at' r (cNumber s) = cv (match lineSlot L s with | some (.num _) => true | _ => false)
  found : ∀ s, at' r (cFound s) = cv (match lineSlot L s with | some (.name _) => (lk s).isSome | _ => false)
  minus : ∀ s, 2 ≤ s.val → at' r (cMinus s) = cv (lineMinus L s)
  bit : ∀ s j k, at' r (cBit s j k) = cv (match lineSlot L s with
    | some (.num n) => bcd n j k
    | some (.name _) => bcd ((lk s).getD 0) j k
    | none => false)
  v1 : ∀ j k, at' r (cV1 j k) = cv (bcd (lineV1 L) j k)
  v2 : ∀ j k, at' r (cV2 j k) = cv (bcd (lineV2 L) j k)

/-- the value of digit j of slot s that a row's BCD bits give -/
noncomputable def digitAt (r : Fin dq → B16) (s : Fin 14) (j : Fin 9) : ℕ :=
  ((List.finRange 4).filter fun k => decide (at' r (cBit s j k) ≠ 0)).foldl (fun a k => a + 2 ^ k.val) 0

/-- **the codes of a line that the interface does not hold, after the look-up** (layer 12): wf 0 and every interface code 0
or 2^-14 (the arithmetic layers' invariant (i); with wf = 0 the arithmetic writes nothing and answers NO for every such pattern, the arithmetic layers'
wf guard) -/
structure MalformedCodes (r : Fin dq → B16) : Prop where
  wf : at' r cWF = 0
  bits : ∀ c ∈ ifaceCols, at' r c = 0 ∨ at' r c = cv true

/-- **the codes of a line that the interface does not hold, after the parse** (layer 9): every interface code and every HASNAME
flag 0 or 2^-14; no found flag (the look-up writes them) and no digit bit of a slot with the name flag; every slot s >= 1 with
the name flag has its HASNAME flag; and wf (which holds the parse's WS) 0, or in a state that layer 12 erases: slot 0 holds no
name, or some slot s >= 1 whose place holds a token outside the skeleton (HASNAME_s) holds no name -/
structure ParseMalformed (r : Fin dq → B16) : Prop where
  bits : ∀ c ∈ ifaceCols, at' r c = 0 ∨ at' r c = cv true
  has : ∀ s : Fin 14, 1 ≤ s.val → at' r (cHas s) = 0 ∨ at' r (cHas s) = cv true
  found : ∀ s, at' r (cFound s) = 0
  nameBits : ∀ s j k, at' r (cName s) ≠ 0 → at' r (cBit s j k) = 0
  nameHas : ∀ s : Fin 14, 1 ≤ s.val → at' r (cName s) ≠ 0 → at' r (cHas s) ≠ 0
  wf : at' r cWF = 0 ∨ at' r (cName 0) = 0 ∨ ∃ s : Fin 14, 1 ≤ s.val ∧ at' r (cHas s) ≠ 0 ∧ at' r (cName s) = 0

/-- the norm budget of a MARK row: the squares of its entries outside the anchors add up to at most 0.0356 (so that every
normalised entry is exactly 16 times the entry; the design of the arithmetic layers) -/
noncomputable def normRest (r : Fin dq → B16) : ℝ := ∑ c : Fin dq, if c.val ∈ Q4.anchors then 0 else (r c).val ^ 2

/-- **a MARK row after the parse** (layer 9), for the line pl the interface holds (none: it holds none): the anchors hold 1;
for a line it holds, the codes of the line stand in the interface with wf = 2^-14 and every look-up absent, and the HASNAME flags
mark its name slots; for a line it does not hold, `ParseMalformed`; the slot codes hold the signed code words of the name slots
and 0 elsewhere, and the payload the record (DF, the defined name's code word, the defined value in BCD) at 2^-6; for a line the
interface does not hold, every slot holds either no name and an empty code or the name flag and some name's signed code word,
and the payload holds codes 0 or 2^-6; POOL_A and the veto support hold 0; the norm budget holds; every other column holds 0 -/
structure ParseRow (pl : Option (Line Nm)) (r : Fin dq → B16) : Prop where
  fin : ∀ c, (r c).fin
  anchors : ∀ a ∈ Q4.anchors, at' r a = 1
  codes : match pl with
    | some L => IfaceCodes L (fun _ => none) r ∧
        ∀ s : Fin 14, 1 ≤ s.val → at' r (cHas s) = cv (match lineSlot L s with | some (.name _) => true | _ => false)
    | none => ParseMalformed r
  slotCode : ∀ s, match pl with
    | some L => ∀ b, at' r (cCode s b) = (match lineSlot L s with | some (.name n) => sv (codeBit n b) | _ => 0)
    | none => (at' r (cName s) = 0 ∧ ∀ b, at' r (cCode s b) = 0) ∨
        (at' r (cName s) = cv true ∧ ∃ n : Nm, ∀ b, at' r (cCode s b) = sv (codeBit n b))
  payload : match pl with
    | some L =>
      at' r cDF = pv (lineDefines L).isSome ∧
      (∀ b, at' r (cDB b) = pv (match lineDefines L with | some (n, _) => codeBit n b | none => false)) ∧
      (∀ j k, at' r (cDV j k) = pv (match lineDefines L with | some (_, v) => bcd v j k | none => false))
    | none => ∀ c ∈ [Q4.colDF] ++ Q4.colDB ++ Q4.colDV, at' r c = 0 ∨ at' r c = pv true
  pool : ∀ c ∈ Q4.colPoolA, at' r c = 0
  veto : ∀ c ∈ Q4.vetoSupport, at' r c = 0
  budget : normRest r ≤ 356 / 10000
  rest : ∀ c : Fin dq, c.val ∉ Q4.anchors → c.val ∉ ifaceCols → c.val ∉ parseOnlyCols → (r c).val = 0

/-- **a MARK row after the look-up** (layer 12), for the line pl the interface holds and its look-ups lk: the anchors hold 1;
the codes of the line with the look-ups stand in the interface (every looked-up value below 10^9), or `MalformedCodes` for a
line it does not hold; the veto support and the arithmetic's 320 columns hold 0; the norm budget holds (so every entry is at
most 2^56: the arithmetic layers' invariant (vi)) -/
structure LookRow (pl : Option (Line Nm)) (lk : Fin 14 → Option ℕ) (r : Fin dq → B16) : Prop where
  fin : ∀ c, (r c).fin
  anchors : ∀ a ∈ Q4.anchors, at' r a = 1
  codes : match pl with
    | some L => IfaceCodes L lk r
    | none => MalformedCodes r
  small : ∀ s v, lk s = some v → v < 10 ^ 9
  veto : ∀ c ∈ Q4.vetoSupport, at' r c = 0
  arith : ∀ c ∈ Q4.colArith, at' r c = 0
  budget : normRest r ≤ 356 / 10000

/-! ## 5. The file and its streams -/

variable (host : Net Vq dq Hq Gq mq Fq) (base : ℝ)

/-- the input row of a token, with the new rows rowE for the new tokens -/
def inRow (rowE : Fin Vq → Fin dq → B16) (t : Fin Vq) : Fin dq → B16 := if q4.isNew t then rowE t else host.emb t

/-- the input rows of a text -/
def inRows (rowE : Fin Vq → Fin dq → B16) {T : ℕ} (ts : Fin T → Fin Vq) : Fin T → Fin dq → B16 :=
  fun j => inRow host rowE (ts j)

/-- the stream after a list of layers -/
def runLayers (K : Kernel) (Ls : List (Layer dq Hq Gq mq Fq)) {T : ℕ} (x : Fin T → Fin dq → B16) : Fin T → Fin dq → B16 :=
  Ls.foldl (fun y L => K.layer host.grp L y) x

/-- the network from the input of the host's first layer on: the host's layers and final norm, the file's head rows -/
def tailNet (rowH : Fin Vq → Fin dq → B16) : Net Vq dq Hq Gq mq Fq :=
  { host with head := fun t => if q4.isNew t then rowH t else host.head t }

/-- **the true-marks file**: its added layers in their groups, and the new input and head rows -/
structure TMFile where
  parseL : List (Layer dq Hq Gq mq Fq)
  lookL : List (Layer dq Hq Gq mq Fq)
  arithL : List (Layer dq Hq Gq mq Fq)
  rowE : Fin Vq → Fin dq → B16
  rowH : Fin Vq → Fin dq → B16

/-- the file as a `File` of the statement: the added layers in order -/
def TMFile.file (tf : TMFile) : File Vq dq Hq Gq mq Fq := ⟨tf.parseL ++ tf.lookL ++ tf.arithL, tf.rowE, tf.rowH⟩

/-! ## 6. The host facts at the rows of tokens other than MARK -/

/-- the full veto: the joint paper's certified veto of Qwen3-4B (`Models.Qwen3_4B.vq`, 338 nonzero entries, the read layer's
"veto") -/
noncomputable def vetoFull : Fin dq → ℝ := Cert.vecV Models.Qwen3_4B.vq dq

/-- the sparse veto v40: the full veto on the 40 columns of builder/sparse_veto_40.json, 0 elsewhere -/
noncomputable def veto40 (c : Fin dq) : ℝ := if c.val ∈ Q4.v40Cols then vetoFull c else 0

/-- the margin of the full veto at the rows of the file: half the table certificate's margin, Kn / 2^65 = 24,986.6 -/
noncomputable def Kv : ℝ := (Models.Qwen3_4B.Kn : ℝ) / 2 ^ 65

/-- the margin of the full veto at the rows of YES and GIVEN (39,138.9 there; the check of the row) -/
noncomputable def Kyes : ℝ := 39000

/-- the margin of v40 at every row but those of MARK, YES and GIVEN: 10,972.7 (in the veto condition's form, the host's
stored rows give at least 10,972.75; the look-up design's veto check) -/
noncomputable def K40 : ℝ := 109727 / 10

/-- the joint paper's veto condition (NetSem2.VetoOK) at one row, with the host's eps = 10^-6:
sum_c v_c r_c + (sum_c |v_c r_c|) / 100 <= -K rho(r) -/
def VetoMargin (v : Fin dq → ℝ) (K : ℝ) (r : Fin dq → B16) : Prop :=
  ∑ c, v c * (r c).val + (∑ c, |v c * (r c).val|) / 100 ≤ -K * rho (1 / 1000000) r

/-- the thresholds of the host facts: the joint table certificate's column thresholds, 0 on the 101 reserved columns -/
def thrZ : Fin dq → B16 := Cert.rowE Q4.tqZ dq

/-- **a plain row** (a row of a token other than MARK): every entry finite, at most 2^20 in size, not -0, and 0 or at least
2^-126 in size (the host fact (q1)); the full veto with the margin Kv (the host fact (q2)); every entry at least its column's
threshold in size (the joint paper's `TableOK`) -/
structure PlainRow (r : Fin dq → B16) : Prop where
  fin : ∀ c, (r c).fin
  size : ∀ c, |(r c).val| ≤ 2 ^ 20
  zero : ∀ c, (r c).val ≠ 0 ∨ r c = 0#16
  normal : ∀ c, (r c).val = 0 ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |(r c).val|
  veto : VetoMargin vetoFull Kv r
  thr : ∀ c, |(thrZ c).val| ≤ |(r c).val|

/-- the key-value group of each query head: head h reads group h / 4 (Qwen3's 32 query heads in 8 groups) -/
def grp4 : Fin Hq → Fin Gq := fun h => ⟨h.val / 4, by have h1 : h.val < 32 := h.isLt; show h.val / 4 < 8; omega⟩

/-- **the host facts**, a certificate about the host's table and the file's new rows, shared by (P), (L) and (G): every input
row but MARK's is plain; the rows of YES and GIVEN keep the full veto with the margin Kyes; every input row but those of MARK,
YES and GIVEN keeps v40 with the margin K40, has its entries in the 60 source columns of the copy head (column 17, DF, DB, DV)
at most 6 rho in size, and has every entry at least the joint table certificate's threshold of its column; the host's heads
read the groups h / 4; MARK's input row is 1.0 (bf16 bits 16256) at the ten anchors and +0 elsewhere -/
structure HostFacts (rowE : Fin Vq → Fin dq → B16) : Prop where
  plain : ∀ t, t ≠ q4.MARK → PlainRow (inRow host rowE t)
  yes : ∀ t, (t = q4.YES ∨ t = q4.GIVEN) → VetoMargin vetoFull Kyes (inRow host rowE t)
  v40 : ∀ t, t ≠ q4.MARK → t ≠ q4.YES → t ≠ q4.GIVEN → VetoMargin veto40 K40 (inRow host rowE t)
  srcMax : ∀ t, t ≠ q4.MARK → t ≠ q4.YES → t ≠ q4.GIVEN → ∀ c ∈ 17 :: Q4.colDF :: (Q4.colDB ++ Q4.colDV),
    |at' (inRow host rowE t) c| ≤ 6 * rho (1 / 1000000) (inRow host rowE t)
  thrOrd : ∀ t, t ≠ q4.MARK → t ≠ q4.YES → t ≠ q4.GIVEN → ∀ c : Fin dq,
    |(Cert.rowE Models.Qwen3_4B.tq dq c).val| ≤ |(inRow host rowE t c).val|
  grp : host.grp = grp4
  mark : ∀ c : Fin dq, rowE q4.MARK c = if c.val ∈ Q4.anchors then 16256#16 else 0#16

/-! ## 7. The predicates between the groups -/

variable {Env : Type}

/-- **ParseOK** on a text (the stream x after the parse): every MARK row is the `ParseRow` of the line the interface holds,
every other row is its token's input row -/
structure ParseOK (parse : List (Fin Vq) → Option (Line Nm)) (rowE : Fin Vq → Fin dq → B16) {T : ℕ} (ts : Fin T → Fin Vq)
    (x : Fin T → Fin dq → B16) : Prop where
  marks : ∀ j, ts j = q4.MARK → ParseRow (okParse parse (lineAt q4 ts j.val)) (x j)
  others : ∀ j, ts j ≠ q4.MARK → x j = inRow host rowE (ts j)

/-- **LookOK** on a text (the stream x after the look-up): every MARK row is the `LookRow` of the line the interface holds
and its look-ups on the records before it; every row of a token other than MARK, YES and GIVEN is its input row; a YES or
GIVEN row is its input row outside the 60 copy columns, and holds finite values at most 2^-8 in size in them; every row but a
MARK's is plain -/
structure LookOK (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) (rowE : Fin Vq → Fin dq → B16)
    {T : ℕ} (ts : Fin T → Fin Vq) (x : Fin T → Fin dq → B16) : Prop where
  marks : ∀ j, ts j = q4.MARK → LookRow (okParse parse (lineAt q4 ts j.val)) (lookupsAt parse R ts j.val) (x j)
  plain : ∀ j, ts j ≠ q4.MARK → ts j ≠ q4.YES → ts j ≠ q4.GIVEN → x j = inRow host rowE (ts j)
  verdicts : ∀ j, (ts j = q4.YES ∨ ts j = q4.GIVEN) → ∀ c : Fin dq,
    (c.val ∉ Q4.colCopy → x j c = inRow host rowE (ts j) c) ∧
    (c.val ∈ Q4.colCopy → (x j c).fin ∧ |(x j c).val| ≤ (2 : ℝ) ^ (-8 : ℤ))
  plainRows : ∀ j, ts j ≠ q4.MARK → PlainRow (x j)

/-- the mark vector u_v of a verdict: +63 on its positive support, -63 on its negative support, 0 elsewhere
(compiler/mark_vectors.json) -/
def uVec (v : Verdict) (c : Fin dq) : ℤ :=
  let (pos, neg) : List ℕ × List ℕ := match v with
    | .yes => (Q4.uPosYES, Q4.uNegYES)
    | .no => (Q4.uPosNO, Q4.uNegNO)
    | .given => (Q4.uPosGIVEN, Q4.uNegGIVEN)
  if c.val ∈ pos then 63 else if c.val ∈ neg then -63 else 0

/-- the joint paper's `Held` (NetSem.Orig), word for word: every entry at every position finite and at most X in size, the row
at p equal to u 2^eZ on the support of u and at most Y in size off it -/
structure MarkHeld {T : ℕ} (x : Fin T → Fin dq → B16) (p : Fin T) (u : Fin dq → ℤ) (eZ : ℤ) (X Y : ℝ) : Prop where
  all : ∀ j c, (x j c).fin ∧ |(x j c).val| ≤ X
  on : ∀ c, u c ≠ 0 → (x p c).val = (u c : ℝ) * (2 : ℝ) ^ eZ
  off : ∀ c, u c = 0 → |(x p c).val| ≤ Y

/-- **DecideOK** at the position p for the verdict v (the stream at the input of the host's first layer): `Held` with u_v,
the exponent 49, every entry at most 63 2^49 + 2^20, and at most 2^35 off the support at p -/
def DecideOK (v : Verdict) {T : ℕ} (x : Fin T → Fin dq → B16) (p : Fin T) : Prop :=
  MarkHeld x p (uVec v) (Q4.markExp : ℤ) (63 * 2 ^ 49 + 2 ^ 20) ((2 : ℝ) ^ (35 : ℤ))

/-! ## 8. The four lemmas, as propositions about one layer group each -/

/-- **(P)**: given the host facts, on every text of the shape, the reading and parse layers Ps (layers 1-9) leave ParseOK -/
def LemmaP (parse : List (Fin Vq) → Option (Line Nm)) (Ps : List (Layer dq Hq Gq mq Fq))
    (rowE : Fin Vq → Fin dq → B16) : Prop :=
  HostFacts host rowE →
  ∀ K : Kernel, KernelRules K base host → ∀ (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts →
    ParseOK host parse rowE ts (runLayers host K Ps (inRows host rowE ts))

/-- **(L), the look-up lemma**: given the host facts, for a rule system whose records are the parse's defined names and values,
which approves or accepts only lines the interface holds, and which defines a name once: on every text of the shape whose records
the checker made, the record copy, look-up and conversion layers Ls (layers 10-12) turn every stream with ParseOK into one with
LookOK.  A record is made only through DF: a line that defines no name leaves no record. -/
def LemmaL (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) (Ls : List (Layer dq Hq Gq mq Fq))
    (rowE : Fin Vq → Fin dq → B16) : Prop :=
  HostFacts host rowE →
  (∀ l, R.defines l = (parse l).bind lineDefines) →
  (∀ rs l, R.check rs l ≠ .no → (okParse parse l).isSome) →
  R.DefinesOnce →
  ∀ K : Kernel, KernelRules K base host → ∀ (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts →
    R.Made (recordsBefore q4 ts T) → ∀ x, ParseOK host parse rowE ts x →
      LookOK host parse R rowE ts (runLayers host K Ls x)

/-- **(G)**: given the host facts, on every text of the shape that ends in a MARK p, the arithmetic layers As (layers 13-15)
turn every stream with LookOK into one with DecideOK at p for the verdict of p's line and look-ups -/
def LemmaG (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) (As : List (Layer dq Hq Gq mq Fq))
    (rowE : Fin Vq → Fin dq → B16) : Prop :=
  HostFacts host rowE →
  ∀ K : Kernel, KernelRules K base host → ∀ (T : ℕ) (ts : Fin T → Fin Vq) (p : Fin T), p.val + 1 = T → Shape q4 ts →
    ts p = q4.MARK → ∀ x, LookOK host parse R rowE ts x →
      DecideOK (verdict1 (okParse parse (lineAt q4 ts p.val)) (lookupsAt parse R ts p.val)) (runLayers host K As x) p

/-- **(V)**: whatever the stream at the input of the host's first layer, if it holds DecideOK at p for v, the logits at p
decide the token of v with the gap g -/
def LemmaV (rowH : Fin Vq → Fin dq → B16) (g : ℝ) : Prop :=
  ∀ K : Kernel, KernelRules K base host → ∀ (T : ℕ) (x : Fin T → Fin dq → B16) (p : Fin T) (v : Verdict), T ≤ 4096 →
    DecideOK v x p → Decides (K.tail (tailNet host rowH) x p) (q4.tok v) g

/-! ## 9. The glue, as propositions (proven in TM.Glue) -/

/-- the i-th look-up read strictly from a row after the look-up layers (the vacuity attack's note 5): the i-th slot whose name
flag is exactly 2^-14; none when its found flag and all its digit bits are exactly 0; the number its BCD digits give when its
found flag is exactly 2^-14, every digit bit is exactly 0 or 2^-14 and every digit is at most 9; and 10^9 otherwise, a value that
no look-up of a line the interface holds has (every such value is below 10^9) -/
noncomputable def lookRead1 (i : ℕ) (r : Fin dq → B16) : Option ℕ :=
  match ((List.finRange 14).filter fun s => decide (at' r (cName s) = cv true))[i]? with
  | none => none
  | some s =>
    if at' r (cFound s) = 0 ∧ ∀ j k, at' r (cBit s j k) = 0 then none
    else if at' r (cFound s) = cv true ∧ (∀ j k, at' r (cBit s j k) = 0 ∨ at' r (cBit s j k) = cv true) ∧
        ∀ j, digitAt r s j ≤ 9 then
      some (∑ j : Fin 9, 10 ^ j.val * digitAt r s j)
    else some (10 ^ 9)

/-- the compiled file of System 1: the file, its look-up results after layer `lookDepth` (read by `lookRead1`), its gap -/
noncomputable def compiled1 (tf : TMFile) (g : ℝ) : Compiled Vq dq Hq Gq mq Fq ℕ :=
  ⟨tf.file, tf.parseL.length + tf.lookL.length, lookRead1, g⟩

/-- the compiler that accepts exactly the rule system R1, with the file tf and the gap g -/
noncomputable def compiler1 (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) : Compiler Vq dq Hq Gq mq Fq Nm ℕ Env :=
  ⟨fun R => by classical exact if R = R1 then some (compiled1 tf g) else none⟩

/-- the facts of System 1 that the glue uses, for a rule system R1 and its parse: its records and names are the parse's, it
approves or accepts only lines the interface holds, its verdict is `verdict1` -/
structure System1Facts (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) : Prop where
  defines : ∀ l, R1.defines l = (parse l).bind lineDefines
  uses : ∀ l, R1.uses l = ((okParse parse l).map lineUses).getD []
  check : ∀ rs l, R1.check rs l = verdict1 (okParse parse l)
    (match okParse parse l with | some L => lookups R1 rs L | none => fun _ => none)
  once : R1.DefinesOnce
  by_name : R1.ByName

/-- **glue, look-up**: the host facts, (P) and (L) for the file's groups and the facts of System 1 give Statement.lean's look-up
lemma for the compiler of System 1, with one full pass for each new token -/
def GlueLookUp (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) : Prop :=
  HostFacts host tf.rowE → LemmaP host base parse tf.parseL tf.rowE → LemmaL host base parse R1 tf.lookL tf.rowE →
    System1Facts parse R1 → LookUpLemma q4 (fullPass host q4 base) (compiler1 R1 tf g)

/-- **glue, gate**: the host facts, (P), (L), (G) and (V) and the facts of System 1 give Statement.lean's gate lemma -/
def GlueGate (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) : Prop :=
  HostFacts host tf.rowE → LemmaP host base parse tf.parseL tf.rowE → LemmaL host base parse R1 tf.lookL tf.rowE →
    LemmaG host base parse R1 tf.arithL tf.rowE → LemmaV host base tf.rowH g → System1Facts parse R1 →
      GateLemma q4 (fullPass host q4 base) (compiler1 R1 tf g)

/-- **glue, the specification**: the same hypotheses give the whole specification of the compiler of System 1 -/
def GlueCorrect (parse : List (Fin Vq) → Option (Line Nm)) (R1 : RuleSystem Vq Nm ℕ Env) (tf : TMFile) (g : ℝ) : Prop :=
  HostFacts host tf.rowE → LemmaP host base parse tf.parseL tf.rowE → LemmaL host base parse R1 tf.lookL tf.rowE →
    LemmaG host base parse R1 tf.arithL tf.rowE → LemmaV host base tf.rowH g → System1Facts parse R1 →
      Compiler.Correct (compiler1 R1 tf g) q4 (fullPass host q4 base)

end TM
