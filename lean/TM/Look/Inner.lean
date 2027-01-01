/-
TM.Look.Inner: the inner interface of lemma (L), the look-up lemma (TM.Interface, `LemmaL`), between its three parts, one for each
layer of the group L (a/lookup/DESIGN_LOOKUP.md, sections 5, 7 and 15):
* P10, layer 10 (the record copy): a distance-1 head copies column 17 and the payload (DF, DB, DV) of the position before into
  the 60 copy columns at 2^-47; at a YES or GIVEN behind a MARK whose line defines a name, the record units write the record
  (found 5/4096, the name's code word as +-5/4096, the value's BCD bits as 5/4096); at a MARK, units erase the copies and the
  payload; every other row stays as it is;
* P11, layer 11 (the look-up heads): at a MARK, head f looks up the name of slot f among the records before it and writes the
  found flag and the 36 value bits of the record it finds, as 127/2048 times the weight of its output row, into the 37 columns
  LL_temp[f] (POOL_A, in the order of a/lookup/layout.json); every row but a MARK's stays as it is;
* P12, layer 12 (the conversion): from LL_temp, the found flags and the value bits of the name slots, the final wf, the minus
  flags, and the erasures; the result is `LookOK`.
Each part is a proposition about its own layer (`P10`, `P11`, `P12`), under the hypotheses of `LemmaL` at the rotary base of
Qwen3-4B (10^6) and the file's YES and GIVEN rows (`YesRows`); the streams between them are described by `Stream10` and
`Stream11`.  `lemmaL_of_parts` proves that the three parts give `LemmaL` for the layers [A10, A11, A12].

The column facts used here (TM.Q4Data): the 60 copy columns `Q4.colCopy` in the order copy_found, copy_df, the 22 name copies,
the 36 value copies (index 4 j + k for digit j and bit k, as the payload's DV); POOL_A `Q4.colPoolA` = LL_temp, slot f at
indices 37 f .. 37 f + 36 (found at 37 f, value bit 4 j + k at 37 f + 1 + 4 j + k).
-/
import TM.Interface
import TM.Parse.Rows

open NetSem NetSem2 TM.System1

namespace TM.Look

/-! ## 1. Columns and codes -/

/-- the copy column with index i (0: found, 1: DF, 2..23: the name bits, 24..59: the value bits) -/
def cCopy (i : ℕ) : ℕ := Q4.colCopy.getD i 0

/-- the payload columns of a MARK: DF, the 22 name bits, the 36 value bits -/
def payloadCols : List ℕ := [Q4.colDF] ++ Q4.colDB ++ Q4.colDV

/-- the look-up result column k of slot f (k = 0: found; k = 1 + 4 j + k': value bit k' of digit j) -/
def cLL (f : Fin 14) (k : Fin 37) : ℕ := Q4.colPoolA.getD (37 * f.val + k.val) 0

/-- bit b of the code word of the name n (as `codeBit`, with a natural number index) -/
def codeBitN (n : Nm) (b : ℕ) : Bool := (Q4.nameCode.getD n.val []).getD b false

/-- bit k of digit j of v (as `bcd`, with natural number indices) -/
def bcdN (v j k : ℕ) : Bool := (v / 10 ^ j % 10).testBit k

/-- **the copy columns of a record** of the name n with the value v (copy column i): found 5/4096; DF 2^-49 (the copy of the
MARK's DF); name bit b: +5/4096 or -5/4096; value bit i: 5/4096 or 0 -/
noncomputable def recCopyVal (n : Nm) (v : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 5 / 4096
  else if i = 1 then (2 : ℝ) ^ (-49 : ℤ)
  else if i < 24 then (if codeBitN n (i - 2) then 5 / 4096 else -(5 / 4096))
  else if i < 60 then (if bcdN v ((i - 24) / 4) ((i - 24) % 4) then 5 / 4096 else 0)
  else 0

/-- the file's rows of YES and GIVEN: the zeroed public row PYES (TM.Parse.Rows) -/
def YesRows (rowE : Fin Vq → Fin dq → B16) : Prop :=
  rowE q4.YES = Cert.rowE TM.Parse.PYES dq ∧ rowE q4.GIVEN = Cert.rowE TM.Parse.PYES dq

/-! ## 2. The records in the network -/

/-- the record that the network writes at position j: the name and value that the line of the MARK before j defines, if the
token before j is a MARK (at a YES or GIVEN; `recordAt` of the statement has the same line) -/
def recAt (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (j : Fin T) : Option (Nm × ℕ) :=
  if 0 < j.val then
    if ts ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = q4.MARK then (okParse parse (lineAt q4 ts (j.val - 1))).bind lineDefines else none
  else none

/-- every YES or GIVEN behind a MARK stands behind a line that the interface holds (from `Made` and the checker's NO on every
line the interface does not hold, `heldBeforeVerdicts_of_made`) -/
def HeldBeforeVerdicts (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) : Prop :=
  ∀ j : Fin T, (ts j = q4.YES ∨ ts j = q4.GIVEN) → 0 < j.val → ts ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = q4.MARK →
    (okParse parse (lineAt q4 ts (j.val - 1))).isSome

/-! ## 3. The rows after layer 10 (P10) -/

/-- **a MARK row after layer 10**, from the row x0 after the parse: the copy columns and the payload hold 0, every other entry
has x0's value (values only: a zero may change its sign) -/
structure Mark10 (x0 r : Fin dq → B16) : Prop where
  fin : ∀ c, (r c).fin
  erased : ∀ c : Fin dq, (c.val ∈ Q4.colCopy ∨ c.val ∈ payloadCols) → (r c).val = 0
  keep : ∀ c : Fin dq, c.val ∉ Q4.colCopy → c.val ∉ payloadCols → (r c).val = (x0 c).val

/-- **a YES or GIVEN row after layer 10**, from its input row e, for the record rec the network writes there: e outside the
copy columns; in them finite values, +0 for the value 0, 0 or at least 2^-126 in size; at a record (n, v) the values
`recCopyVal n v`; without a record at most 2^-42 in size, and at most 2^-44 in the 22 name copies (the look-up keys) -/
structure Yes10 (rec : Option (Nm × ℕ)) (e r : Fin dq → B16) : Prop where
  keep : ∀ c : Fin dq, c.val ∉ Q4.colCopy → r c = e c
  fin : ∀ c, (r c).fin
  pz : ∀ c : Fin dq, c.val ∈ Q4.colCopy → (r c).val = 0 → r c = 0#16
  normal : ∀ c : Fin dq, c.val ∈ Q4.colCopy → (r c).val = 0 ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |(r c).val|
  copy : match rec with
    | some (n, v) => ∀ i < 60, at' r (cCopy i) = recCopyVal n v i
    | none => (∀ i < 60, |at' r (cCopy i)| ≤ (2 : ℝ) ^ (-42 : ℤ)) ∧ ∀ b < 22, |at' r (cCopy (2 + b))| ≤ (2 : ℝ) ^ (-44 : ℤ)

/-- **the stream after layer 10**, from the stream x after the parse: every row but those of MARK, YES and GIVEN unchanged; the
MARK rows `Mark10`; the YES and GIVEN rows `Yes10` with the record the network writes there -/
structure Stream10 (parse : List (Fin Vq) → Option (Line Nm)) {T : ℕ} (ts : Fin T → Fin Vq) (x y : Fin T → Fin dq → B16) :
    Prop where
  ord : ∀ j, ts j ≠ q4.MARK → ts j ≠ q4.YES → ts j ≠ q4.GIVEN → y j = x j
  mark : ∀ j, ts j = q4.MARK → Mark10 (x j) (y j)
  verd : ∀ j, (ts j = q4.YES ∨ ts j = q4.GIVEN) → Yes10 (recAt parse ts j) (x j) (y j)

/-- **P10, the part of layer 10**: given the host facts and the file's YES and GIVEN rows, at the rotary base 10^6, on every
text of the shape where every YES or GIVEN behind a MARK stands behind a held line, layer A10 turns every stream with ParseOK
into one with `Stream10` -/
def P10 (A10 : Layer dq Hq Gq mq Fq) : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16), HostFacts host rowE → YesRows rowE →
    ∀ K : Kernel, KernelRules K 1000000 host →
    ∀ (parse : List (Fin Vq) → Option (Line Nm)) (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts → HeldBeforeVerdicts parse ts →
    ∀ x, ParseOK host parse rowE ts x → Stream10 parse ts x (K.layer host.grp A10 x)

/-! ## 4. The rows after layer 11 (P11) -/

/-- **the look-up results of a MARK**, in the 37 columns of slot f, for the look-ups lk and the weights w of layer 11's output
rows: for a found value v, w f k times 127/2048 at the found column and at the value bits of v that are 1, 0 elsewhere; 0 for
a slot without a found value -/
noncomputable def llTarget (w : Fin 14 → Fin 37 → ℝ) (lk : Fin 14 → Option ℕ) (f : Fin 14) (k : Fin 37) : ℝ :=
  match lk f with
  | some v => if k.val = 0 ∨ bcdN v ((k.val - 1) / 4) ((k.val - 1) % 4) = true then w f k * (127 / 2048) else 0
  | none => 0

/-- the weight of layer 11's output row at the column LL_temp[f][k]: its entry at head f, dimension k -/
noncomputable def llW (A11 : Layer dq Hq Gq mq Fq) (f : Fin 14) (k : Fin 37) : ℝ :=
  if h : cLL f k < dq then (A11.o ⟨cLL f k, h⟩ (⟨f.val, lt_of_lt_of_le f.isLt (by decide)⟩, (0, ⟨k.val, lt_of_lt_of_le k.isLt (by decide)⟩))).val else 0

/-- **a MARK row after layer 11**, from the row y after layer 10: y's values outside POOL_A, the look-up results ll in POOL_A -/
structure Mark11 (y z : Fin dq → B16) (ll : Fin 14 → Fin 37 → ℝ) : Prop where
  fin : ∀ c, (z c).fin
  keep : ∀ c : Fin dq, c.val ∉ Q4.colPoolA → (z c).val = (y c).val
  ll : ∀ f k, at' z (cLL f k) = ll f k

/-- **the stream after layer 11**, from the stream y after layer 10: every row but a MARK's unchanged; a MARK row `Mark11` with
the look-ups of its line on the records before it (each below 10^9) for a line the interface holds; for any other line with
some look-ups, none for a slot whose name flag (after the parse, in x) is 0 -/
structure Stream11 {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) {T : ℕ}
    (ts : Fin T → Fin Vq) (w : Fin 14 → Fin 37 → ℝ) (x y z : Fin T → Fin dq → B16) : Prop where
  ord : ∀ j, ts j ≠ q4.MARK → z j = y j
  mark : ∀ j, ts j = q4.MARK → match okParse parse (lineAt q4 ts j.val) with
    | some _ => Mark11 (y j) (z j) (llTarget w (lookupsAt parse R ts j.val)) ∧
        ∀ s v, lookupsAt parse R ts j.val s = some v → v < 10 ^ 9
    | none => ∃ lk : Fin 14 → Option ℕ, (∀ f, at' (x j) (cName f) = 0 → lk f = none) ∧ Mark11 (y j) (z j) (llTarget w lk)

/-- **P11, the part of layer 11**: under the hypotheses of (L) (rotary base 10^6), layer A11 turns every stream y with
`Stream10` over a stream x with ParseOK into one with `Stream11` for the weights w -/
def P11 (A11 : Layer dq Hq Gq mq Fq) (w : Fin 14 → Fin 37 → ℝ) : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16), HostFacts host rowE → YesRows rowE →
    ∀ K : Kernel, KernelRules K 1000000 host →
    ∀ {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env),
    (∀ l, R.defines l = (parse l).bind lineDefines) → (∀ rs l, R.check rs l ≠ .no → (okParse parse l).isSome) →
    R.DefinesOnce → ∀ (T : ℕ) (ts : Fin T → Fin Vq), Shape q4 ts → R.Made (recordsBefore q4 ts T) →
    ∀ x, ParseOK host parse rowE ts x → ∀ y, Stream10 parse ts x y → Stream11 parse R ts w x y (K.layer host.grp A11 y)

/-! ## 5. Layer 12 (P12) -/

/-- **P12, the part of layer 12**: under the host facts and the file's YES and GIVEN rows (rotary base 10^6), layer A12 turns
every stream z with `Stream11` (weights w) over y with `Stream10` over x with ParseOK into one with LookOK -/
def P12 (A12 : Layer dq Hq Gq mq Fq) (w : Fin 14 → Fin 37 → ℝ) : Prop :=
  ∀ (host : Net Vq dq Hq Gq mq Fq) (rowE : Fin Vq → Fin dq → B16), HostFacts host rowE → YesRows rowE →
    ∀ K : Kernel, KernelRules K 1000000 host →
    ∀ {Env : Type} (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) (T : ℕ) (ts : Fin T → Fin Vq),
    Shape q4 ts → HeldBeforeVerdicts parse ts → ∀ x, ParseOK host parse rowE ts x →
    ∀ y, Stream10 parse ts x y → ∀ z, Stream11 parse R ts w x y z → LookOK host parse R rowE ts (K.layer host.grp A12 z)

/-! ## 6. The three parts give (L) -/

/-- the records before position a are a prefix of those before position b, for a <= b -/
theorem recordsBefore_prefix {T : ℕ} (ts : Fin T → Fin Vq) {a b : ℕ} (hab : a ≤ b) :
    recordsBefore q4 ts a <+: recordsBefore q4 ts b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact List.prefix_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · have : a = b + 1 := by omega
      subst this; exact List.prefix_refl _
    · exact (ih h).trans (by simp only [recordsBefore]; exact List.prefix_append _ _)

/-- **the checker made every record** (Made), and it answers NO on every line the interface does not hold: so every YES or
GIVEN behind a MARK stands behind a held line -/
theorem heldBeforeVerdicts_of_made {Env : Type} {parse : List (Fin Vq) → Option (Line Nm)} {R : RuleSystem Vq Nm ℕ Env}
    (hchk : ∀ rs l, R.check rs l ≠ .no → (okParse parse l).isSome) {T : ℕ} {ts : Fin T → Fin Vq}
    (hmade : R.Made (recordsBefore q4 ts T)) : HeldBeforeVerdicts parse ts := by
  intro j hj h0 hm
  -- the record at j: of kind k, with the line of the MARK before j
  obtain ⟨k, hrec⟩ : ∃ k : Kind, recordAt q4 ts j = some ⟨k, lineAt q4 ts (j.val - 1)⟩ := by
    rcases hj with hy | hg
    · exact ⟨.yes, by simp [recordAt, h0, hm, hy]⟩
    · have hgy : q4.GIVEN ≠ q4.YES := by decide
      exact ⟨.given, by simp [recordAt, h0, hm, hg, hgy]⟩
  -- its place among all records
  have hnext : recordsBefore q4 ts (j.val + 1) = recordsBefore q4 ts j.val ++ [⟨k, lineAt q4 ts (j.val - 1)⟩] := by
    simp only [recordsBefore, j.isLt, dite_true]
    rw [show (⟨j.val, j.isLt⟩ : Fin T) = j from rfl, hrec]
    rfl
  obtain ⟨tl, htl⟩ := recordsBefore_prefix ts (show j.val + 1 ≤ T from j.isLt)
  rw [hnext] at htl
  have hlen : (recordsBefore q4 ts j.val).length < (recordsBefore q4 ts T).length := by
    rw [← htl]; simp
  have hget : (recordsBefore q4 ts T)[(recordsBefore q4 ts j.val).length]'hlen = ⟨k, lineAt q4 ts (j.val - 1)⟩ := by
    simp only [← htl, List.append_assoc, List.singleton_append]
    simp
  have htake : (recordsBefore q4 ts T).take (recordsBefore q4 ts j.val).length = recordsBefore q4 ts j.val := by
    rw [← htl]; simp
  have hm2 := hmade (recordsBefore q4 ts j.val).length hlen
  rw [hget, htake] at hm2
  apply hchk (recordsBefore q4 ts j.val) (lineAt q4 ts (j.val - 1))
  rw [hm2]
  cases k
  · simp [Kind.verdict]
  · simp [Kind.verdict]

/-- **the three parts give lemma (L)** for the layers [A10, A11, A12], at the rotary base 10^6, for the file's YES and GIVEN
rows -/
theorem lemmaL_of_parts {A10 A11 A12 : Layer dq Hq Gq mq Fq} {w : Fin 14 → Fin 37 → ℝ} (h10 : P10 A10)
    (h11 : P11 A11 w) (h12 : P12 A12 w) (host : Net Vq dq Hq Gq mq Fq) {Env : Type}
    (parse : List (Fin Vq) → Option (Line Nm)) (R : RuleSystem Vq Nm ℕ Env) (rowE : Fin Vq → Fin dq → B16)
    (hY : YesRows rowE) : LemmaL host 1000000 parse R [A10, A11, A12] rowE := by
  intro hHF hdef hchk honce K hK T ts hsh hmade x hx
  have hheld := heldBeforeVerdicts_of_made hchk hmade
  have s10 := h10 host rowE hHF hY K hK parse T ts hsh hheld x hx
  have s11 := h11 host rowE hHF hY K hK parse R hdef hchk honce T ts hsh hmade x hx _ s10
  exact h12 host rowE hHF hY K hK parse R T ts hsh hheld x hx _ s10 _ s11

end TM.Look
