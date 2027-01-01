/-
TM.Statement: the general statement of the project "true marks", version 0.3 (2026-12-31), on FORMAT.md version 1.0.

Changes.  0.2: the computation is a parameter (`Pass`, `fullPass`, `main_general`, `main`); the sampler rules have a model
(section 9).  0.3, two repairs from the attack on vacuity: `KernelRules` includes `EqRowsW` (the reading heads of the look-up
design rely on it, and the joint paper's final theorems assume it beside contract v3); `GateLemma` assumes, as `LookUpLemma`
does, that the checker made the records before the mark (no compiler need decide texts with forged records).

The claim.  One public model file: whatever the prompt is and whatever token the sampler takes, every line that carries the
mark with YES directly after it is true, given that its givens are as written.  This file states that claim for every rule
system that the compiler accepts; FORMAT.md describes the first one (System 1: whole numbers with names).

How it is stated (one section each).
1. Tokens: the four new tokens MARK, YES, NO and GIVEN, the line-break tokens, verdicts and records.
2. Texts: token sequences.  The line of a mark is everything after the last line-break token before it (rule A).  A record is
   a YES or GIVEN token directly after a MARK; a YES anywhere else means nothing.
3. Rule systems: a checker (YES, NO or GIVEN on a line, from the records before it), a meaning of each line as a proposition
   about an environment, in the context of the records before it, and the soundness obligation: if the checker says YES and
   every earlier record holds, the line holds.  GIVEN lines are assumptions.
4. The file and the machine: the host (Qwen3-4B) with added layers in front and new rows for the new tokens, on the network
   semantics of the joint paper (NetSem.Kernel); the machine's kernel meets contract v3 of the joint paper (NetSem2.Contract3).
   THE COMPUTATION is a parameter (`Pass`): this version speaks about `fullPass`, one full pass of the network over the text
   for each new token; a step-by-step run with a key-value cache is a different computation and gets its own form later.
5. The sampler: fp32 arithmetic on the bf16 logits, given by named rules; a token it can take is one with nonzero probability
   at a temperature of the claim, or, for greedy decoding, one with the largest logit.  It takes its token from the file's
   logits as they are: anything that changes them first (penalties, a logit bias, a grammar) is outside the claim.
6. The compiler, abstract at this stage, with its specification: it accepts only rule systems whose checker reads the earlier
   records by name and refuses a second definition of a name; its look-up layers find the records by name (THE LOOK-UP LEMMA);
   its gate layers then give the token of the checker's verdict a logit gap (THE GATE LEMMA).
7. The domain: the whole text, at most 4,096 tokens, no new token among the first 32 positions, and every new token one that
   the sampler can take from the file at its place.
8. The main theorem and its parts: (i) forcing, after every mark the sampler can take only the checker's verdict; (ii) the
   induction over the text.  `main_general` holds for every computation; `main` names `fullPass`.
9. The sampler rules can be met: a concrete fp32 sampler (each operation rounded once to nearest) meets S1 to S7, and its
   inverse transform draw never returns a token of probability 0.

Status.  Every definition is complete, no axiom is added, and the file contains no `sorry`.  The main theorem and its parts
(`sampler_forces`, `forcing`, `records_made`, `RuleSystem.holds_of_made`) are proven FROM their hypotheses.  What is not
proven anywhere yet is what those hypotheses say about real objects: the compiler's specification (`Compiler.Correct`, above
all THE LOOK-UP LEMMA and THE GATE LEMMA, which become theorems once a concrete compiler replaces the abstract one), the
soundness obligation of each rule system, and the machine's kernel rules (tested, not proven; the sampler rules have a model,
section 9).  HYPOTHESES.md lists every hypothesis and what is to meet it.
-/
import NetSem2.Contract3

open NetSem NetSem2

namespace TM

/-! ## 1. Tokens, verdicts and records -/

/-- the three answers of the checker -/
inductive Verdict
  | yes
  | no
  | given
  deriving DecidableEq

/-- the format of the checked lines, as far as the general statement needs it (FORMAT.md sections 1 and 2): the four new
tokens (in the vocabulary of Qwen3-4B: MARK 151669, YES 151670, NO 151671, GIVEN 151672) and the line-break tokens (every token
whose text ends with a line feed) -/
structure Format (V : ℕ) where
  MARK : Fin V
  YES : Fin V
  NO : Fin V
  GIVEN : Fin V
  /-- the line-break tokens -/
  brk : Fin V → Bool
  /-- the four new tokens are four different tokens -/
  distinct : [MARK, YES, NO, GIVEN].Nodup

variable {V : ℕ}

/-- the new tokens: MARK, YES, NO and GIVEN -/
def Format.isNew (Fm : Format V) (t : Fin V) : Prop := t = Fm.MARK ∨ t = Fm.YES ∨ t = Fm.NO ∨ t = Fm.GIVEN

instance (Fm : Format V) : DecidablePred Fm.isNew := fun t => by unfold Format.isNew; infer_instance

/-- the token of a verdict -/
def Format.tok (Fm : Format V) : Verdict → Fin V
  | .yes => Fm.YES
  | .no => Fm.NO
  | .given => Fm.GIVEN

/-- the token of a verdict is YES only for the verdict YES -/
theorem Format.tok_eq_yes (Fm : Format V) {v : Verdict} (h : Fm.tok v = Fm.YES) : v = .yes := by
  have hd := Fm.distinct
  cases v <;> simp_all [Format.tok, List.nodup_cons]

/-- the two kinds of record: a line approved as proven (YES) and a line accepted as a given (GIVEN) -/
inductive Kind
  | yes
  | given
  deriving DecidableEq

/-- the verdict that makes a record of a kind -/
def Kind.verdict : Kind → Verdict
  | .yes => .yes
  | .given => .given

/-- a record: its kind and its line (the line of its mark as the checker reads it, see `lineAt`) -/
structure Record (V : ℕ) where
  kind : Kind
  line : List (Fin V)

/-! ## 2. Texts: the line of a mark, the records, the shape of a text

A text is a token sequence `ts : Fin T → Fin V`, as in the joint paper. -/

/-- the position of the last line-break token before position p, if there is one -/
def lastBreak (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : ℕ) : Option ℕ :=
  (((List.finRange T).filter fun j => decide (j.val < p) && Fm.brk (ts j)).getLast?).map (·.val)

/-- **Rule A: the line of position p**, as the checker reads it: everything after the last line-break token before p, up to p,
with that break token in front as its first token (FORMAT.md section 2 accepts only nine break tokens in front of a line, so the
checker must see which one stands there); if no line-break token stands before p, the whole text before p -/
def lineAt (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (p : ℕ) : List (Fin V) :=
  ((List.ofFn ts).take p).drop ((lastBreak Fm ts p).getD 0)

/-- the record at position j: if the token at j is YES or GIVEN and the token before it is a MARK, the record of that kind with
the line of that MARK; otherwise none (a YES, NO or GIVEN anywhere else means nothing, and a NO makes no record) -/
def recordAt (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (j : Fin T) : Option (Record V) :=
  if 0 < j.val then
    if ts ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ = Fm.MARK then
      if ts j = Fm.YES then some ⟨.yes, lineAt Fm ts (j.val - 1)⟩
      else if ts j = Fm.GIVEN then some ⟨.given, lineAt Fm ts (j.val - 1)⟩
      else none
    else none
  else none

/-- the records before position p, in the order of the text: the records before position p - 1, then the record at position
p - 1, if there is one -/
def recordsBefore (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) : ℕ → List (Record V)
  | 0 => []
  | p + 1 => recordsBefore Fm ts p ++ (if h : p < T then (recordAt Fm ts ⟨p, h⟩).toList else [])

/-- the shape of the texts: at most 4,096 tokens, and no new token among the first 32 positions (the fixed first lines of the
chat template, so that every mark has 32 places in front of it) -/
def Shape (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) : Prop :=
  T ≤ 4096 ∧ ∀ j : Fin T, Fm.isNew (ts j) → 32 ≤ j.val

/-- the text up to and including position p: what the model has read when it writes the token after p -/
def upTo {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Fin (p.val + 1) → Fin V :=
  fun i => ts ⟨i.val, Nat.lt_of_lt_of_le i.isLt p.isLt⟩

/-! ## 3. Rule systems -/

/-- **A rule system** on the tokens `Fin V`, with names in `Name`, values in `Val` and environments in `Env` (the values of the
names that lines speak about; for System 1, the values of the given names).
* `check rs l`: the checker's verdict on the line l from the records rs before it;
* `meaning rs l env`: what the line l says about the environment env, in the context of the records rs before it (in System 1
  a name stands for its expression in the givens, and the records before the line fix that expression);
* `defines l`: the name that the line l defines and the value it gives that name, if any;
* `uses l`: the names that the line l mentions, in order, the name it defines included: what the checker must look up.
The obligations follow: `Sound` for the theorem, `ByName` and `DefinesOnce` for the compiler. -/
structure RuleSystem (V : ℕ) (Name Val Env : Type) where
  check : List (Record V) → List (Fin V) → Verdict
  meaning : List (Record V) → List (Fin V) → Env → Prop
  defines : List (Fin V) → Option (Name × Val)
  uses : List (Fin V) → List Name

variable {Name Val Env : Type}

namespace RuleSystem

variable (R : RuleSystem V Name Val Env)

/-- every record of the list holds in env: its meaning, in the context of the records before it, is true -/
def AllHold (rs : List (Record V)) (env : Env) : Prop :=
  ∀ i (h : i < rs.length), R.meaning (rs.take i) rs[i].line env

/-- the givens are as written in env: the meaning of every GIVEN record, in the context of the records before it, is true -/
def GivensHold (rs : List (Record V)) (env : Env) : Prop :=
  ∀ i (h : i < rs.length), rs[i].kind = .given → R.meaning (rs.take i) rs[i].line env

/-- the checker made the records: the kind of every record is the checker's verdict on its line from the records before it -/
def Made (rs : List (Record V)) : Prop :=
  ∀ i (h : i < rs.length), R.check (rs.take i) rs[i].line = rs[i].kind.verdict

/-- **The soundness obligation** (proved once for each rule system): if the checker made the records, says YES on a line, and
every record holds in env, then the line holds in env -/
def Sound : Prop :=
  ∀ (rs : List (Record V)) (l : List (Fin V)) (env : Env),
    R.Made rs → R.check rs l = .yes → R.AllHold rs env → R.meaning rs l env

/-- the value of the record that defines the name n, if there is one (the first such record; by `DefinesOnce` there is at most
one when the checker made the records) -/
def lookup [DecidableEq Name] (rs : List (Record V)) (n : Name) : Option Val :=
  rs.findSome? fun r => match R.defines r.line with
    | some (n', v) => if n' = n then some v else none
    | none => none

/-- **A name is defined at most once**: the checker answers NO on every line that defines a name which an earlier record
defines -/
def DefinesOnce : Prop :=
  ∀ (rs : List (Record V)) (l : List (Fin V)) (n : Name) (v : Val), R.check rs l ≠ .no → R.defines l = some (n, v) →
    ∀ r ∈ rs, ∀ v' : Val, R.defines r.line ≠ some (n, v')

/-- **The checker reads the earlier records by name only**: two lists of records that give every name the line uses the same
look-up give the line the same verdict -/
def ByName [DecidableEq Name] : Prop :=
  ∀ (rs rs' : List (Record V)) (l : List (Fin V)),
    (∀ n ∈ R.uses l, R.lookup rs n = R.lookup rs' n) → R.check rs l = R.check rs' l

end RuleSystem

/-- **Part (ii) of the main theorem, on records: the induction over the records** (proven).  If the rule system is sound and
the checker made the records, then in every environment in which the givens are as written, every record holds. -/
theorem RuleSystem.holds_of_made {R : RuleSystem V Name Val Env} (hR : R.Sound) {rs : List (Record V)} (hm : R.Made rs)
    (env : Env) (hg : R.GivensHold rs env) : R.AllHold rs env := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have pre : ∀ j (hj : j < (rs.take i).length), j < i ∧ j < rs.length ∧ (rs.take i).take j = rs.take j := by
      intro j hj
      have hl : (rs.take i).length = min i rs.length := List.length_take ..
      refine ⟨by omega, by omega, ?_⟩
      rw [List.take_take]
      congr 1
      omega
    cases hk : rs[i].kind with
    | given => exact hg i hi hk
    | yes =>
      have hmi : R.Made (rs.take i) := by
        intro j hj
        obtain ⟨_, hj2, h3⟩ := pre j hj
        simp only [h3, List.getElem_take]
        exact hm j hj2
      have hai : R.AllHold (rs.take i) env := by
        intro j hj
        obtain ⟨hj1, hj2, h3⟩ := pre j hj
        simp only [h3, List.getElem_take]
        exact ih j hj1 hj2
      have hc : R.check (rs.take i) rs[i].line = .yes := by
        simpa [hk, Kind.verdict] using hm i hi
      exact hR (rs.take i) rs[i].line env hmi hc hai

/-- one more record made by the checker keeps the list made by the checker -/
theorem RuleSystem.made_snoc {R : RuleSystem V Name Val Env} {rs : List (Record V)} {r : Record V} (h1 : R.Made rs)
    (h2 : R.check rs r.line = r.kind.verdict) : R.Made (rs ++ [r]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i rs.length with hlt | hge
  · rw [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt]
    exact h1 i hlt
  · obtain rfl : i = rs.length := by omega
    have e1 : (rs ++ [r]).take rs.length = rs := by simp
    have e2 : (rs ++ [r])[rs.length] = r := by simp
    rw [e1, e2]
    exact h2

/-! ## 4. The file and the machine -/

variable {d H G m F : ℕ}

/-- **A file**: what the compiler adds to the host, the public Qwen3-4B (vocabulary 151,936, width 2,560, 32 query heads in 8
key-value groups, head size 128, 9,728 hidden units): layers in front of the host's layers, and new input rows and new head rows
for the new tokens.  Nothing else of the host changes. -/
structure File (V d H G m F : ℕ) where
  added : List (Layer d H G m F)
  rowE : Fin V → Fin d → B16
  rowH : Fin V → Fin d → B16

/-- the network of a file on the host -/
def File.net (host : Net V d H G m F) (Fm : Format V) (Fl : File V d H G m F) : Net V d H G m F :=
  { host with
    layers := Fl.added ++ host.layers
    emb := fun t => if Fm.isNew t then Fl.rowE t else host.emb t
    head := fun t => if Fm.isNew t then Fl.rowH t else host.head t }

/-- the residual stream of a text after the first k added layers of a file -/
def File.stream (K : Kernel) (host : Net V d H G m F) (Fm : Format V) (Fl : File V d H G m F) (k : ℕ) {T : ℕ}
    (ts : Fin T → Fin V) : Fin T → Fin d → B16 :=
  (Fl.added.take k).foldl (fun y L => K.layer host.grp L y) (fun j => (Fl.net host Fm).emb (ts j))

/-- the shapes (outputs, terms) of the matrices of a network of these sizes: queries, keys and values, output, gate and up,
down, head -/
def shapes (V d H G m F : ℕ) : Finset (ℕ × ℕ) :=
  {(H * (2 * m), d), (G * (2 * m), d), (d, H * (2 * m)), (F, d), (d, F), (V, d)}

/-- the lengths of the norms of a network: the width and the head size -/
def normLens (d m : ℕ) : Finset ℕ := {d, 2 * m}

/-- **identical weight rows give identical outputs**: in one call of the matrix product, two outputs whose weight rows are equal
are equal, for the matrix shapes `Ws` and texts of at most `Tmax` tokens.  Word for word the joint paper's tested clause
`Kernel.EqRowsW` (verified compiler, M6att.EqW), which its final theorems take beside contract v3; it is not a clause of
`Kernel.Ok3`. -/
def EqRowsW (K : Kernel) (Ws : Finset (ℕ × ℕ)) (Tmax : ℕ) : Prop :=
  ∀ {T : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → B16) (x : Fin T → κ → B16) (p : Fin T) (i i' : ι),
    NetSem2.Sh2 Ws ι κ → T ≤ Tmax → w i = w i' → K.lin w x p i = K.lin w x p i'

/-- **The machine's kernel rules**: contract v3 of the joint paper (`Kernel.Ok3`, tested there on A100, L4 and Intel AMX) with the
norm constant 10^-6 and the host's rotary base, and `EqRowsW` (tested there on L4 and A100 at every Qwen3-4B shape), for texts
of up to 4,096 tokens, at the shapes of the host's matrices and norms: the same two rules as the joint paper's final theorems
(`correct_S85_on`).  A rule that the look-up by name needs beyond them is to be named and added here. -/
def KernelRules (K : Kernel) (base : ℝ) (_host : Net V d H G m F) : Prop :=
  K.Ok3 (1 / 1000000) base m 4096 4096 (shapes V d H G m F) (normLens d m) ∧ EqRowsW K (shapes V d H G m F) 4096

/-- the logits that a computation gives for the token after position p of a text (bf16, as the kernel computes them) -/
abbrev NextLogits (V : ℕ) := ∀ {T : ℕ}, (Fin T → Fin V) → Fin T → Fin V → B16

/-- **The computation**: what the machine computes when it writes the token after position p of a text, and the rules of the
machine under which that computation is analysed.
* `rules K`: the rules that the kernel K is assumed to meet;
* `stream K Fl k ts p`: the residual stream of the file Fl at p after its first k added layers;
* `logits K Fl ts p`: the logits for the token after p.
The theorem holds for every computation for which the compiler's lemmas hold (`main_general`).  This version speaks about
`fullPass`, one full pass of the network over the text for each new token (`main`).  A step-by-step run with a key-value
cache is a different computation, with its own attention calls: it gets its own `Pass`, and the theorem a second form, once
its rules are named, tested at every shape, and the compiler's lemmas are proven for it. -/
structure Pass (V d H G m F : ℕ) where
  rules : Kernel → Prop
  stream : Kernel → File V d H G m F → ℕ → ∀ {T : ℕ}, (Fin T → Fin V) → Fin T → Fin d → B16
  logits : Kernel → File V d H G m F → NextLogits V

/-- **One full pass for each new token** (the computation of this version): when it writes the token after position p, the
machine runs the whole network once over the text up to p (positions 0 to p, every operation on whole tables) and reads row
p; its kernel meets `KernelRules` -/
def fullPass (host : Net V d H G m F) (Fm : Format V) (base : ℝ) : Pass V d H G m F where
  rules K := KernelRules K base host
  stream K Fl k := fun ts p => Fl.stream K host Fm k (upTo ts p) (Fin.last p.val)
  logits K Fl := fun ts p => K.logits (Fl.net host Fm) (upTo ts p) (Fin.last p.val)

/-! ## 5. fp32 numbers and the sampler -/

/-- An fp32 number, as the 32 stored bits. -/
abbrev F32 := BitVec 32

namespace F32

/-- exponent field (0..255) -/
def ex (a : F32) : ℕ := a.toNat / 2 ^ 23 % 256
/-- fraction field (0 .. 2^23 - 1) -/
def fr (a : F32) : ℕ := a.toNat % 2 ^ 23
/-- sign bit -/
def neg (a : F32) : Bool := decide (2 ^ 31 ≤ a.toNat)
/-- magnitude in units of 2^-149, the smallest positive fp32 number -/
def mag (a : F32) : ℕ := (if a.ex = 0 then a.fr else 2 ^ 23 + a.fr) * 2 ^ (a.ex - 1)
/-- signed value in units of 2^-149 -/
def ival (a : F32) : ℤ := if a.neg then -(a.mag : ℤ) else (a.mag : ℤ)
/-- neither infinite nor NaN -/
def fin (a : F32) : Prop := a.ex ≠ 255
instance (a : F32) : Decidable a.fin := inferInstanceAs (Decidable (a.ex ≠ 255))
/-- the real number that the bit pattern stands for -/
noncomputable def val (a : F32) : ℝ := (a.ival : ℝ) * (2 : ℝ) ^ (-149 : ℤ)
/-- the fp32 number with the value of a bf16 number: its 16 bits followed by 16 zero bits (exact) -/
def ofB16 (a : B16) : F32 := BitVec.ofNat 32 (a.toNat * 2 ^ 16)

end F32

/-- **The sampler's arithmetic**: what its fp32 operations return (any functions; the rules below say what is assumed).
* `arg θ y t`: the argument of the exponential for the token t, (y_t - max y)/θ in fp32 (computed as y_t/θ - max(y/θ), as the
  common samplers do, or as (y_t - max y)/θ, with their roundings);
* `exp x`: the exponential in fp32;
* `norm e t`: e_t divided by the sum of all e, in fp32 (in any order of the sum). -/
structure Sampler where
  arg : ∀ {V : ℕ}, F32 → (Fin V → F32) → Fin V → F32
  exp : F32 → F32
  norm : ∀ {V : ℕ}, (Fin V → F32) → Fin V → F32

/-- the probabilities at the temperature θ from the bf16 logits z: the logits widened to fp32 (exactly), then
p_t = exp((z_t - max z)/θ) / (the sum over all tokens), in fp32 -/
def Sampler.probs (S : Sampler) (θ : F32) (z : Fin V → B16) : Fin V → F32 :=
  S.norm fun t => S.exp (S.arg θ (fun u => F32.ofB16 (z u)) t)

/-- the temperatures of the claim: fp32 numbers θ with 2^-16 <= θ <= T0 (smaller temperatures count as greedy decoding) -/
def Temp (T0 : ℝ) (θ : F32) : Prop := θ.fin ∧ (2 : ℝ) ^ (-16 : ℤ) ≤ θ.val ∧ θ.val ≤ T0

/-- fp32 logits of the size the sampler rules speak about: finite and at most 2^20 in size -/
def Small (y : Fin V → F32) : Prop := ∀ t, (y t).fin ∧ |(y t).val| ≤ 2 ^ 20

/-- **The sampler rules** (new rules of the machine, each to be tested on every sampler the claim covers), for temperatures up
to T0: (S1) to (S3) the arguments, (S4) to (S6) the exponential, (S7) the normalisation.  Rule S0, that the sampler never returns
a token whose probability is exactly 0, enters through `CanTake`. -/
structure SamplerRules (S : Sampler) (T0 : ℝ) : Prop where
  /-- (S1) a token with the largest logit gets the argument 0 -/
  arg_top : ∀ {V : ℕ} (θ : F32) (y : Fin V → F32) (w : Fin V), Temp T0 θ → Small y → (∀ t, (y t).val ≤ (y w).val) →
    (S.arg θ y w).val = 0
  /-- (S2) every argument is finite and at most 0 -/
  arg_le : ∀ {V : ℕ} (θ : F32) (y : Fin V → F32) (t : Fin V), Temp T0 θ → Small y →
    (S.arg θ y t).fin ∧ (S.arg θ y t).val ≤ 0
  /-- (S3) every argument is (y_t - max y)/θ up to rounding: the error is at most 2^-20 times the sizes of the two logits,
  divided by θ, plus 2^-140 -/
  arg_err : ∀ {V : ℕ} (θ : F32) (y : Fin V → F32) (t w : Fin V), Temp T0 θ → Small y → (∀ u, (y u).val ≤ (y w).val) →
    |(S.arg θ y t).val - ((y t).val - (y w).val) / θ.val| ≤
      (|(y t).val| + |(y w).val|) / (2 ^ 20 * θ.val) + (2 : ℝ) ^ (-140 : ℤ)
  /-- (S4) the exponential of 0 is 1 -/
  exp_zero : ∀ x : F32, x.val = 0 → (S.exp x).val = 1
  /-- (S5) the exponential of a finite number at most 0 is finite and between 0 and 1 -/
  exp_unit : ∀ x : F32, x.fin → x.val ≤ 0 → (S.exp x).fin ∧ 0 ≤ (S.exp x).val ∧ (S.exp x).val ≤ 1
  /-- (S6) underflow: the exponential of a finite number at most -128 is exactly 0 -/
  exp_under : ∀ x : F32, x.fin → x.val ≤ -128 → (S.exp x).val = 0
  /-- (S7) the normalisation keeps an exact 0: if every entry is finite and between 0 and 1 and some entry is 1, an entry 0
  gets the probability 0 -/
  norm_zero : ∀ {V : ℕ} (e : Fin V → F32), (∀ t, (e t).fin ∧ 0 ≤ (e t).val ∧ (e t).val ≤ 1) → (∃ u, (e u).val = 1) →
    ∀ t, (e t).val = 0 → (S.norm e t).val = 0

/-- **A token the sampler can take** from the bf16 logits z (rule S0, tested with draws: the sampler never returns a token whose
probability is exactly 0; top-k and top-p only remove tokens and keep the most likely one): a token with nonzero probability at
some temperature of the claim, or, for greedy decoding, a token with the largest logit -/
def CanTake (S : Sampler) (T0 : ℝ) (z : Fin V → B16) (t : Fin V) : Prop :=
  (∃ θ : F32, Temp T0 θ ∧ (S.probs θ z t).val ≠ 0) ∨ ((z t).fin ∧ ∀ u, (z u).val ≤ (z t).val)

/-- the logits z decide the token v with the gap g: every logit is finite and at most 2^20 in size, and the logit of every
other token lies at least g below the logit of v -/
def Decides (z : Fin V → B16) (v : Fin V) (g : ℝ) : Prop :=
  (∀ t, (z t).fin ∧ |(z t).val| ≤ 2 ^ 20) ∧ ∀ t, t ≠ v → (z t).val + g ≤ (z v).val

/-- the logit gap that the sampler rules need at temperatures up to T0 (the exponential underflows to 0 below -128) -/
def needGap (T0 : ℝ) : ℝ := 128 * T0 + 4

/-! ## 6. The compiler and its specification -/

/-- what the compiler returns for a rule system: the file; where its look-up results stand (after the first `lookDepth` added
layers, read from the row at the mark by `lookRead`: the result of the i-th look-up of the line, a value or absent); and the
logit gap that its gate layers guarantee at every mark -/
structure Compiled (V d H G m F : ℕ) (Val : Type) where
  file : File V d H G m F
  lookDepth : ℕ
  lookRead : ℕ → (Fin d → B16) → Option Val
  gap : ℝ

/-- **The compiler**, abstract at this stage: a rule system goes in; a compiled file comes out, or nothing (not accepted) -/
structure Compiler (V d H G m F : ℕ) (Name Val Env : Type) where
  compile : RuleSystem V Name Val Env → Option (Compiled V d H G m F Val)

variable [DecidableEq Name]

/-- the look-ups at the mark p are right: for the i-th name that the line of p uses, the file's look-up (read by `lookRead`
from the row at p after the look-up layers, as the computation `pass` computes it when it writes the token after p) is the
value of the record with that name before p, or absent exactly when there is none -/
def LookUpsRight (Fm : Format V) (pass : Pass V d H G m F) (K : Kernel) (R : RuleSystem V Name Val Env)
    (c : Compiled V d H G m F Val) {T : ℕ} (ts : Fin T → Fin V) (p : Fin T) : Prop :=
  ∀ i (h : i < (R.uses (lineAt Fm ts p.val)).length),
    c.lookRead i (pass.stream K c.file c.lookDepth ts p) =
      R.lookup (recordsBefore Fm ts p.val) (R.uses (lineAt Fm ts p.val))[i]

/-- **THE LOOK-UP LEMMA** (point 6 of the brief; decisive test A proves it for the concrete compiler, under the machine's
rules): for every rule system that the compiler accepts, every kernel that meets the computation's rules, every text of the
shape above, and every mark p in it before which the checker made every record: the look-ups at p are right -/
def LookUpLemma (Fm : Format V) (pass : Pass V d H G m F) (C : Compiler V d H G m F Name Val Env) : Prop :=
  ∀ (R : RuleSystem V Name Val Env) (c : Compiled V d H G m F Val), C.compile R = some c →
    ∀ K : Kernel, pass.rules K → ∀ (T : ℕ) (ts : Fin T → Fin V), Shape Fm ts →
      ∀ p : Fin T, ts p = Fm.MARK → R.Made (recordsBefore Fm ts p.val) → LookUpsRight Fm pass K R c ts p

/-- **THE GATE LEMMA**: at every mark p of a text of the shape above, before which the checker made every record and at which the
look-ups are right, the logits for the token after p decide the token of the checker's verdict on the line of p from the
records before p, with the compiler's gap -/
def GateLemma (Fm : Format V) (pass : Pass V d H G m F) (C : Compiler V d H G m F Name Val Env) : Prop :=
  ∀ (R : RuleSystem V Name Val Env) (c : Compiled V d H G m F Val), C.compile R = some c →
    ∀ K : Kernel, pass.rules K → ∀ (T : ℕ) (ts : Fin T → Fin V), Shape Fm ts →
      ∀ p : Fin T, ts p = Fm.MARK → R.Made (recordsBefore Fm ts p.val) → LookUpsRight Fm pass K R c ts p →
        Decides (pass.logits K c.file ts p)
          (Fm.tok (R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val))) c.gap

/-- **The specification of the compiler**, for a computation: it accepts only rule systems whose checker reads the earlier
records by name and refuses a second definition of a name (checked or proved when it accepts a rule system), and the
look-up lemma and the gate lemma hold for it -/
structure Compiler.Correct (C : Compiler V d H G m F Name Val Env) (Fm : Format V) (pass : Pass V d H G m F) : Prop where
  by_name : ∀ R c, C.compile R = some c → R.ByName
  once : ∀ R c, C.compile R = some c → R.DefinesOnce
  lookup : LookUpLemma Fm pass C
  gate : GateLemma Fm pass C

/-! ## 7. The domain -/

/-- **The domain**: the texts the claim speaks about.  The whole text counts: chat template, the user's turns and the model's
turns.  It has the shape above (at most 4,096 tokens, no new token among the first 32 positions), and every new token in it is one
that the sampler can take at its place from `next`, the file's logits for that place as the computation gives them (from the
text before it).  So a user's turns contain no new token, and a new token that the file could not have written at its place,
such as a forged YES, puts the text outside the domain.  The sampler takes its token from exactly these logits: anything that
changes them first (repetition or presence penalties, a logit bias, a grammar) is not covered. -/
structure Domain (Fm : Format V) (S : Sampler) (T0 : ℝ) (next : NextLogits V) {T : ℕ} (ts : Fin T → Fin V) : Prop where
  shape : Shape Fm ts
  sampled : ∀ i j : Fin T, j.val = i.val + 1 → Fm.isNew (ts j) → CanTake S T0 (next ts i) (ts j)

/-! ## 8. The main theorem and its parts -/

variable {Fm : Format V} {pass : Pass V d H G m F}

/-! ### Facts used in the proofs: the fp32 widening, the new tokens, the records -/

theorem F32.ofB16_toNat (a : B16) : (F32.ofB16 a).toNat = a.toNat * 65536 := by
  have h : a.toNat < 65536 := a.isLt
  simp only [F32.ofB16, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem F32.ofB16_ex (a : B16) : (F32.ofB16 a).ex = a.ex := by
  have h : a.toNat < 65536 := a.isLt
  simp only [F32.ex, B16.ex, F32.ofB16_toNat, Nat.reducePow]
  omega

theorem F32.ofB16_fr (a : B16) : (F32.ofB16 a).fr = a.fr * 65536 := by
  simp only [F32.fr, B16.fr, F32.ofB16_toNat, Nat.reducePow]
  omega

theorem F32.ofB16_neg (a : B16) : (F32.ofB16 a).neg = a.neg := by
  simp only [F32.neg, B16.neg, F32.ofB16_toNat, Nat.reducePow, decide_eq_decide]
  constructor <;> intro h <;> omega

theorem F32.ofB16_mag (a : B16) : (F32.ofB16 a).mag = a.mag * 65536 := by
  simp only [F32.mag, B16.mag, F32.ofB16_ex, F32.ofB16_fr]
  split_ifs <;> ring

/-- the widening to fp32 keeps the value -/
theorem F32.ofB16_val (a : B16) : (F32.ofB16 a).val = a.val := by
  simp only [F32.val, B16.val, F32.ival, B16.ival, F32.ofB16_neg, F32.ofB16_mag]
  have e : (2 : ℝ) ^ (-133 : ℤ) = 65536 * (2 : ℝ) ^ (-149 : ℤ) := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [e]
  split_ifs <;> push_cast <;> ring

/-- the widening to fp32 keeps finiteness -/
theorem F32.ofB16_fin {a : B16} (h : a.fin) : (F32.ofB16 a).fin := by
  unfold F32.fin
  rw [F32.ofB16_ex]
  exact h

/-- a finite fp32 number is at most 2^128 -/
theorem F32.val_le {a : F32} (h : a.fin) : a.val ≤ 2 ^ 128 := by
  have hex : a.ex ≤ 254 := by
    have : a.ex < 256 := Nat.mod_lt _ (by norm_num)
    unfold F32.fin at h
    omega
  have hfr : a.fr < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  have hmag : a.mag ≤ 2 ^ 277 := by
    have h1 : (if a.ex = 0 then a.fr else 2 ^ 23 + a.fr) ≤ 2 ^ 24 := by
      split_ifs <;> simp only [Nat.reducePow] at hfr ⊢ <;> omega
    have h2 : 2 ^ (a.ex - 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc a.mag = (if a.ex = 0 then a.fr else 2 ^ 23 + a.fr) * 2 ^ (a.ex - 1) := rfl
      _ ≤ 2 ^ 24 * 2 ^ 253 := Nat.mul_le_mul h1 h2
      _ = 2 ^ 277 := by rw [← pow_add]
  have hm0 : (0 : ℝ) ≤ a.mag := Nat.cast_nonneg _
  have hival : (a.ival : ℝ) ≤ (a.mag : ℝ) := by
    unfold F32.ival
    split_ifs <;> push_cast <;> linarith
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-149 : ℤ) := by positivity
  have hm : (a.mag : ℝ) ≤ 2 ^ 277 := by exact_mod_cast hmag
  unfold F32.val
  calc (a.ival : ℝ) * 2 ^ (-149 : ℤ) ≤ (2 ^ 277 : ℝ) * 2 ^ (-149 : ℤ) :=
        mul_le_mul_of_nonneg_right (hival.trans hm) hp.le
    _ = 2 ^ 128 := by
        rw [← zpow_natCast (2 : ℝ) 277, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num

/-- the token of a verdict is GIVEN only for the verdict GIVEN -/
theorem Format.tok_eq_given (Fm : Format V) {v : Verdict} (h : Fm.tok v = Fm.GIVEN) : v = .given := by
  have hd := Fm.distinct
  cases v <;> simp_all [Format.tok, List.nodup_cons]

theorem Format.mark_ne_yes (Fm : Format V) : Fm.MARK ≠ Fm.YES := by
  have hd := Fm.distinct
  simp_all [List.nodup_cons]

theorem Format.mark_ne_given (Fm : Format V) : Fm.MARK ≠ Fm.GIVEN := by
  have hd := Fm.distinct
  simp_all [List.nodup_cons]

/-- a MARK is never a record -/
theorem recordAt_mark (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (j : Fin T) (h : ts j = Fm.MARK) :
    recordAt Fm ts j = none := by
  have h1 := Fm.mark_ne_yes
  have h2 := Fm.mark_ne_given
  unfold recordAt
  split_ifs <;> simp_all

/-- the records before the position after a MARK are the records before the MARK -/
theorem recordsBefore_mark (Fm : Format V) {T : ℕ} (ts : Fin T → Fin V) (k : ℕ) (hk : k < T)
    (h : ts ⟨k, hk⟩ = Fm.MARK) : recordsBefore Fm ts (k + 1) = recordsBefore Fm ts k := by
  simp [recordsBefore, hk, recordAt_mark Fm ts ⟨k, hk⟩ h]

/-- what a record is: a YES or GIVEN at position k + 1 behind a MARK at k, with the line of k -/
theorem recordAt_some {Fm : Format V} {T : ℕ} {ts : Fin T → Fin V} {j : Fin T} {r : Record V}
    (h : recordAt Fm ts j = some r) :
    ∃ k, ∃ hk : k < T, j.val = k + 1 ∧ ts ⟨k, hk⟩ = Fm.MARK ∧ r.line = lineAt Fm ts k ∧
      ((ts j = Fm.YES ∧ r.kind = .yes) ∨ (ts j = Fm.GIVEN ∧ r.kind = .given)) := by
  have hj := j.isLt
  unfold recordAt at h
  split_ifs at h with h0 hm hy hg
  · obtain rfl := Option.some.inj h
    exact ⟨j.val - 1, by omega, by omega, hm, rfl, Or.inl ⟨hy, rfl⟩⟩
  · obtain rfl := Option.some.inj h
    exact ⟨j.val - 1, by omega, by omega, hm, rfl, Or.inr ⟨hg, rfl⟩⟩

/-! ### The parts and the main theorem -/

/-- **Part (i), the sampler's half**: logits that decide v with the gap the sampler rules need give every other token the
probability exactly 0 at every temperature of the claim, and the sampler can take no token but v -/
theorem sampler_forces {S : Sampler} {T0 : ℝ} (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) {z : Fin V → B16} {v : Fin V}
    {g : ℝ} (hz : Decides z v g) (hg : needGap T0 ≤ g) :
    (∀ θ : F32, Temp T0 θ → ∀ t : Fin V, t ≠ v → (S.probs θ z t).val = 0) ∧
      (∀ t : Fin V, CanTake S T0 z t → t = v) := by
  obtain ⟨hzs, hgapz⟩ := hz
  have hg4 : 4 ≤ g := by unfold needGap at hg; linarith
  set y : Fin V → F32 := fun u => F32.ofB16 (z u) with hy
  have hyv : ∀ u, (y u).val = (z u).val := fun u => F32.ofB16_val (z u)
  have hsmall : Small y := fun u => ⟨F32.ofB16_fin (hzs u).1, by rw [hyv]; exact (hzs u).2⟩
  have htop : ∀ u, (y u).val ≤ (y v).val := by
    intro u
    rw [hyv, hyv]
    by_cases huv : u = v
    · rw [huv]
    · have := hgapz u huv
      linarith
  have part1 : ∀ θ : F32, Temp T0 θ → ∀ t : Fin V, t ≠ v → (S.probs θ z t).val = 0 := by
    intro θ hθ t ht
    have hθpos : 0 < θ.val := lt_of_lt_of_le (by positivity) hθ.2.1
    have hθbig : θ.val ≤ 2 ^ 128 := F32.val_le hθ.1
    -- every entry before the normalisation is between 0 and 1; the top token's is 1
    have he : ∀ u, (S.exp (S.arg θ y u)).fin ∧ 0 ≤ (S.exp (S.arg θ y u)).val ∧ (S.exp (S.arg θ y u)).val ≤ 1 := by
      intro u
      obtain ⟨h1, h2⟩ := hS.arg_le θ y u hθ hsmall
      exact hS.exp_unit _ h1 h2
    have hev : (S.exp (S.arg θ y v)).val = 1 := hS.exp_zero _ (hS.arg_top θ y v hθ hsmall htop)
    -- the argument of t is at most -128, so its exponential underflows to 0
    have het : (S.exp (S.arg θ y t)).val = 0 := by
      obtain ⟨hxf, _⟩ := hS.arg_le θ y t hθ hsmall
      apply hS.exp_under _ hxf
      have herr := hS.arg_err θ y t v hθ hsmall htop
      have hdiff : (y t).val - (y v).val ≤ -g := by
        rw [hyv, hyv]
        have := hgapz t ht
        linarith
      have hsz : |(y t).val| + |(y v).val| ≤ 2 ^ 21 := by
        have h1 := (hsmall t).2
        have h2 := (hsmall v).2
        norm_num at h1 h2 ⊢
        linarith
      have hx : (S.arg θ y t).val ≤ ((y t).val - (y v).val) / θ.val +
          (|(y t).val| + |(y v).val|) / (2 ^ 20 * θ.val) + (2 : ℝ) ^ (-140 : ℤ) := by
        have := (abs_le.mp herr).2
        linarith
      have h1 : ((y t).val - (y v).val) / θ.val ≤ -g / θ.val := div_le_div_of_nonneg_right hdiff hθpos.le
      have h2 : (|(y t).val| + |(y v).val|) / (2 ^ 20 * θ.val) ≤ 2 / θ.val := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hθpos) hθpos]
        nlinarith [mul_le_mul_of_nonneg_right hsz hθpos.le]
      have h3 : -g / θ.val + 4 / θ.val ≤ -128 := by
        rw [← add_div, div_le_iff₀ hθpos]
        unfold needGap at hg
        linarith [hθ.2.2]
      have h4 : (2 : ℝ) ^ (-140 : ℤ) ≤ 2 / θ.val := by
        rw [le_div_iff₀ hθpos]
        calc (2 : ℝ) ^ (-140 : ℤ) * θ.val ≤ (2 : ℝ) ^ (-140 : ℤ) * 2 ^ 128 := by gcongr
          _ ≤ 2 := by norm_num
      have e2 : 2 / θ.val + 2 / θ.val = 4 / θ.val := by ring
      linarith
    show (S.norm (fun u => S.exp (S.arg θ y u)) t).val = 0
    exact hS.norm_zero _ he ⟨v, hev⟩ t het
  refine ⟨part1, ?_⟩
  intro t ht
  by_contra hne
  rcases ht with ⟨θ, hθ, hp⟩ | ⟨_, hmax⟩
  · exact hp (part1 θ hθ t hne)
  · have h1 := hmax v
    have h2 := hgapz t hne
    linarith

/-- **Part (i): forcing.**  At every mark p of a text of the shape above before which the checker made every record, every token
other than the token of the checker's verdict on the line of p (from the records before p) has probability exactly 0 at every
temperature of the claim, and the sampler can take no other token: the verdict after the mark is the checker's, with probability 1 -/
theorem forcing {C : Compiler V d H G m F Name Val Env} (hC : C.Correct Fm pass) {R : RuleSystem V Name Val Env}
    {c : Compiled V d H G m F Val} (hc : C.compile R = some c) {K : Kernel} (hK : pass.rules K)
    {S : Sampler} {T0 : ℝ} (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ c.gap)
    {T : ℕ} (ts : Fin T → Fin V) (hsh : Shape Fm ts) (p : Fin T) (hp : ts p = Fm.MARK)
    (hmade : R.Made (recordsBefore Fm ts p.val)) :
    (∀ θ : F32, Temp T0 θ → ∀ t : Fin V, t ≠ Fm.tok (R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val)) →
      (S.probs θ (pass.logits K c.file ts p) t).val = 0) ∧
    (∀ t : Fin V, CanTake S T0 (pass.logits K c.file ts p) t →
      t = Fm.tok (R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val))) :=
  sampler_forces hS hT0 (hC.gate R c hc K hK T ts hsh p hp hmade (hC.lookup R c hc K hK T ts hsh p hp hmade)) hgap

/-- **Part (ii), on texts: the induction over the text.**  On every text of the domain the checker made every record: the kind
of each record is the checker's verdict on its line from the records before it (by induction over the positions, with forcing
at the mark in front of each record) -/
theorem records_made {C : Compiler V d H G m F Name Val Env} (hC : C.Correct Fm pass) {R : RuleSystem V Name Val Env}
    {c : Compiled V d H G m F Val} (hc : C.compile R = some c) {K : Kernel} (hK : pass.rules K)
    {S : Sampler} {T0 : ℝ} (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ c.gap)
    {T : ℕ} (ts : Fin T → Fin V) (hts : Domain Fm S T0 (pass.logits K c.file) ts) :
    ∀ n : ℕ, R.Made (recordsBefore Fm ts n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · intro i hi
      simp [recordsBefore] at hi
    · have ihn := ih n (Nat.lt_succ_self n)
      by_cases hn : n < T
      · cases hr : recordAt Fm ts ⟨n, hn⟩ with
        | none =>
          simpa [recordsBefore, hn, hr] using ihn
        | some r =>
          simp only [recordsBefore, hn, dite_true, hr, Option.toList_some]
          refine RuleSystem.made_snoc ihn ?_
          -- the record at n stands behind a MARK at k = n - 1; forcing at k gives its kind
          obtain ⟨k, hk, hnk, hmk, hline, hkind⟩ := recordAt_some hr
          simp only at hnk
          subst hnk
          have hbefore : recordsBefore Fm ts (k + 1) = recordsBefore Fm ts k := recordsBefore_mark Fm ts k hk hmk
          have hmade : R.Made (recordsBefore Fm ts k) := ih k (by omega)
          have hf := (forcing hC hc hK hS hT0 hgap ts hts.shape ⟨k, hk⟩ hmk hmade).2
          have hnew : Fm.isNew (ts ⟨k + 1, hn⟩) := by
            rcases hkind with ⟨hy, _⟩ | ⟨hg, _⟩
            · rw [hy]; exact Or.inr (Or.inl rfl)
            · rw [hg]; exact Or.inr (Or.inr (Or.inr rfl))
          have hv := hf (ts ⟨k + 1, hn⟩) (hts.sampled ⟨k, hk⟩ ⟨k + 1, hn⟩ rfl hnew)
          rw [hbefore, hline]
          rcases hkind with ⟨hy, hrk⟩ | ⟨hg, hrk⟩
          · rw [hy] at hv
            rw [hrk]
            exact Fm.tok_eq_yes hv.symm
          · rw [hg] at hv
            rw [hrk]
            exact Fm.tok_eq_given hv.symm
      · simpa [recordsBefore, hn] using ihn

/-- **The main theorem, for any computation.**  For every computation `pass`, every rule system R that the compiler accepts
and that is sound, every kernel that meets the computation's rules, every sampler that meets the sampler rules up to the
temperature T0 (with the file's gap at least what they need), every text of the domain (its new tokens taken from the
computation's logits), and every mark p in it with YES directly after it: the checker approves the line of p from the records
before p, and the line is true, given that the givens are as written: its meaning holds in every environment in which the
meaning of every GIVEN record holds. -/
theorem main_general (pass : Pass V d H G m F) (C : Compiler V d H G m F Name Val Env) (hC : C.Correct Fm pass)
    (R : RuleSystem V Name Val Env) (hR : R.Sound) (c : Compiled V d H G m F Val) (hc : C.compile R = some c)
    (K : Kernel) (hK : pass.rules K)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ c.gap)
    {T : ℕ} (ts : Fin T → Fin V) (hts : Domain Fm S T0 (pass.logits K c.file) ts)
    (p q : Fin T) (hp : ts p = Fm.MARK) (hq : q.val = p.val + 1) (hyes : ts q = Fm.YES) :
    R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val) = .yes ∧
      ∀ env : Env, R.GivensHold (recordsBefore Fm ts p.val) env →
        R.meaning (recordsBefore Fm ts p.val) (lineAt Fm ts p.val) env := by
  have hmade := records_made hC hc hK hS hT0 hgap ts hts p.val
  have hnew : Fm.isNew (ts q) := by rw [hyes]; exact Or.inr (Or.inl rfl)
  have hv := (forcing hC hc hK hS hT0 hgap ts hts.shape p hp hmade).2 (ts q) (hts.sampled p q hq hnew)
  rw [hyes] at hv
  have hcheck := Fm.tok_eq_yes hv.symm
  exact ⟨hcheck, fun env hg => hR _ _ env hmade hcheck (RuleSystem.holds_of_made hR hmade env hg)⟩

/-- **THE MAIN THEOREM** (one full pass over the text for each new token).  On the host with the rotary base `base` and the
format `Fm`: for every rule system R that the compiler accepts and that is sound, every kernel that meets the machine's
kernel rules, every sampler that meets the sampler rules up to the temperature T0 (with the file's gap at least what they
need), every text of the domain (each new token taken from the logits of one full pass of the file over the text before it),
and every mark p in it with YES directly after it: the checker approves the line of p from the records before p, and the line
is true, given that the givens are as written: its meaning holds in every environment in which the meaning of every GIVEN
record holds. -/
theorem main {host : Net V d H G m F} {base : ℝ} (C : Compiler V d H G m F Name Val Env)
    (hC : C.Correct Fm (fullPass host Fm base))
    (R : RuleSystem V Name Val Env) (hR : R.Sound) (c : Compiled V d H G m F Val) (hc : C.compile R = some c)
    (K : Kernel) (hK : KernelRules K base host)
    (S : Sampler) (T0 : ℝ) (hS : SamplerRules S T0) (hT0 : 0 ≤ T0) (hgap : needGap T0 ≤ c.gap)
    {T : ℕ} (ts : Fin T → Fin V) (hts : Domain Fm S T0 ((fullPass host Fm base).logits K c.file) ts)
    (p q : Fin T) (hp : ts p = Fm.MARK) (hq : q.val = p.val + 1) (hyes : ts q = Fm.YES) :
    R.check (recordsBefore Fm ts p.val) (lineAt Fm ts p.val) = .yes ∧
      ∀ env : Env, R.GivensHold (recordsBefore Fm ts p.val) env →
        R.meaning (recordsBefore Fm ts p.val) (lineAt Fm ts p.val) env :=
  main_general (fullPass host Fm base) C hC R hR c hc K hK S T0 hS hT0 hgap ts hts p q hp hq hyes

/-! ## 9. The sampler rules can be met

A concrete sampler meets every rule S1 to S7: each of its operations is the exact real result, rounded once to a nearest fp32
number (`F32.rn`).  With it, inverse transform sampling never draws a token of probability 0 (`draws_ne_zero`, rule S0 for that
draw).  So the sampler rules are not empty (`samplerRules_nonempty`).  For the kernel rules, see HYPOTHESES.md. -/

namespace F32

/-- the fp32 bit pattern with sign s, exponent field e and fraction field f -/
def mk (s : Bool) (e f : ℕ) : F32 := BitVec.ofNat 32 ((if s then 2 ^ 31 else 0) + e * 2 ^ 23 + f)

theorem mk_fields (s : Bool) (e f : ℕ) (he : e < 256) (hf : f < 8388608) :
    (mk s e f).neg = s ∧ (mk s e f).ex = e ∧ (mk s e f).fr = f := by
  cases s
  · simp only [mk, neg, ex, fr, BitVec.toNat_ofNat, Bool.false_eq_true, ite_false, Nat.reducePow]
    refine ⟨?_, ?_, ?_⟩
    · simp only [decide_eq_false_iff_not, not_le]; omega
    · omega
    · omega
  · simp only [mk, neg, ex, fr, BitVec.toNat_ofNat, ite_true, Nat.reducePow]
    refine ⟨?_, ?_, ?_⟩
    · simp only [decide_eq_true_eq]; omega
    · omega
    · omega

/-- every m 2^k with m < 2^24 is a magnitude -/
theorem exists_mag (k : ℕ) : ∀ m : ℕ, m < 16777216 → k ≤ 253 → ∀ s : Bool, ∃ a : F32, a.neg = s ∧ a.fin ∧ a.mag = m * 2 ^ k := by
  induction k with
  | zero =>
    intro m hm _ s
    by_cases h : m < 8388608
    · obtain ⟨h1, h2, h3⟩ := mk_fields s 0 m (by norm_num) h
      exact ⟨mk s 0 m, h1, by simp [fin, h2], by simp [mag, h2, h3]⟩
    · obtain ⟨h1, h2, h3⟩ := mk_fields s 1 (m - 8388608) (by norm_num) (by omega)
      exact ⟨mk s 1 (m - 8388608), h1, by simp [fin, h2], by simp [mag, h2, h3]; omega⟩
  | succ k ih =>
    intro m hm hk s
    by_cases h : m < 8388608
    · obtain ⟨a, h1, h2, h3⟩ := ih (2 * m) (by omega) (by omega) s
      exact ⟨a, h1, h2, by rw [h3, pow_succ]; ring⟩
    · obtain ⟨h1, h2, h3⟩ := mk_fields s (k + 2) (m - 8388608) (by omega) (by omega)
      refine ⟨mk s (k + 2) (m - 8388608), h1, by simp [fin, h2]; omega, ?_⟩
      simp [mag, h2, h3]
      omega

/-- whole numbers up to 2^24 times a power of two (from 2^-149 to 2^103) are fp32 values -/
theorem exists_val (z e : ℤ) (hz : |z| ≤ 16777216) (he : -149 ≤ e) (he' : e ≤ 103) :
    ∃ a : F32, a.fin ∧ a.val = z * (2 : ℝ) ^ e := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + 149 by omega)
  have key : ∀ (m k : ℕ) (z : ℤ), m < 16777216 → k ≤ 253 → |z| = m → ∃ a : F32, a.fin ∧ a.ival = z * 2 ^ k := by
    intro m k z hm hk hzm
    obtain ⟨a, h1, h2, h3⟩ := exists_mag k m hm hk (decide (z < 0))
    refine ⟨a, h2, ?_⟩
    unfold ival; rw [h1, h3]
    by_cases hneg : z < 0
    · simp [hneg]; rw [abs_of_neg hneg] at hzm; rw [← hzm]; ring
    · simp [hneg]; rw [abs_of_nonneg (by omega)] at hzm; rw [← hzm]
  have fin' : ∃ a : F32, a.fin ∧ a.ival = z * 2 ^ k := by
    by_cases h24 : |z| = 16777216
    · obtain ⟨a, h1, h2⟩ := key 8388608 (k + 1) (z / 2) (by norm_num) (by omega) (by
        rcases abs_eq (by norm_num : (0:ℤ) ≤ 16777216) |>.mp h24 with h | h <;> rw [h] <;> norm_num)
      refine ⟨a, h1, ?_⟩
      rw [h2, pow_succ]
      rcases abs_eq (by norm_num : (0:ℤ) ≤ 16777216) |>.mp h24 with h | h <;> rw [h] <;> norm_num <;> ring
    · have h9 : (z.natAbs : ℤ) = |z| := (Int.abs_eq_natAbs z).symm
      exact key z.natAbs k z (by omega) (by omega) (by simp)
  obtain ⟨a, h1, h2⟩ := fin'
  refine ⟨a, h1, ?_⟩
  unfold val
  rw [h2]
  have : e = (k : ℤ) + (-149) := by omega
  rw [this, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  push_cast; rw [zpow_natCast]; ring

/-- the fp32 number +0 -/
def zero : F32 := 0#32

theorem zero_fin : zero.fin := by decide

theorem zero_val : zero.val = 0 := by simp [zero, val, ival, mag, ex, fr, neg]

/-- the finite fp32 numbers -/
noncomputable def finites : Finset F32 := Finset.univ.filter fun a => a.fin

theorem finites_nonempty : finites.Nonempty := ⟨zero, by simp [finites, zero_fin]⟩

/-- **round to nearest**: a finite fp32 number nearest to t, and +0 for t = 0 -/
noncomputable def rn (t : ℝ) : F32 :=
  if t = 0 then zero else Classical.choose (finites.exists_min_image (fun b => |t - b.val|) finites_nonempty)

theorem rn_fin (t : ℝ) : (rn t).fin := by
  unfold rn
  split_ifs with h
  · exact zero_fin
  · have := (Classical.choose_spec (finites.exists_min_image (fun b => |t - b.val|) finites_nonempty)).1
    simpa [finites] using this

theorem rn_near (t : ℝ) (b : F32) (hb : b.fin) : |t - (rn t).val| ≤ |t - b.val| := by
  unfold rn
  split_ifs with h
  · rw [zero_val, h]; simp
  · exact (Classical.choose_spec (finites.exists_min_image (fun b => |t - b.val|) finites_nonempty)).2 b
      (by simp [finites, hb])

theorem rn_zero : rn 0 = zero := by simp [rn]

theorem rn_exact {t : ℝ} {b : F32} (hb : b.fin) (ht : t = b.val) : (rn t).val = t := by
  have := rn_near t b hb
  rw [← ht, sub_self, abs_zero] at this
  have h0 := abs_nonpos_iff.mp this
  linarith

theorem rn_nonpos {t : ℝ} (ht : t ≤ 0) : (rn t).val ≤ 0 := by
  rcases le_or_gt (rn t).val 0 with h | hc
  · exact h
  · have := rn_near t zero zero_fin
    rw [zero_val, sub_zero, abs_of_nonpos ht, abs_of_neg (show t - (rn t).val < 0 by linarith)] at this
    linarith

theorem rn_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (rn t).val := by
  rcases le_or_gt 0 (rn t).val with h | hc
  · exact h
  · have := rn_near t zero zero_fin
    rw [zero_val, sub_zero, abs_of_nonneg ht, abs_of_pos (show 0 < t - (rn t).val by linarith)] at this
    linarith

theorem rn_le {t : ℝ} {b : F32} (hb : b.fin) (ht : t ≤ b.val) : (rn t).val ≤ b.val := by
  rcases le_or_gt (rn t).val b.val with h | hc
  · exact h
  · have := rn_near t b hb
    rw [abs_of_neg (show t - (rn t).val < 0 by linarith), abs_of_nonpos (show t - b.val ≤ 0 by linarith)] at this
    linarith

/-- a nonzero fp32 value is at least 2^-149 in size -/
theorem val_abs_ge {a : F32} (h : a.val ≠ 0) : (2 : ℝ) ^ (-149 : ℤ) ≤ |a.val| := by
  have hm : a.mag ≠ 0 := by
    intro hm
    apply h
    simp [val, ival, hm]
  have hm1 : (1 : ℝ) ≤ a.mag := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have habs : |(a.ival : ℝ)| = a.mag := by
    unfold ival
    split_ifs <;> simp
  have hp : (0 : ℝ) < (2 : ℝ) ^ (-149 : ℤ) := by positivity
  unfold val
  rw [abs_mul, habs, abs_of_pos hp]
  nlinarith

/-- a number below half of the smallest fp32 number rounds to 0 -/
theorem rn_tiny {t : ℝ} (h0 : 0 ≤ t) (ht : t < (2 : ℝ) ^ (-150 : ℤ)) : (rn t).val = 0 := by
  by_contra hne
  have h1 := val_abs_ge hne
  have h2 := rn_near t zero zero_fin
  rw [zero_val, sub_zero, abs_of_nonneg h0] at h2
  have h3 : |(rn t).val| ≤ |t - (rn t).val| + t := by
    have := abs_sub_abs_le_abs_sub (rn t).val t
    rw [abs_sub_comm, abs_of_nonneg h0] at this
    linarith
  have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = 1 + (-150) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  linarith

/-- the rounding error of fp32: at most 2^-24 of the value, plus 2^-150 -/
theorem rn_err {t : ℝ} (ht : |t| ≤ (2 : ℝ) ^ (100 : ℤ)) : |(rn t).val - t| ≤ |t| / 2 ^ 24 + (2 : ℝ) ^ (-150 : ℤ) := by
  have main : ∀ e : ℤ, -149 ≤ e → e ≤ 103 → |t| < 2 ^ 24 * (2 : ℝ) ^ e → |(rn t).val - t| ≤ (2 : ℝ) ^ e / 2 := by
    intro e h1 h2 h3
    have hp : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hz : |round (t / (2 : ℝ) ^ e)| ≤ 16777216 := by
      have h4 : |t / (2 : ℝ) ^ e| < 2 ^ 24 := by rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]; exact h3
      have h5 := abs_sub_round (t / (2 : ℝ) ^ e)
      have h6 : |(round (t / (2 : ℝ) ^ e) : ℝ)| < 2 ^ 24 + 1 := by
        have := abs_sub_abs_le_abs_sub ((round (t / (2 : ℝ) ^ e) : ℝ)) (t / (2 : ℝ) ^ e)
        rw [abs_sub_comm] at this
        linarith
      have h7 : |round (t / (2 : ℝ) ^ e)| < 16777217 := by
        have e7 : (2 : ℝ) ^ 24 + 1 = 16777217 := by norm_num
        rw [e7] at h6
        exact_mod_cast h6
      omega
    obtain ⟨b, hb1, hb2⟩ := exists_val _ e hz h1 h2
    have h8 := rn_near t b hb1
    rw [abs_sub_comm]
    refine h8.trans ?_
    rw [hb2]
    have h5 := abs_sub_round (t / (2 : ℝ) ^ e)
    have e9 : t - (round (t / (2 : ℝ) ^ e) : ℝ) * (2 : ℝ) ^ e =
        (t / (2 : ℝ) ^ e - round (t / (2 : ℝ) ^ e)) * (2 : ℝ) ^ e := by
      field_simp
    rw [e9, abs_mul, abs_of_pos hp]
    nlinarith
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-150 : ℤ) := by positivity
  by_cases hs : |t| < (2 : ℝ) ^ (-126 : ℤ)
  · have := main (-149) (by norm_num) (by norm_num) (by
      calc |t| < (2 : ℝ) ^ (-126 : ℤ) := hs
        _ ≤ 2 ^ 24 * (2 : ℝ) ^ (-149 : ℤ) := by norm_num [zpow_neg])
    have e1 : (2 : ℝ) ^ (-149 : ℤ) / 2 = (2 : ℝ) ^ (-150 : ℤ) := by
      rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [e1] at this
    exact this.trans (le_add_of_nonneg_left (by positivity))
  · rw [not_lt] at hs
    have hpos : 0 < |t| := lt_of_lt_of_le (by positivity) hs
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hpos (by norm_num : (1 : ℝ) < 2)
    have hn3 : -127 < n := by
      have : (2 : ℝ) ^ (-126 : ℤ) < (2 : ℝ) ^ (n + 1) := lt_of_le_of_lt hs hn2
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      omega
    have hn4 : n ≤ 100 := by
      have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (100 : ℤ) := hn1.trans ht
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
    have e2 : (2 : ℝ) ^ n = 2 ^ 23 * (2 : ℝ) ^ (n - 23) := by
      rw [show (2 : ℝ) ^ 23 = (2 : ℝ) ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    have e3 : (2 : ℝ) ^ (n + 1) = 2 ^ 24 * (2 : ℝ) ^ (n - 23) := by
      rw [show (2 : ℝ) ^ 24 = (2 : ℝ) ^ (24 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    have := main (n - 23) (by omega) (by omega) (by rw [← e3]; exact hn2)
    rw [e2] at hn1
    have hx : (0 : ℝ) < (2 : ℝ) ^ (n - 23) := by positivity
    have e4 : (2 : ℝ) ^ (n - 23) / 2 = 2 ^ 23 * (2 : ℝ) ^ (n - 23) / 2 ^ 24 := by ring
    rw [e4] at this
    have h5 : 2 ^ 23 * (2 : ℝ) ^ (n - 23) / 2 ^ 24 ≤ |t| / 2 ^ 24 := by gcongr
    linarith

/-- the fp32 number 1 -/
def one : F32 := BitVec.ofNat 32 1065353216

theorem one_fin : one.fin := by decide

theorem one_val : one.val = 1 := by
  have hn : one.neg = false := by decide
  have hm : one.mag = 2 ^ 149 := by decide
  simp only [val, ival, hn, hm, Bool.false_eq_true, ite_false]
  norm_num

end F32

/-- e^-128 is below half of the smallest fp32 number -/
theorem exp_neg128_lt : Real.exp (-128) < (2 : ℝ) ^ (-150 : ℤ) := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (32 : ℝ) < Real.exp 4 := by
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (32 : ℝ) < 2.7 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := by gcongr
  have h128 : (2 : ℝ) ^ 160 < Real.exp 128 := by
    have e : Real.exp 128 = Real.exp 4 ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (2 : ℝ) ^ 160 = 32 ^ 32 := by norm_num
      _ < Real.exp 4 ^ 32 := by gcongr
  rw [Real.exp_neg, show (2 : ℝ) ^ (-150 : ℤ) = ((2 : ℝ) ^ 150)⁻¹ by norm_num,
    inv_lt_inv₀ (Real.exp_pos _) (by positivity)]
  calc (2 : ℝ) ^ 150 < 2 ^ 160 := by norm_num
    _ < Real.exp 128 := h128

/-- the largest value of fp32 logits (0 when there is no token) -/
noncomputable def maxVal (y : Fin V → F32) : ℝ := ⨆ u, (y u).val

theorem le_maxVal (y : Fin V → F32) (t : Fin V) : (y t).val ≤ maxVal y := by
  unfold maxVal
  exact le_ciSup (Set.finite_range fun u => (y u).val).bddAbove t

theorem maxVal_eq {y : Fin V → F32} {w : Fin V} (hw : ∀ t, (y t).val ≤ (y w).val) : maxVal y = (y w).val := by
  have : Nonempty (Fin V) := ⟨w⟩
  apply le_antisymm _ (le_maxVal y w)
  unfold maxVal
  exact ciSup_le hw

/-- **A sampler that meets the sampler rules**: each operation is the exact real result, rounded once to a nearest fp32 number
(+0 for 0): arg θ y t = RN((y_t - max y)/θ), exp x = RN(e^x), norm e t = RN(e_t / (the exact sum of all e)) -/
noncomputable def rnSampler : Sampler where
  arg θ y t := F32.rn (((y t).val - maxVal y) / θ.val)
  exp x := F32.rn (Real.exp x.val)
  norm e t := F32.rn ((e t).val / ∑ u, (e u).val)

/-- **The sampler rules can be met**, at every temperature bound T0 -/
theorem rnSampler_rules (T0 : ℝ) : SamplerRules rnSampler T0 where
  arg_top := by
    intro V θ y w hθ hy hw
    show (F32.rn (((y w).val - maxVal y) / θ.val)).val = 0
    rw [maxVal_eq hw, sub_self, zero_div, F32.rn_zero, F32.zero_val]
  arg_le := by
    intro V θ y t hθ hy
    have hθpos : 0 < θ.val := lt_of_lt_of_le (by positivity) hθ.2.1
    refine ⟨F32.rn_fin _, F32.rn_nonpos ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [le_maxVal y t]) hθpos.le
  arg_err := by
    intro V θ y t w hθ hy hw
    show |(F32.rn (((y t).val - maxVal y) / θ.val)).val - ((y t).val - (y w).val) / θ.val| ≤ _
    rw [maxVal_eq hw]
    have hθpos : 0 < θ.val := lt_of_lt_of_le (by positivity) hθ.2.1
    set u := ((y t).val - (y w).val) / θ.val with hu
    have hab : |(y t).val - (y w).val| ≤ |(y t).val| + |(y w).val| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (y t).val, le_abs_self (y w).val],
        by linarith [le_abs_self (y t).val, neg_abs_le (y w).val]⟩
    have hsz : |u| ≤ (|(y t).val| + |(y w).val|) / θ.val := by
      rw [hu, abs_div, abs_of_pos hθpos]
      gcongr
    have hsz' : |u| * θ.val ≤ |(y t).val| + |(y w).val| := (le_div_iff₀ hθpos).mp hsz
    have hbig : |u| ≤ (2 : ℝ) ^ (100 : ℤ) := by
      have h1 := (hy t).2
      have h2 := (hy w).2
      have hA : |(y t).val| + |(y w).val| ≤ 2 ^ 37 * θ.val := by
        calc |(y t).val| + |(y w).val| ≤ 2 ^ 21 := by norm_num at h1 h2 ⊢; linarith
          _ = 2 ^ 37 * (2 : ℝ) ^ (-16 : ℤ) := by norm_num
          _ ≤ 2 ^ 37 * θ.val := by gcongr; exact hθ.2.1
      have h3 : |u| ≤ 2 ^ 37 := le_trans hsz ((div_le_iff₀ hθpos).mpr hA)
      calc |u| ≤ 2 ^ 37 := h3
        _ ≤ (2 : ℝ) ^ (100 : ℤ) := by norm_num
    have herr := F32.rn_err hbig
    have h3 : |u| / 2 ^ 24 ≤ (|(y t).val| + |(y w).val|) / (2 ^ 20 * θ.val) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hθpos)]
      nlinarith [abs_nonneg u, abs_nonneg (y t).val, abs_nonneg (y w).val]
    have h4 : (2 : ℝ) ^ (-150 : ℤ) ≤ (2 : ℝ) ^ (-140 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  exp_zero := by
    intro x hx
    show (F32.rn (Real.exp x.val)).val = 1
    rw [hx, Real.exp_zero]
    exact F32.rn_exact F32.one_fin F32.one_val.symm
  exp_unit := by
    intro x _ hx
    refine ⟨F32.rn_fin _, F32.rn_nonneg (Real.exp_pos _).le, ?_⟩
    have h := F32.rn_le F32.one_fin (show Real.exp x.val ≤ F32.one.val by
      rw [F32.one_val]; exact Real.exp_le_one_iff.mpr hx)
    rwa [F32.one_val] at h
  exp_under := by
    intro x _ hx
    apply F32.rn_tiny (Real.exp_pos _).le
    calc Real.exp x.val ≤ Real.exp (-128) := Real.exp_le_exp.mpr hx
      _ < (2 : ℝ) ^ (-150 : ℤ) := exp_neg128_lt
  norm_zero := by
    intro V e _ _ t ht
    show (F32.rn ((e t).val / ∑ u, (e u).val)).val = 0
    rw [ht, zero_div, F32.rn_zero, F32.zero_val]

/-- the running sum of the probabilities of the tokens before position n -/
noncomputable def runSum (p : Fin V → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, if h : i < V then p ⟨i, h⟩ else 0

/-- inverse transform sampling with the uniform number u draws the token t: the first token whose running sum exceeds u -/
def Draws (p : Fin V → ℝ) (u : ℝ) (t : Fin V) : Prop :=
  u < runSum p (t.val + 1) ∧ ∀ s : Fin V, s < t → ¬ u < runSum p (s.val + 1)

/-- **Rule S0 for this draw**: with a uniform number u >= 0, the drawn token never has probability 0 -/
theorem draws_ne_zero {p : Fin V → ℝ} {u : ℝ} (hu : 0 ≤ u) {t : Fin V} (h : Draws p u t) : p t ≠ 0 := by
  intro h0
  have hS : runSum p (t.val + 1) = runSum p t.val := by
    simp only [runSum, Finset.sum_range_succ, t.isLt, dite_true, Fin.eta, h0, add_zero]
  rcases Nat.eq_zero_or_pos t.val with ht | ht
  · have h1 := h.1
    rw [hS, ht] at h1
    simp [runSum] at h1
    linarith
  · apply h.2 ⟨t.val - 1, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
    show u < runSum p (t.val - 1 + 1)
    rw [show t.val - 1 + 1 = t.val by omega, ← hS]
    exact h.1

/-- the sampler rules have a model -/
theorem samplerRules_nonempty (T0 : ℝ) : ∃ S : Sampler, SamplerRules S T0 := ⟨rnSampler, rnSampler_rules T0⟩

end TM

#print axioms TM.main
#print axioms TM.main_general
#print axioms TM.forcing
#print axioms TM.sampler_forces
#print axioms TM.records_made
#print axioms TM.RuleSystem.holds_of_made
#print axioms TM.rnSampler_rules
#print axioms TM.draws_ne_zero
#print axioms TM.samplerRules_nonempty
