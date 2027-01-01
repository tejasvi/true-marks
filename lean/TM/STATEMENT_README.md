# The general statement in Lean: TM/Statement.lean (version 0.3, 2026-12-31)

Changes since version 0.1, which the review read (kept in `versions/Statement_v0_1.lean.txt`):

- 0.2, the review's additions:
  - The computation is a parameter, `Pass`. `fullPass` is one full pass of the network over the text for each new token.
    `main_general` holds for every computation, and `main` names `fullPass`.
  - The sampler draws from the file's logits as they are: any change of the logits before the sampler is outside the claim.
  - Section 9 proves that the sampler rules have a model.
- 0.3, two repairs from the attack on vacuity:
  - `KernelRules` includes `EqRowsW`.
  - `GateLemma` assumes `Made` for the records before the mark, as `LookUpLemma` does.
- The format's fields are named `MARK`, `YES`, `NO`, `GIVEN`, since `given` cannot be a term name in this Lean and Mathlib.

What this is: the statement of the claim of BRIEF.md, for every rule system that the compiler accepts, written in Lean 4
(Lean 4.35.0-rc3, Mathlib c55e6e78, as the joint paper) on the network semantics and the machine contract of the joint
paper. The line format is FORMAT.md version 1.0. It is meant to be read before any proof work starts.

Files (paths relative to the Lean folder, one level above this file):

- `TM/Statement.lean`: the statement; it imports only `NetSem2.Contract3`.
- `NetSem/B16.lean`, `NetSem/Kernel.lean`, `NetSem2/Contract.lean`, `NetSem2/Contract3.lean`: copied unchanged from the joint
  paper's Lean library; `COPIED.sha256` holds their sha256, which match the published files byte for byte.
- `lakefile.toml`, `lean-toolchain`: the toolchain and the Mathlib revision.
- `TM/STATEMENT_ELAB.txt`: the output of the elaboration, with the `#print axioms` lines and the sha256 of every source.

Status of version 0.3 (sha256 of TM/Statement.lean in STATEMENT_ELAB.txt):

- Every definition is complete, no axiom is added, and the file contains no `sorry`. It elaborates with no error and no
  warning.
- The main theorem and its parts are **proven from their hypotheses**: `sampler_forces`, `forcing`, `records_made`,
  `RuleSystem.holds_of_made`, `main_general`, `main`. `#print axioms TM.main` shows only propext, Classical.choice and
  Quot.sound.
- This does not mean the claim is proven. Its content now lies in its hypotheses, and these are not yet proven for any real
  object:
  - the compiler's specification `Compiler.Correct`, above all THE LOOK-UP LEMMA and THE GATE LEMMA, which become theorems
    when a concrete compiler replaces the abstract one;
  - the soundness obligation `R.Sound` of each rule system;
  - the machine's kernel rules (`KernelRules`), which are tested, not proven.
  The sampler rules have a model (section 9). See "What keeps the theorem from being empty" below and HYPOTHESES.md.

Connected pieces (2027-01-01; the statement itself is unchanged):

- TM/Interface.lean, version 1.2 (frozen, TM/INTERFACE_1_2.sha256), splits the compiler's obligations into four lemmas, one for
  each group of added layers: (P) the parse, (L) the look-up, (G) the arithmetic and the decision, (V) the host's layers and the
  head. It also fixes what holds between the groups and the host facts they share.
- TM/Glue.lean proves `Compiler.Correct` for the concrete compiler from the host facts, the four lemmas and the facts of
  System 1 (`TM.glueCorrect`; only the standard axioms).
- One sentence of Statement.lean is superseded: the docstring of `Pass` says that a step-by-step run with a key-value cache
  needs its own `Pass`. It does not, by the row-by-row argument of HYPOTHESES.md section 3, point 8. The docstring changes with
  the next version of the statement.

## The definitions in plain words

### 1. Tokens, verdicts and records

- `Verdict`: the three answers of the checker, YES, NO and GIVEN.
- `Format V`: the four new tokens `MARK`, `YES`, `NO` and `GIVEN` (ids 151669 to 151672 in Qwen3-4B's vocabulary), which must
  be four different tokens, and the line-break tokens: every token whose text ends with a line feed. (The field names are in
  capitals because `given` cannot stand as a name in a term in this Lean and Mathlib.)
- `Format.isNew t`: t is one of the four new tokens.
- `Format.tok v`: the token of the verdict v.
- `Kind`: the two kinds of record, YES (approved as proven) and GIVEN (accepted as an assumption); `Kind.verdict` is the verdict
  that makes a record of that kind.
- `Record V`: a kind and a line.

### 2. Texts

A text is a token sequence `ts : Fin T → Fin V`, as in the joint paper. Positions count from 0.

- `lastBreak ts p`: the position of the last line-break token before position p, if there is one.
- `lineAt ts p` (rule A): the line of position p as the checker reads it. It is everything after the last line-break token
  before p, up to p, with that break token in front as its first token. If no line-break token stands before p, it is the
  whole text before p. The checker sees the break token because FORMAT.md section 2 accepts only nine break tokens in front of
  a line and refuses the others.
- `recordAt ts j`: if the token at j is YES or GIVEN and the token before it is a MARK, the record of that kind with the line
  of that MARK. Otherwise nothing: a YES, NO or GIVEN anywhere else means nothing, and a NO never makes a record.
- `recordsBefore ts p`: the records at the positions before p, in the order of the text.
- `Shape ts`: at most 4,096 tokens, and no new token among the first 32 positions (the chat template's fixed first lines).
- `upTo ts p`: the text up to and including position p: what the model has read when it writes the token after p.

### 3. Rule systems

- `RuleSystem V Name Val Env` has four parts:
  - `check rs l`: the checker's verdict on the line l from the records rs before it;
  - `meaning rs l env`: what the line l says about the environment env, in the context of the records rs before it;
  - `defines l`: the name the line defines and the value it gives that name, if any;
  - `uses l`: the names the line mentions, in order, the name it defines included. These are what the checker must look up.
- `AllHold rs env`: every record of rs holds in env, each in the context of the records before it.
- `GivensHold rs env`: every GIVEN record of rs holds in env. This is "the givens are as written".
- `Made rs`: the checker made the records. The kind of each record is the checker's verdict on its line from the records
  before it.
- `Sound` (the soundness obligation, proved once per rule system): if the checker made the records, says YES on a line, and
  every record holds in env, then the line holds in env.
- `lookup rs n`: the value of the record that defines the name n, or absent if there is none.
- `DefinesOnce` (a name is defined at most once): the checker answers NO on every line that defines a name that an earlier
  record defines.
- `ByName` (memory by name only): two lists of records that give every name the line uses the same look-up give the line the
  same verdict.

### 4. The file and the machine

- `File`: what the compiler adds to the host Qwen3-4B. Layers in front of the host's layers, and new input rows and new head
  rows for the new tokens. Nothing else changes.
- `File.net host Fm Fl`: the network of the file. The added layers come first, then the host's layers. The new tokens use the
  new rows; every other token uses the host's rows.
- `File.stream K host Fm Fl k ts`: the residual stream of a text after the first k added layers.
- `shapes`, `normLens`: the matrix shapes and norm lengths of a network of the host's sizes. For Qwen3-4B these are exactly the
  joint paper's `Ws4B`.
- `EqRowsW K Ws Tmax`: in one call of the matrix product, two outputs whose weight rows are equal are equal, for the shapes Ws
  and texts of at most Tmax tokens. This is word for word the joint paper's tested clause, and it is not part of contract v3.
- `KernelRules K base host`: the kernel meets contract v3 of the joint paper (`Kernel.Ok3`) and `EqRowsW`. The norm constant
  is 10^-6, the rotary base is the host's, texts have up to 4,096 tokens, and the shapes are the host's. These are the same
  two rules as in the joint paper's final theorem (`correct_S85_on`). Any rule that the look-up by name needs beyond them will
  be named and added to this definition.
- `NextLogits V`: the logits that a computation gives for the token after a position.
- `Pass`, **the computation**: what the machine computes when it writes the token after position p.
  - `rules`: the kernel rules under which this computation is analysed;
  - `stream K Fl k ts p`: the residual stream at p after the first k added layers;
  - `logits K Fl ts p`: the logits for the token after p.
- `fullPass host Fm base`: the computation of this version. When it writes the token after p, the machine runs the whole
  network once over the text up to p and reads row p, and its kernel meets `KernelRules`. A step-by-step run with a key-value
  cache is a different computation. It gets its own `Pass`, whose rules must name the order of operations and the functions
  of the cached kernels. Two warnings apply there:
  - proof2weights proves cached decoding equal to full recomputation only for its own fixed operations;
  - fused multiply-add under chunked prefill can turn an exact 0 into ±2^-23 or 2^-16.
  So every argument that rests on an exact 0 or an exact equality must fix contraction and chunking in the rules, or be shown
  robust to them.

### 5. fp32 numbers and the sampler

- `F32`: 32 stored bits, with exponent, fraction, sign, magnitude, finiteness and real value defined as `B16` defines them for
  bf16. `F32.ofB16` is the exact widening of a bf16 number (its 16 bits followed by 16 zero bits).
- `Sampler`: three fp32 operations, which can be any functions.
  - `arg θ y t` is the argument of the exponential for the token t: (y_t - max y)/θ in fp32. It may be computed as
    y_t/θ - max(y/θ), as the common samplers do, or as (y_t - max y)/θ.
  - `exp` is the exponential in fp32.
  - `norm e t` is e_t divided by the sum of all e, in fp32, with the sum in any order.
- `Sampler.probs θ z`: the probabilities at temperature θ from the bf16 logits z. The logits are widened to fp32 exactly, and
  then p_t = exp((z_t - max z)/θ) / (the sum over all tokens).
- `Temp T0 θ`: the temperatures of the claim. These are the fp32 numbers θ with 2^-16 <= θ <= T0. Smaller temperatures count as
  greedy decoding.
- `Small y`: fp32 logits that are finite and at most 2^20 in size.
- `SamplerRules S T0`: the new named rules of the machine for the sampler, each to be tested. They are stated for temperatures of
  the claim and logits that are `Small`.
  - (S1) A token with the largest logit gets the argument 0.
  - (S2) Every argument is finite and at most 0.
  - (S3) Every argument equals (y_t - max y)/θ up to rounding. The error is at most 2^-20 times the sizes of the two logits,
    divided by θ, plus 2^-140.
  - (S4) exp(0) = 1.
  - (S5) The exponential of a finite number at most 0 is finite and between 0 and 1.
  - (S6) Underflow: the exponential of a finite number at most -128 is exactly 0.
  - (S7) The normalisation keeps an exact 0. If every entry is finite and between 0 and 1 and some entry is 1, then an entry 0
    gets the probability 0.
- `CanTake S T0 z t` is "a token the sampler can take". It is a token with nonzero probability at some temperature of the claim,
  or, for greedy decoding, a token with the largest logit. Rule S0 (tested with draws: the sampler never returns a token whose
  probability is exactly 0; top-k and top-p only remove tokens and keep the most likely one) is why every sampled token
  satisfies `CanTake`.
- `Decides z v g`: the logits z decide the token v with the gap g. Every logit is finite and at most 2^20 in size, and every
  other token's logit lies at least g below the logit of v.
- `needGap T0 = 128 T0 + 4`: the gap the sampler rules need at temperatures up to T0.
- **Logit modifiers are outside the claim.** The sampler takes its token from the computation's logits exactly as they come.
  The chain is `Domain.sampled` → `CanTake` → `Sampler.probs`, and nothing in it changes a logit. Any setting that changes the
  logits before the sampler is therefore not covered: repetition or presence penalties, a logit bias, a grammar or other
  constrained decoding. The released settings use none of them. Top-k and top-p only remove tokens and keep the most likely
  one, so they stay inside, through rule S0.

### 6. The compiler and its specification

- `Compiled`: what the compiler returns for a rule system.
  - the file;
  - `lookDepth` and `lookRead`, which say where the look-up results stand: after the first `lookDepth` added layers, read from
    the row at the mark (the result of the i-th look-up of the line, a value or absent);
  - `gap`, the logit gap its gate layers guarantee at every mark.
- `Compiler`: a function from rule systems to compiled files. It returns nothing when it does not accept the rule system. It is
  abstract at this stage.
- `LookUpsRight Fm pass K R c ts p`: the look-ups at the mark p are right. For the i-th name the line of p uses, the file's
  look-up is the value of the record with that name before p, or absent exactly when there is none. The look-up is read from
  the row at p after the look-up layers, as the computation computes it.
- `LookUpLemma Fm pass C` (point 6 of the brief; decisive test A proves it for the concrete compiler). Take any rule system
  the compiler accepts, any kernel that meets the computation's rules, any text of the right shape, and any mark p in it
  before which the checker made every record. Then the look-ups at p are right.
- `GateLemma Fm pass C`: take a mark of a text of the right shape, before which the checker made every record and at which the
  look-ups are right. There the logits for the next token decide the token of the checker's verdict, with the compiler's gap.
- `Compiler.Correct C Fm pass`: the specification, for a computation. The compiler accepts only rule systems with `ByName`
  and `DefinesOnce`, and the look-up lemma and the gate lemma hold.

### 7. The domain

- `Domain Fm S T0 next ts`: the texts the claim speaks about. The whole text counts: the chat template, the user's turns and
  the model's turns. It has the right shape, and every new token in it is one that the sampler can take at its place from
  `next`. Here `next` is the file's logits for that place, as the computation gives them from the text before it. So a user's
  turn contains no new token. A new token that the file could not have written at its place, such as a forged YES, puts the
  text outside the domain.

### 8. The theorems (all proven from their hypotheses)

- `Format.tok_eq_yes`, `Format.tok_eq_given`: the token of a verdict is YES (GIVEN) only for the verdict YES (GIVEN).
- `RuleSystem.holds_of_made` (part (ii), on records; in section 3): if the rule system is sound and the checker made the
  records, then in every environment in which the givens are as written, every record holds. `RuleSystem.made_snoc`: one more
  record made by the checker keeps the list made by the checker.
- Facts used in the proofs:
  - `F32.ofB16_val` and `F32.ofB16_fin`: the widening keeps the value and finiteness;
  - `F32.val_le`: a finite fp32 number is at most 2^128;
  - `recordAt_mark`, `recordsBefore_mark`, `recordAt_some`: a MARK is never a record; the records before the position after a
    MARK are those before the MARK; a record is a YES or GIVEN directly behind a MARK, carrying that MARK's line.
- `sampler_forces` (part (i), the sampler's half): suppose the logits decide v with at least the gap the sampler rules need.
  Then every other token gets probability exactly 0 at every temperature of the claim, and the sampler can take no token but
  v. The argument of every other token is at most -128 by S3, so it underflows to 0 by S6; S7 keeps the 0.
- `forcing` (part (i)): take a mark p in a text of the right shape, before which the checker made every record. Then every
  token other than the checker's verdict on the line of p has probability exactly 0, and the sampler can take no other
  token. So the verdict after the mark is the checker's, with probability 1. It follows from the look-up lemma, the gate
  lemma and `sampler_forces`.
- `records_made` (part (ii), on texts): on every text of the domain, the checker made every record. The proof is a strong
  induction over the positions, using forcing at the mark in front of each record and the domain's rule that every new token
  is one the sampler can take.
- `main_general`: the main theorem for any computation `pass`.
- `main`: `main_general` for `fullPass`; see below.

### 9. The sampler rules can be met

- `F32.rn t`: a finite fp32 number nearest to t, and +0 for t = 0. Proven about it:
  - finite and nearest;
  - exact on fp32 values;
  - keeps the sign and keeps a bound that is an fp32 value;
  - rounds every number below 2^-150 to 0;
  - its error is at most |t|/2^24 + 2^-150 for |t| <= 2^100.
- `rnSampler`: arg = RN((y_t - max y)/θ), exp = RN(e^x), norm = RN(e_t / exact sum). `rnSampler_rules T0` proves that it meets
  S1 to S7 for every T0, and `samplerRules_nonempty` states that a model exists.
- `Draws p u t`: inverse transform sampling with the uniform number u draws t, the first token whose running sum of
  probabilities exceeds u. `draws_ne_zero` (rule S0 for this draw): for u >= 0, a drawn token never has probability 0.

## The main theorem, read aloud

Take the computation `fullPass`: one full pass of the file over the text for each new token. Take any rule system R that the
compiler accepts and that is sound, and any kernel that meets the machine's kernel rules (contract v3 and EqRowsW). Take any
sampler that meets the sampler rules up to the temperature T0 >= 0, where the file's gap is at least 128 T0 + 4. Take any
text of at most 4,096 tokens, with no new token among its first 32 positions, in which every new token is one that the
sampler can take at its place from the file's logits there (so a user's turn holds no new token, and a forged verdict that
the file would not write puts the text outside the claim). Take any mark p in it with YES directly after it. Then:

1. the checker approves the line of p from the records before p (`R.check ... = .yes`); and
2. the line is true, given that the givens are as written. In every environment in which the meaning of every GIVEN record
   holds, the meaning of the line holds.

## What keeps the theorem from being empty

The main theorem is proven from its hypotheses. It says something about the real file only when each hypothesis holds for a
real object:

| hypothesis | who discharges it | how |
|---|---|---|
| `hC : C.Correct Fm (fullPass host Fm base)` | the concrete compiler, once written in Lean | a proof of the look-up lemma (decisive test A) and of the gate lemma for it; ByName and DefinesOnce for every rule system it accepts |
| `hc : C.compile R = some c` | the concrete compiler on System 1 | it accepts System 1 (a computation) |
| `hR : R.Sound` | System 1 (later System 2) | one proof per rule system |
| `hK : KernelRules K base host` | the machine | contract v3 and EqRowsW, tested in the joint paper; new rules get a name and a test |
| `hS : SamplerRules S T0`, `0 <= T0` | the sampler | rules S1 to S7, each to be tested; a model exists in Lean (`rnSampler_rules`); T0 as stated (1 or 2) |
| `hgap : needGap T0 <= c.gap` | the file | the gate lemma's gap (with T0 = 2: at least 260) |
| `hts : Domain ...` | the text | a property of the text; for a real text, a recorded run of the real file |

A compiler that accepts nothing meets `Compiler.Correct` trivially, and then the theorem says nothing. This is why the
concrete compiler must both accept System 1 and be proven correct. The sampler rules have a model in Lean (section 9). For
the kernel rules, a kernel that rounds each exact result once is the intended model. The argument is in HYPOTHESES.md; a Lean
proof is estimated at one to one and a half days. The sampler and the kernel share no variables, so one sampler and one kernel
meet both sets of rules together as soon as each set has a model. HYPOTHESES.md has the full table, with the status of each
hypothesis.

## What in the brief was ambiguous or could not be stated as written

(Kept for the writer, with three later points, in NOTES_FOR_THE_PAPER.md. The table of hypotheses with their status is in
HYPOTHESES.md. The machine's rules have a model in Lean: TM/KernelSat.lean and section 9.)

1. **A meaning without context is not sound for lines that define names.** If the line `c = a * b = 4042` means
   "env c = env a * env b and env c = 4042", the earlier records say nothing about env c. Then "the checker says YES and every
   earlier record holds" does not give the line's meaning. The statement therefore lets the meaning of a line depend on the
   records before it. In System 1, a name stands for its expression in the givens, which the earlier records fix. This is
   FORMAT.md section 7's "every value is a function of the givens and of numbers that the reader sees in approved lines".
2. **Rule A and the break token.** FORMAT.md 1.0 refuses a line behind any break token outside its list of nine, so the checker
   must see the break token. `lineAt` gives the line with its break token as the first token. "Line break" means any token
   whose text ends with a line feed. If no break stands before a mark, the line is the whole text before it. Its first token
   is then not one of the nine break tokens, so the front-token rule of FORMAT.md refuses it. This holds even for a mark at
   position 32, where the whole text before it has exactly 32 tokens. No separate case for "missing line break" is needed.
3. **The order of division and subtraction in the sampler.** FORMAT.md writes exp((z - max)/T). The common samplers compute
   z/T - max(z/T). Rule S3 covers both orders by an error bound instead of fixing one formula.
4. **Temperatures near 0.** At θ near 0, z/θ overflows in fp32. The claim covers temperatures from 2^-16 to T0, plus greedy
   decoding. Samplers treat smaller temperatures as greedy, as vLLM does below 1e-5. This lower bound is not in the brief.
5. **Logit sizes.** The fp32 error analysis needs bounded logits at marks. `Decides` asks for every logit to be at most 2^20 in
   size there, and the gate lemma must deliver this. It is a design constraint on the file.
6. **"Every new token was sampled"** is stated semantically: every new token is one the sampler can take from the file at its
   place. A forged token that equals the file's forced verdict is therefore inside the domain, which is harmless. Any other
   forged new token is outside it.
7. **The look-up lemma needs records that the checker made.** PLAN.md test A draws texts in which every record comes from an
   approved line. With a forged second record of a name, "the unique record" would not exist. So the look-up lemma assumes
   `Made` for the records before the mark. Forcing at a mark then rests on the earlier marks, and the text is handled by
   induction over the positions (`records_made`).
8. **The compiler is a specification, not a general compiler.** `Compiler.Correct` is four obligations on a pair (rule system,
   file): the acceptance conditions `ByName` and `DefinesOnce`, the look-up lemma, and the gate lemma. The main theorem uses
   only the two lemmas, the sampler rules and soundness. The concrete compiler of this project (`compiler1`, TM/Interface.lean)
   accepts exactly one rule system, System 1, with the true-marks file. So the claim is about System 1 and this file, and the
   four obligations become theorems about them (`TM.glueCorrect`, TM/Glue.lean, from the four lemmas of the layer groups).
9. **Machine rules for the look-up by content.** `KernelRules` is contract v3 of the joint paper at 4,096 tokens. If the
   look-up by content needs a further rule, it gets a name, a test at every shape, and a clause in `KernelRules`.
10. **"Records" includes relation lines.** FORMAT.md says that relation lines leave no record. Here every YES or GIVEN after a
    mark is a record, and a relation line defines no name (`defines` gives nothing), so it plays no part in look-ups. Its
    meaning is still a proven fact, which a rule system such as System 2 can use.
11. **Qwen3-4B ties its input and output embeddings.** A file with separate head rows for the new tokens (`rowH`) must store an
    untied head, or else use the same rows for both. This is a question for the file format, not for the statement.
12. **"fp32 logits"** are taken as the kernel's bf16 logits widened exactly to fp32, as bf16 serving does. A server that
    computes the head in fp32 without rounding to bf16 is a different kernel, outside contract v3's `lin`.
