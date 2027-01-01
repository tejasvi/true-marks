# Attack on the general statement: can its hypotheses all be met, and does it say what its words say?

An independent reader's report (2026-12-31). The reader wrote none of the statement.

- Read: `TM/Statement.lean` version 0.1 (sha256 ef975dc2124dde8c82cc22aa0a154d9e9f2e14bfeb3e5f8455bcd213e754528e) with
  `STATEMENT_README.md`, its imports (`NetSem/B16`, `NetSem/Kernel`, `NetSem2/Contract`, `NetSem2/Contract3`), FORMAT.md 1.0,
  PLAN.md, BRIEF.md, `lean/inputs/margins/MARGINS.md` and `the design of the look-up layers`.
- Repairs 1 and 2 below went to the author at once and are in version 0.3 (sha256
  7d10f516e1f5869ac8361c551492ffa9eecf1c5f1111fe37c3d8f4078a311d21). Version 0.3's other new parts (`Pass`, `fullPass`,
  `main_general`, the sampler model `rnSampler`) were read too. They add no hypothesis to `main` and open no new way for it to
  be empty.
- Lean evidence: `Attack/VacModels.lean` and `Attack/VacText.lean`, elaborated against version 0.3
  (`Attack/VacModels_ELAB.txt`): no error, no warning, no sorry. VacModels uses the standard axioms only; VacText uses no
  axiom.
- The draft interface `TM/Interface.lean` (0.9, not frozen) was read as well (NOTE 9).

## Result in short

| rating | count | items |
|---|---|---|
| FATAL | 0 | none found: every hypothesis of `main` can be met, as far as this reading goes |
| REPAIR | 2 | 1. `KernelRules` lacked EqRowsW. 2. `GateLemma` lacked `Made`. Both are fixed in version 0.3. |
| NOTE | 9 | compiler abstraction; soundness carries no truth by itself; key-value cache; sampler tests; lookRead interface; proofs must hold for a hard-max kernel; README wording; numbers; the draft interface |

Shown in Lean:
- **`kernelRules_model`** (VacModels): version 0.3's `KernelRules` (contract v3 and EqRowsW) has a model, for every host
  and every rotary base. So the look-up and gate lemmas, which quantify over the kernels that meet it, are not vacuously
  true.
- **`machine_rules_nonempty`** (VacModels): one sampler and one kernel meet all the machine rules at once. They are the
  statement's `rnSampler` (S1 to S7) and the model kernel.
- **`draw_canTake`** (VacModels): rule S0 for that sampler. A token drawn by inverse transform sampling at a temperature of
  the claim is one the sampler can take.
- **`single_correct`** (VacModels): `Compiler.Correct` asks no more than four obligations on one rule system and one
  compiled file.
- **`sound_of_meaning_is_check`** (VacModels): a rule system whose meaning is "the checker says YES" is sound, whatever its
  checker does.
- **VacText**: one concrete text of 89 Qwen3-4B tokens. It holds a given line, an approved product, a refused false sum, a
  MARK directly after a verdict, and the refused name defined again. It meets `Shape`. The kernel computes the line of every
  mark (rule A: the break token in front) and the records: the given, the product and the second definition, with no record
  for either NO. The definitions do what FORMAT.md says on this text.

## REPAIR 1: the kernel rules lacked EqRowsW (fixed in 0.3)

**Finding.** In version 0.1, `KernelRules K base host` was exactly `K.Ok3 (1/10^6) base m 4096 4096 (shapes ...) (normLens d m)`.
The look-up design leans on a further rule, EqRowsW ("identical weight rows give identical outputs"):
- `the design of the look-up layers` uses it in section 4 (the reading heads: "every key exactly -1") and in section 7 (the
  distance-1 copy head: "every key exactly -1 by EqRowsW, at YES/GIVEN too");
- section 8 of the same file lists it under "Used", and also says "No new machine rule".

EqRowsW is not a clause of `Kernel.Ok3`. The joint paper's own final theorems take it beside contract v3:
- `correct_S85_on` in the verified compiler's `VC/InstS85Host.lean` (likewise `VC/InstS1Final.lean` and
  `VC/PcInstF25Std.lean`) has `hK : K.Ok3 ...` and `hE : K.EqRowsW Ws4B 4096`;
- the reading lemmas `key_ord4` and `key_mark4` (`R1/Keys4A.lean`) take `hE` as well;
- the definition is in `M6att/EqW.lean`.

As version 0.1 stood, THE LOOK-UP LEMMA would have had to be proven from Ok3 alone, which the current design cannot do.

**Why Ok3 does not give EqRowsW.** `IsRound` fixes no tie-breaking rule (header of `NetSem/B16.lean`). Take a weight row
w = (1, 2^-8, 0, ..., 0) and an input row x = (1, 1, 0, ..., 0):
- the exact sum 1 + 2^-8 lies exactly halfway between the bf16 numbers 1 and 1 + 2^-7;
- `lin_exact24`'s conditions hold (the products are whole multiples of 2^-8, the sizes add up to at most 2^24 · 2^-8), so it
  asks only `IsRound (1 + 2^-8) r`, and both neighbours meet that;
- `lin_ok` and `lin_fp32` are met by the same t.

So a kernel that rounds this midpoint up in one output row and down in an identical row meets every clause of Ok3 and breaks
EqRowsW. Padding with zero rows and columns puts the example at any host shape.

**Fix (done in 0.3).** `KernelRules := K.Ok3 ... ∧ EqRowsW K (shapes V d H G m F) 4096`, word for word the joint paper's
clause. `kernelRules_model` shows that the repaired rules are consistent.

**Still to do.** DESIGN_LOOKUP section 8 should list EqRowsW as a rule beyond Ok3. The tests of EqRowsW at every shape of
the file count as machine tests under PLAN.md rule 5.

## REPAIR 2: the gate lemma lacked `Made` (fixed in 0.3)

**Finding.** In version 0.1, `GateLemma` assumed only `LookUpsRight` at the mark, not that the checker made the earlier
records. `forcing` has `hmade` in hand, so assuming it costs the main proof nothing. Without it, the gate lemma had to hold
on texts with forged records whenever the decoded look-ups happened to equal `R.lookup`.

Example: take a natural strict decoder (inexact columns decode to "absent"). Put in two forged file-records of one name n,
behind lines that the file's parse reads as defining n but that `R.defines` rejects. For example, the break token in front is
not one of the nine, if the parse does not check it. Then:
- the file's look-up attention ties between the two records and leaves garbage in the result columns;
- the decoder says "absent", and `R.lookup` also says "absent", because Lean sees no record of n;
- so `LookUpsRight` holds, and the gate must decide the verdict, with gap 260, from garbage.

This was not shown false for the real design. But it could have made the gate lemma impossible to prove for a reasonable
compiler.

**Fix (done in 0.3).** `GateLemma` assumes `R.Made (recordsBefore Fm ts p.val)`. With `Made`, `DefinesOnce` leaves at most
one record per name, and the file's records are exactly Lean's records: every record's line is approved, so the parse and
`R.defines` need to agree only on approved lines.

## NOTE 1: "for every rule system that the compiler accepts" adds no generality

`single_correct` (Lean): the compiler that accepts exactly one rule system R, and returns c for it, meets `Compiler.Correct`
as soon as R and c meet four obligations: `ByName`, `DefinesOnce`, the look-up property and the gate property. The converse
holds by definition. So:
- `main` binds the real file correctly, through `hc : C.compile R = some c`;
- the compiler abstraction is equivalent to these four obligations for System 1 and the one real file;
- an empty compiler meets `Compiler.Correct` (the README says so), and a lookup-table compiler for System 1 alone meets it
  too.

This is not a defect. But the paper should not present the general statement as a theorem about a general compiler unless
such a compiler is written and proven.

## NOTE 2: soundness alone carries no truth; two obligations to add

`sound_of_meaning_is_check` (Lean, no axioms): with `meaning rs l env := (check rs l = .yes)`, `R.Sound` holds for every
checker. So "the line is true" in `main` means exactly "`R.meaning` holds". The claim of BRIEF point 6 ("truth, not only
follows the rules") rests on how System 1 defines `meaning`, and nothing in the statement constrains that.

Proposed:
- **(a) A review item in HYPOTHESES.md.** System 1's `meaning` must not mention `check`, `lookup` or the values in records.
  Each name stands for its expression in the givens (README ambiguity 1). Products and divisions are read in ℕ, sums in ℤ,
  relations as written (FORMAT.md section 7). An independent reader should check this definition against FORMAT.md
  section 7.
- **(b) A plain-arithmetic corollary per line form**, proven from `main` and System 1's definitions. Example: an approved
  product line `c = a * b = V` gives (expression of a) · (expression of b) = V in ℕ, with the givens put in. A reader then
  sees the truth claim without trusting the definition of `meaning`.
- **(c) Non-vacuity of the conclusion.** The conclusion is `∀ env, R.GivensHold rs env → meaning ...`. If System 1's givens
  could be jointly unsatisfiable, every conclusion with givens would be empty, which is the failure mode of tonight's other
  project. So prove for System 1: `∀ rs, R.Made rs → ∃ env, R.GivensHold rs env`. This holds because a name is given at most
  once (`DefinesOnce`).

## NOTE 3: a run with a key-value cache is covered by `fullPass`; no second `Pass` is needed

Version 0.3 says that a step-by-step run with a key-value cache "is a different computation ... it gets its own Pass". The
joint paper's `VC/Statement.lean` (paragraph "Generation") gives the argument that makes this unnecessary:
- every clause of Ok3 and EqRowsW speaks about one output row, given that row's inputs (attention: the rows at or before
  p);
- so, for one text, define a kernel whose operation on tables of length i + 1 returns, row by row, what the real run
  computed for that row, wherever it computed it: from the cache, in a prefill, in a recompute after preemption, in a chunk,
  in a speculative check, or inside a batch with other texts;
- this is one function (the calls of one text are told apart by their table length and their weights);
- it meets `KernelRules` if every real call met the clauses row by row (and the model kernel answers every other call);
- `fullPass` with this kernel gives exactly the real logits and streams.

So `main` already covers served runs. What must be added is a hypothesis-table line and its tests: the clauses hold row by
row in the serving mode (cached decode attention, paged attention, batching), as the joint paper also asks.

## NOTE 4: sampler rules and S0: what the tests must catch

S1 to S7 hold for fp32 with one rounding to nearest per operation (version 0.3 proves it for `rnSampler`). In real
samplers the following can break a rule while the forcing still holds in practice, or can break S0 outright. Each belongs in
the test plan:
- **S3** fails if the temperature division runs in bf16 or fp16 before the fp32 softmax. The relative error 2^-8 is above
  the rule's 2^-20.
- **S5** needs exp(x) ≤ 1 for x ≤ 0. Approximate exponentials (fast-math intrinsics) must be checked near x = 0.
- **S0, comparisons at u = 0.**
  - An inverse-transform draw that picks the first token with cumsum ≥ u, rather than cumsum > u (the Lean model
    `draws_ne_zero` uses the strict form), returns token 0 at u = 0 even when its probability is 0. After a mark every token
    except the verdict has probability 0, token 0 included.
  - An exponential-race draw (argmax of p/q) fails the same way when q can be exactly 0.
  - So the test should force u = 0 or q = 0 directly, not wait for it in 10^9 draws.
- **Outside S0 as well:**
  - speculative decoding whose acceptance test is u ≤ p/q accepts a zero-probability draft token at u = 0;
  - beam search can keep candidates of log-probability −∞ when the beam is wider than the number of tokens with nonzero
    probability;
  - logit processors change the logits first (version 0.3 names penalties, logit bias and grammars). Grammar masks and banned
    tokens can remove the forced verdict itself, and then the renormalised distribution gives a wrong verdict positive
    probability.
- **Samplers that are not of the form exp-then-normalise** (log-softmax, Gumbel-max on the logits) are covered if S0 is read
  as "every returned token has nonzero probability under a model sampler that meets the rules", for example `rnSampler`.
  Phrasing S0 that way makes it testable for every sampler.

## NOTE 5: the look-up interface should carry exact columns (relevant to the planned split by lemma)

`LookUpsRight` constrains only the decoded values `c.lookRead i row`. The gate layers read the bits of the result columns and
of the parse columns. If `lookRead` is lenient (rounding, thresholds), `LookUpsRight` does not give the gate's proof the
exact inputs it needs, and the gate lemma must redo the look-up analysis. Proposed:
- make `lookRead` strict: `some v` only for the exact designed bit pattern of v with its found flag, `none` only for the
  exact zero pattern, and otherwise a value that `R.defines` never returns (for System 1, any value of 10 digits). Then
  `LookUpsRight` implies exact columns;
- state the parse's exact output as its own predicate (the P lemma) and add it to the gate lemma's hypotheses. Then the G
  lemma rests on P and L as stated facts, not on their proofs.

## NOTE 6: every look-up or gate proof must also hold for a hard-max kernel

The model kernel of `kernelRules_model` meets `KernelRules`:
- its attention returns the value of a position with the largest score (no softmax average at all);
- its SiLU is 0 everywhere strictly between -128 and 128;
- its products and norms are exactly rounded.

The look-up and gate lemmas quantify over every kernel that meets the rules, so they must hold for this one too. Any proof
step that leans on the real shape of softmax or SiLU beyond the clauses will fail there. That makes it a cheap test of a
draft proof. Nothing in DESIGN_LOOKUP seems to need more than the clauses: ties between earlier MARKs and the current MARK
carry value 0, and `attn_zero` covers them.

## NOTE 7: README wording

- **Ambiguity 2** says that a whole-text line (no break before the mark) "has at least 32 tokens, so the 31-token rule of
  System 1 refuses it". For a mark at position 32 such a line has exactly 32 tokens, and a 31-token rule counted with the
  break in front (at most 32 tokens in `lineAt`) would let it through. It is refused anyway, because its first token is not a
  break: if position 0 held a break, `lastBreak` would find it. The reason should be the front-token rule.
- **The claim sentence** should carry the domain in words:
  - at most 4,096 tokens in all;
  - a template whose first 32 tokens hold no new token (raw completion, or a template with a shorter fixed start, leaves
    the domain at the first mark before position 32);
  - temperatures from 2^-16 to T0, or greedy;
  - no logit processor, and the sampler tests of NOTE 4.

## NOTE 8: the numbers (checked, no problem found)

- **needGap.** needGap(T0) = 128 T0 + 4 = 260 at T0 = 2, against the certified worst gap 296.06 (MARGINS.md, for any mark row
  of 1.02 times a public row). That leaves a slack of 36.06; the largest T0 the statement then allows is (296.06 - 4)/128 =
  2.28. The certificate is under contract v2, and Ok3 extends it.
- **The bound |z| ≤ 2^20 in `Decides`** is far from binding:
  - every logit is at most (row size) · max |x/rho| ≤ 187.9 · sqrt(2560) ≈ 9.5 · 10^3 (row sizes from MARGINS.md;
    |x_c / rho| ≤ sqrt(d) because rho ≥ |x_c| / sqrt(d)), plus the roundings, so below 2^14 at every position;
  - finiteness follows from `lin_ok` (IsRound gives finite results).
- **4,096 tokens** is used the same way everywhere:
  - `Shape` (T ≤ 4096), `KernelRules` (Tmax = Pmax = 4096), the look-up leads (distances 0 to 4,095) and the verdict chain
    (T ≤ 4096);
  - `rope_ok` was tested to position 40,960.

## NOTE 9: the draft interface (`TM/Interface.lean` 0.9)

The split into the lemmas (P), (L), (G) and (V) was read for ways in which the glue to `LookUpLemma` and `GateLemma` could
fail. No vacuity was found. Four points:
- **REPAIR 2 was necessary for this design.** (L) needs `Made` to give `LookOK`, and (G) needs `LookOK`. A gate lemma without
  `Made`, as in version 0.1, could not have been derived from (P), (L), (G) and (V).
- **The glue must apply (P), (L) and (G) to prefixes.** `ParseOK` and `LookOK` speak about the streams of the whole text
  `ts`. A kernel may round a row differently in a longer table, so the glue must apply the lemmas to `upTo ts p` and its
  last position, which is what the full pass computes. The docstring of `ParseOK` says so. The equality of `recordsBefore`
  on the prefix and on the whole text up to p is a small lemma to prove.
- **Malformed lines.** `ParseRow` asks, for a line that is not well formed, for exact zeros in the slot codes and in the
  record payload. So the parse must gate every write to these columns by wf. If the design cannot, relax `ParseRow`:
  `LookRow` for a malformed line ignores the look-ups anyway.
- **The nine break tokens.** `q4` counts only the nine break tokens as line breaks. The comment's argument holds: for every
  approved or accepted line the cut is the same as FORMAT.md's "every token whose text ends with a line feed", and every
  other line gets NO under both rules.

`LookOK` carries the exact codes of the look-ups (found flags and decimal digits), so NOTE 5's first point is met by this
design.

## What was tried and could NOT be broken

1. **The domain can be met by real texts** with several approved lines, given lines and a refused line. `Attack/VacText.lean`
   checks the parts of `Domain` that do not depend on the file's logits on one such text: its shape, its lines and its
   records. The rest is listed here:
   - the chat template's first 32 tokens hold no new token;
   - every MARK has nonzero probability where the model writes it (S0) at the run's temperature, if that is at most T0, or
     is the argmax under greedy decoding;
   - every verdict after a mark is forced, so it can be taken (`sampler_forces`);
   - stray verdicts and ordinary tokens after a mark are allowed and make no record;
   - a forged verdict equal to the forced one stays harmless, and any other forged new token leaves the domain.

   For runs with a cache, see NOTE 3.
2. **The position-32 rule, rule A and the 31-token rule fit together:**
   - a mark at p ≥ 32 has 32 real places, so the reading reaches position p - 32 ≥ 0;
   - a line whose break stands more than 32 places back is refused by the checker and is invisible to the file's 32-place
     reading, so both say NO;
   - a break at position 0 with a mark at position 32 is read by both alike;
   - a mark directly after a mark or a verdict has that token in its line, which gives NO;
   - YES and GIVEN share one input row (DESIGN_LOOKUP section 3). That is harmless, because by `ByName` the checker sees
     records only through look-ups, which ignore the kind.
3. **The machine rules are consistent:**
   - `kernelRules_model` (Lean) for version 0.3's `KernelRules`;
   - `rnSampler_rules` (version 0.3) for S1 to S7;
   - IEEE fp32 with rounding to nearest meets each sampler rule:
     - S1: x/θ − x/θ = +0;
     - S2: rounding is monotone, so the argument is at most 0;
     - S3: at most two roundings of relative 2^-24 plus subnormal steps, against 2^-20 and 2^-140;
     - S4: exp(±0) = 1;
     - S6: exp underflows to 0 already below about -103.97, and the rule asks it only below -128;
     - S7: 0 divided by a finite sum of at least 1 is 0;
   - for temperatures from 2^-16 to T0, |y/θ| ≤ 2^36, so no overflow.
4. **`Made` in the look-up lemma** is both necessary and satisfiable:
   - necessary: with a forged second record of a name there is no unique record, and `attn_pick` does not apply;
   - satisfiable: `records_made` proves it on every text of the domain;
   - on texts with forged records it excludes only the marks after the forgery.
5. **`ByName` and `DefinesOnce` for System 1** are achievable:
   - the checker should be written through `R.lookup` (the first record), because `ByName` quantifies over all record
     lists, made or not;
   - with a defining line refused whenever its defined name has a record, `DefinesOnce` follows from the definition of
     `lookup`.
6. **Soundness of System 1** is provable with the context-dependent meaning of README ambiguity 1. Every looked-up value
   equals the value of the name's expression in env by the record that defines it (`holds_of_made`). So the checker's
   arithmetic on looked-up values is the arithmetic on expressions.
7. **No hidden extra condition in `main`:** for every text of the stated domain and every mark with YES directly after it,
   `main` gives `check = YES` and the meaning under every environment that meets the givens. Its strength is exactly that of
   `R.meaning` (NOTE 2).
8. **Shape-universal lemmas.** The look-up and gate lemmas must hold on every text of the right shape, including texts that
   no sampler writes: runs of MARKs, ordinary tokens directly after a MARK, verdicts anywhere. Those texts are inside the
   design's cases:
   - the vetoes keep ordinary tokens and NO silent;
   - copies into a position after a MARK change a key by about 2^-38 of its size, far inside the 2^-16 midpoint margin;
   - the verdict chain needs only bounds at other positions.

   This is a design reading, not a proof.

## Hypotheses of `main` (version 0.3) and what meets them

| hypothesis | met by | non-vacuity |
|---|---|---|
| `hC : C.Correct Fm (fullPass host Fm base)` | proofs of `ByName`, `DefinesOnce`, the look-up and the gate lemma for the concrete compiler (or the one-system compiler, NOTE 1) | pending; the lemmas are not vacuous, because `KernelRules` has a model |
| `hc : C.compile R = some c` | a computation | pending |
| `hR : R.Sound` | System 1's proof | pending; add NOTE 2 (a) to (c) |
| `hK : KernelRules K base host` | contract v3 and EqRowsW, tested; in the serving mode row by row (NOTE 3) | model: `kernelRules_model` (Lean) |
| `hS : SamplerRules S T0`, `0 ≤ T0` | tests of S1 to S7 on every covered sampler; S0 tests (NOTE 4) | model: `rnSampler_rules` (0.3); together with the kernel: `machine_rules_nonempty`; S0 for its draw: `draw_canTake` |
| `hgap : needGap T0 ≤ c.gap` | the verdict certificate: 296.06 against 260 at T0 = 2 | numbers checked (NOTE 8) |
| `hts : Domain ...` | the text and the run (template, length, sampler) | shape, lines and records on a concrete text: VacText (Lean); `sampled` needs a recorded run of the real file (or its exact simulator) |
| antecedent `GivensHold` of the conclusion | System 1's meaning of given lines | lemma to add: NOTE 2 (c) |
