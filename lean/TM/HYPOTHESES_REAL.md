# Hypotheses of the final theorem for the released file, what meets each, and its status

> Release copy: every project path is replaced by the path in this material, or by the final build record where the cited file is superseded and not included. `PATHS.md` lists every replacement.

Versions (newest first). Each version line lists the rows still open. The statuses in the tables are those of the newest
version.

- 2027-01-01T14:55Z, version 11 (final): the final build and replay is complete (the final record,
  lean/records/final//). Every module of the tree, 20,691 of them, was compiled from source with rc 0, and
  leanchecker passed every module through Lean's kernel again with rc 0; Mathlib is taken as distributed. `main_final`,
  `forcing_final` and `glue_final` depend on the three standard axioms only. Every row that was "replay pending" or "not yet
  built" is now "proven and replayed". No Lean row is open. What remains are the hypotheses of sections 1 to 4, which are
  met by data, recorded runs and tests.
- 2027-01-01T07:40Z, version 10: the pass at 07:32Z that removed private words from comments and notes changed 24 files
  of lean/; no Lean code, script code or statement changed. Among them
  were the four copies of lemma (V)'s proof modules and P4's TM/Parse/GateFacts.lean (lean/records/final/).
- 2027-01-01T07:33Z, version 9: the machine row `hK` got the test record of `EqRowsW` at every row count
  (tests/machine/eqrows//); TM/MainFinal.lean holds `main_final` and `forcing_final`, both through `TM.glue_final`.
- 2027-01-01T06:56Z, version 8: note on the sources of the replay of part P5 (comment-only edits at 06:30Z).
- 2027-01-01T06:55Z, version 7: lemma P closed and replayed (lean/records/final/).
- 2027-01-01T06:50Z, version 6: P5All.lean and TM/Host/LayerCerts.lean built.
- 2027-01-01T06:40Z, version 5: the map is about `TM.main_final`, which fills in every lemma of the file.
- 2027-01-01T06:13Z, version 4 (about `TM.main_real`): `lemmaV_of_certs` applied, four `rfl`-type steps closed.
- 2027-01-01T05:49Z, version 3: `hN` proven. 05:45Z, version 2: layers 8 and 9 of the data match being built.
- 2027-01-01, version 1: first full version, about `TM.main_real`.

## What theorem this is about

The final theorems for the released file are in TM/MainFinal.lean. They state the two items of the paper's Theorem 1:
`TM.forcing_final` (item 1: at every mark, every token but the checker's verdict has probability 0, and no other token can
be taken) and `TM.main_final` (item 2: at a mark with YES directly after it, the line is true). Both rest on
`TM.glue_final`, the compiler's specification for the released file, which puts together, for the real parse
(`TM.Parse.Sem.parseQ`) and System 1 on it, the host facts of the interface, the four lemmas (P), (L), (G) and (V) and the
facts of System 1 through the glue `TM.glueCorrect`; `main_final` then applies the statement's theorem `TM.main`, and
`forcing_final` the forcing theorem `TM.forcing`. The two theorems have the same hypotheses, except that `forcing_final` has
no YES after the mark (`q`, `hq`, `hyq`). Every piece that is proven inside them is listed in section 5. What is left as
hypotheses is listed in sections 1 to 4: the machine, the sampler and the text, four facts about the host, and eight facts
about the file. The facts about the host and the file cannot be Lean theorems, because the theorem's host and file are
variables: they are met by recorded runs that compare the real checkpoint and the real built file with the data of the
proofs. The earlier theorems `TM.main_real` (TM/MainReal.lean) and `TM.main_real_core` (TM/MainRealCore.lean) have the
same conclusion and take the lemma pieces as hypotheses; versions 1 to 4 of this file mapped `TM.main_real`.

The theorems speak about `fullPass`: one full pass of the network over the text for each new token. For decoding with a
key-value cache, the store step's values are those of a full pass on some machine that meets the rules; this is argued
outside Lean (the project's earlier list of hypotheses (superseded by this file, not shipped), section 3, point 8), not proven in it.

The project's rule is that every hypothesis is met either by a Lean theorem, or by a recorded run of the real file, or, for
the machine and the sampler, by the tests that support the rules and a Lean model that shows they can be met.

Lean module paths (TM/..., Models/..., R1/...) are relative to lean/; every other path is relative to the project folder.
"Standard axioms" means that `#print axioms` shows only propext, Classical.choice and Quot.sound, or fewer.

**The final record** is the folder lean/records/final//. It covers the tree lean/ as frozen at 07:42Z
(lean/records/FINAL_TREE_20270101T0742Z.sha256, 14,756 `.lean` files) together with the generated certificate chunks
(the table certificate, the gap certificate of the three verdicts): 20,691 modules. Every one was compiled from source
with rc 0, and then the second check ran: leanchecker passes every module through Lean's kernel again; Mathlib is taken as
distributed. All 20,691 replays ended with rc 0 (MODULES.txt gives, for each module, the build run and the replay run that
count; FINAL_RECORD.md lists the incidents, all repaired). The axioms of 80 top theorems are in machine1/axioms.txt. Every
Lean source named in section 6 equals its version in the frozen list.

Status words:

- **proven and replayed**: built with the standard axioms only, and passed through Lean's kernel again by leanchecker, in
  the final record (and, where named, in an earlier record as well);
- **met by a recorded run**, **data**, **tested**: for facts about the real file, the host, the machine and the sampler.

Section 6 lists the sha256 of every source and record named here.

## 1. The objects

| Lean name | in words | met by | status |
|---|---|---|---|
| `host : Net Vq dq Hq Gq mq Fq` | the host network: the public Qwen3-4B, its sizes fixed in TM/Interface.lean (151,936 tokens, width 2,560, 32 query heads, 8 key-value heads, head size 64, MLP width 9,728) | data: the public checkpoint, named in compiler/mark_vectors.json. The theorem speaks about it only through the facts of section 2 | data |
| `tf : TMFile` | the released file's own parts: the 15 added layers, the input rows of the four new tokens (`tf.rowE`) and their output rows (`tf.rowH`) | data: the released folder, builder/MANIFEST.sha256. Its parts are tied to the proofs' data by the facts of section 3 | data |

## 2. Facts about the host

| Lean name | in words | met by | status |
|---|---|---|---|
| `hemb : host.emb = Models.Qwen3_4B.E` | the host's embedding table is the table in the Lean data: `E` reads row t out of the 1,187 chunk modules `Models.Qwen3_4B.D0` .. `D1186` | run: the chunk modules were generated from the bytes of the checkpoint's `model.embed_tokens.weight` (lean/inputs/cert_table/README.md, lean/inputs/cert_table/SHA256SUMS), and the released file's embedding rows of the ordinary tokens are byte for byte the checkpoint's (builder/verify_file.py, record lean/inputs/reference_build/VERIFY.json) | met by recorded runs |
| `hgrp : host.grp = grp4` | each query head h reads the key-value group h / 4 | data: the checkpoint's configuration (32 attention heads, 8 key-value heads), in the released folder's config.json (builder/MANIFEST.sha256) | data |
| `hlay : host.layers = Models.Q4C.layers` | the host's 36 transformer layers are the 36 layers that the joint paper's layer certificates certify (Models/Q4C/Final.lean) | run: the certificates were generated from tensors whose sha256 equal those of the file's layers 15 to 50 (the host's layers 0 to 35): 396 of 396 tensors equal (lean/records/host_tie_20270101T0610Z.json); the certificates' sources are the joint paper's files unchanged (lean/HOST_CERTS_COPIED.sha256) | met by a recorded run |
| `hfn : host.fnorm = CertL4B.fnOf4 Models.TMG_YES.FN` | the host's final norm weights are the ones stored in the gap certificate | run: `FN` was generated from the checkpoint's final-norm weights by lean/inputs/margins/gen_gap_n.py (generated sources in lean/records/final/), and the released file's `model.norm.weight` is byte for byte the checkpoint's (builder/verify_file.py, lean/inputs/reference_build/VERIFY.json) | met by recorded runs |

## 3. Facts about the file

The file tie (lean/inputs/tie/TIE_RECORD.txt) read the added layers and the new rows out of a built file with
lean/inputs/tie/extract_file.py, on a build whose manifest is lean/inputs/reference_build/MANIFEST.sha256. The released folder
builder/ has the same tensors and differs only in its chat template. The tie theorems compare the read-out data with
the proofs' data by `rfl` or `decide`. All of them depend on no axiom, except `tie_mark`, which depends on propext and
Quot.sound; they are built and replayed in the final record.

| Lean name | in words | met by | status |
|---|---|---|---|
| `htP : tf.parseL = TM.Parse.parseL` | the file's nine parse layers (added layers 1-9) are the layers of the proofs | run and Lean: TM/FileTie/Parse/L01..L09.lean (read out of the file) and TM/FileTie/Tie01..Tie09.lean | met by a recorded run; tie theorems proven and replayed |
| `htL : tf.lookL = [TM.Look.A10, TM.Look.P12.A11f, TM.Look.P12.A12f]` | the file's three look-up layers (10-12) are those of the proofs | run and Lean: TM/FileTie/Parse/L10..L12.lean and TM/FileTie/Tie10..Tie12.lean | met by a recorded run; tie theorems proven and replayed |
| `htA : tf.arithL = TM.Arith.arithL` | the file's three arithmetic layers (13-15) are those of the proofs | run and Lean: TM/FileTie/Arith/L13..L15.lean and TM/FileTie/Tie13..Tie15.lean | met by a recorded run; tie theorems proven and replayed |
| `hmark` | MARK's input row is 1.0 at the ten anchor columns and +0 elsewhere | run and Lean: TM/FileTie/Rows.lean, `tie_mark` | met by a recorded run; tie theorem proven and replayed |
| `hyes`, `hgiven` | the input rows of YES and GIVEN are the row `PYES`: the public row 83399 with the 101 reserved columns at +0 (TM/Parse/Rows.lean) | run and Lean: TM/FileTie/Rows.lean, `tie_yes`, `tie_given`; the reserved list builder/reserved_columns.json, checked by lean/inputs/margins/check_row.py (lean/inputs/margins/check_row_verdicts_2.log) | met by a recorded run; tie theorems proven and replayed |
| `hno : tf.rowE q4.NO = host.emb ⟨902, _⟩` | NO's input row is the host's row 902 (` no`) | run and Lean: TM/FileTie/Rows.lean, `tie_no` | met by a recorded run; tie theorem proven and replayed |
| `hhY : (tailNet host tf.rowH).head = CertL4B.headOf4 Models.TMG_YES.HC` | the output rows (the host's rows, with the file's rows for the four new tokens) are the rows stored in the gap certificate | run and Lean: the four new rows by the tie of the built file's `lm_head` rows 151669-151672 to the certificate's rows (TM/FileTie/Head.lean, 12 theorems without axioms; TIE_RECORD.txt, section "Head rows"); the public rows because the certificate was generated from the checkpoint's table (Qwen3-4B ties its input and output embeddings), and the released file's public rows are byte for byte the checkpoint's (builder/verify_file.py) | met by recorded runs; tie theorems proven and replayed |

## 4. The machine, the sampler and the text

| Lean name | in words | met by | status |
|---|---|---|---|
| `K : Kernel`, `hK : KernelRules K 1000000 host` | the machine's kernels meet contract v3 (`Ok3`) and `EqRowsW` at the host's shapes, for 4,096 tokens, at rotary base 10^6 | tests: `EqRowsW` at every row count from 1 to 4,096 for the matrices of the first layer of Qwen3-4B and its output table, which have all its shapes, on an A100 and on an L4: 0 differences in 6,032,025,632 comparisons on each card, and both one-bit controls detected in every run (tests/machine/eqrows/README.md, tests/machine/eqrows/a100/SUMMARY.txt, tests/machine/eqrows/l4/SUMMARY.txt, listed in tests/machine/eqrows/SHA256SUMS). With this record, the sentence of TM/Statement.lean's docstring of `KernelRules` that `EqRowsW` was tested on L4 and A100 at every Qwen3-4B shape holds for this work's own tests, not only for those of the earlier joint paper. Further, those of the project's earlier list of hypotheses (superseded by this file, not shipped) (row `hK`), for the machine with PyTorch's setting `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`; decoding step by step: tests/machine/decode/REPORT_DECODE.md (for decoding with a cache, the store step's values are those of a full pass on some machine that meets the rules; this is argued outside Lean). Model: `TM.kernelRules_nonempty` (TM/KernelSat.lean, the joint paper's ideal machine; proven and replayed). A Lean bridge from the processor paper's library statement to the sum clauses is in TM/Lib32Bridge.lean; for `rms_tight` over 2,560 entries that library statement alone does not suffice (lean/records/lib32_counterexample_20270101T0608Z.txt) | tested with the setting off; model proven and replayed |
| `S : Sampler`, `T0`, `hS : SamplerRules S T0` | the sampler's single-precision arithmetic meets rules S1 to S7 up to the temperature T0, and the draw never returns a token of probability 0 | tests: S0 in tests/machine/decode/REPORT_DECODE.md section 6; S1 to S7 in tests/machine/sampler/s1_s7_result.json (script tests/machine/sampler/test_s1_s7.py): PyTorch 2.9.1's GPU path at T0 = 2, 0 failures. Model: `rnSampler_rules` (TM/Statement.lean, section 9) | tested on the GPU, 0 failures; model proven and replayed |
| `hT0 : 0 ≤ T0`, `hgap : needGap T0 ≤ 260` | the temperature bound is not negative, and the gap of 260 is what the sampler rules need at T0 | arithmetic: needGap T0 = 128 T0 + 4, which is 260 at T0 = 2 (equality) and 132 at T0 = 1 | arithmetic |
| `T`, `ts`, `hts : Domain q4 S T0 (...) ts` | the text: at most 4,096 tokens, no new token among the first 32, and every new token one that the sampler can take from the file's logits at its place | run (the witness): lean/inputs/build_v2/record_v2.json, a run of the released folder, one full pass per token, at temperature 0.6 with seed 0, with five marks really drawn | met on one recorded text |
| `p q hp hq hyq` | a MARK at p with YES directly after it (hypotheses of `main_final` only) | run: the same recorded text, at each of its three YES marks | met on the recorded text |

## 5. Proven inside the proofs of `main_final` and `forcing_final`

These leave no hypothesis of their own behind, apart from those of sections 1 to 4. Every module named here is built and
replayed in the final record; the earlier records named in a row are further evidence.

| what | theorem (module) | status |
|---|---|---|
| the two theorems themselves | `TM.main_final` and `TM.forcing_final` (TM/MainFinal.lean) | proven and replayed; standard axioms (machine1/axioms.txt of the final record) |
| the compiler's specification for the released file | `TM.glue_final` (TM/MainFinal.lean), through the glue `TM.glueCorrect` (TM/Glue.lean) | proven and replayed; `glue_final` with the standard axioms |
| the statement's theorems | `TM.main` and `TM.forcing` with `TM.records_made` (TM/Statement.lean), and `TM.compile1_self` (TM/MainFile.lean) | proven and replayed |
| the host facts of the interface (`HostFacts host tf.rowE`) | `TM.hostFacts_real` (TM/HostFactsReal.lean), from `hemb`, `hgrp`, `hmark`, `hyes`, `hgiven`, `hno` and the table certificates `Models.Qwen3_4B.table_ok`, `Models.Qwen3_4B.V40.v40_ok`, `src_ok` (their 2,374 chunks are built and replayed in the final record) | proven and replayed |
| lemma (P) for the nine parse layers | `TM.Parse.lemmaP_closedQ` (TM/Parse/LemmaPClosed.lean), from `hemb`, `hyes`, `hgiven`, `hno`, through `TM.Parse.lemmaP_closedQ_of` (TM/Parse/LemmaPClosedOf.lean) and TM/Parse/LemmaPAll.lean | proven and replayed (also lean/records/final/: 432 of 432 modules of lemma P's chain) |
| (P), part P4: the class gates of layer 1 and the name gates of layers 8 and 9 | `TM.Parse.G8.gateFacts_file` (TM/Parse/G8/Main.lean), with `TM.Parse.G1.gateFacts1_file` (TM/Parse/G1/Main.lean) and the table checks over 1,187 chunks for each gate set | proven and replayed, all modules including the 2 x 1,187 chunks (also the earlier build record lean/records/final/ with lean/records/final/) |
| (P), part P5: the integer chain of the nine parse layers computes the parse | `TM.Parse.Sem.dataMatch_all`, `TM.Parse.Sem.regimeAll_all` (TM/Parse/Sem/P5All.lean), from layers 1-7 `stepExacts_0_6` (TM/Parse/Sem/ES.lean; lean/records/final/), layers 8 and 9 `C8.stepExact7`, `C9.stepExact8` (TM/Parse/Sem/DS8.lean, DS9.lean; TM/Parse/Sem/DS89_RECORD.txt) and the regime `TM.Parse.Sem.regimeAll` (TM/Parse/Sem/Regime.lean; TM/Parse/Sem/REGIME_RECORD.txt); the head columns `TM.Parse.hcolsZero_of` (TM/Parse/LemmaPDM.lean) | proven and replayed (also lean/records/final/) |
| (P): the profile numbers of the 32 reading heads of layer 1 | `TM.Parse.numsAll` (TM/Parse/Nums.lean), from the head certificates `R1.H4B.H0` .. `H31` (H0-H16 the joint paper's files unchanged, lean/COPIED.sha256; H17-H31 from its generator unchanged, lean/R1/H4B/GENERATED_H17_H31.sha256) | proven and replayed (also lean/records/final/ and lean/records/final/) |
| (P): the slot steps of layers 8 and 9 | `TM.Parse.slotStepP8`, `TM.Parse.slotStepP9` (TM/Parse/LemmaPSlot.lean), from `TM.Parse.Slot.Inst8.slotStep8` and `TM.Parse.Slot.Inst9.slotStep9` (sources in TM/Parse/Slot_SLOT_G6.sha256) | proven and replayed (also lean/records/final/) |
| lemma (L) for layers 10-12 | `TM.Look.lemmaL_of_parts` (TM/Look/Inner.lean), with P10 `TM.Look.p10` (TM/Look/P10Full.lean), P11 `TM.Look.L11.p11f` (TM/Look/P11Bridge.lean, from `TM.Look.L11.p11`, TM/Look/P11Proof.lean) and P12 `TM.Look.P12.p12` (TM/Look/P12.lean) | proven and replayed (also lean/records/final/, lean/records/final/, TM/Look/P12_RECORD.txt) |
| lemma (G) for layers 13-15 | `TM.Arith.lemmaG_arith` (TM/Arith/G.lean) | proven and replayed (also lean/records/final/) |
| lemma (V) for the file's head rows | `TM.lemmaV_of_certs` (TM/GlueV.lean, the same proof as lean/TM/GlueV.lean, from which it differs only in its first comment line), from the gap certificates `Models.TMG_YES.gap_main`, `Models.TMG_NO.gap_main`, `Models.TMG_GIVEN.gap_main` (3 x 1,187 chunk modules and three main modules) and `hfn`, `hhY` | proven and replayed, the 3,561 gap chunks included (also the earlier records lean/records/final/ and lean/records/final/) |
| (V): the host's 36 layers meet the joint paper's layer certificate, with bound `TM.Host.Bd0` = 10096243459056 / 2^20 (about 9,628,528), at most 9,950,623 | `TM.Host.hLs_real`, `TM.Host.hlen_real`, `TM.Host.Bd0_nonneg`, `TM.Host.Bd0_le` (TM/Host/LayerCerts.lean), from `hlay`, `hgrp` and `Models.Q4C.layers_cert` (Models/Q4C/Final.lean: the 36 certificates `Models.Q4S.L<l>.cert`, the joint paper's files unchanged, lean/HOST_CERTS_COPIED.sha256) | proven and replayed, the 11,593 certificate modules built from source (also lean/records/final/) |
| (V): the certificates of NO and GIVEN share the final norm and the head of YES | `rfl` for the final norms; `TM.hc_no`, `TM.hc_given` (TM/MainReal.lean, `decide +kernel`) for the heads | proven and replayed; no axioms |
| System 1 on the real parse | `TM.System1.iface_facts`, `TM.System1.iface_sound` (TM/System1/Iface.lean) | proven and replayed (also lean/records/system1_chain_20261231T234801Z.log) |

## 6. Sources and records named above, with their sha256

The paths below are those of this material, from the folder `true-marks/`. The sha256 are those of the project copies: for the files that differ here, `lean/CHANGES_FROM_FROZEN.md` and the CHANGES_FROM_FROZEN.md of their folders give both. Records that are not included are left out of the list. The list gives the sha256 at the date of the newest
version.

```
fa5b00d7f11f69953dd5dc22e7be47d3455de04c103cb99275b293f909c2fcf2  lean/inputs/cert_table/README.md
295c0e4f3370e705249a3617ce93fe624652f0dfa1af68416da9c67c0927f4f3  lean/inputs/cert_table/SHA256SUMS
343858f4857d28a54a12197bf6f113efb24094e25d4362ff406a09be4ed8d671  tests/machine/decode/REPORT_DECODE.md
7e361448bc11237ea5184c4d899e5e7fccf6c1ab4d0a804696f792801190aa2a  lean/inputs/reference_build/MANIFEST.sha256
d6ef9d78d8970f89e5855e8b691a1b1448eb039f6dcc363c6dcb61132b3634f4  lean/inputs/reference_build/VERIFY.json
cab3097006be6e6528f3196a6c0a780b3be4ae8f79374a2deff894c190c9e204  builder/MANIFEST.sha256
0463764f207472732c4c1eff8b626a5e4b425441299f6dca75219270609fa21d  lean/inputs/build_v2/record_v2.json
dd005cf40e01b4679c1f9d4dfb9a8a812ba3c461e436824b1e1c2364eb1ba767  builder/verify_file.py
3fcbe0e72c4a3d9c9498da38f8163ca9236c45d991ba61a9aa3db853a19ce721  lean/COPIED.sha256
4c3b4b4049e7a14d11217d3b9b9a60080ce96b03c7899b1924577d281a320820  lean/HOST_CERTS_COPIED.sha256
8635242a2925447f0316a0dc85b829e1d4bdc45c7c0f3fccb07937070251814f  lean/Models/Q4C/Final.lean
0d6bbaaf4f92b95491b4fafe3b3d1a8cd0c6355d4de7e6b7ebda2e0e0afddf54  lean/R1/H4B/GENERATED_H17_H31.sha256
e6107bbaa9228eabad829c7d7961d4557432b792886d935db8606f05d1ebf675  lean/TM/Arith/G.lean
044f69b5a3658544ed7c76a93965e8ab13b14dde209b27a1ff2a3d7fd443ff35  lean/TM/FileTie/Head.lean
7f377b8c3e0017a19c1bd7d3ee46568dae1845ec83e80298a176efad7a0d5ada  lean/TM/FileTie/Rows.lean
b3745515355a9e6d2260467d6662b4ac2d6571d480c88b0273b86b2c236f8786  lean/TM/Glue.lean
1cc6301c79a37d252ada343075febbc434a72616179c8c3312ca0daae966ad7c  lean/TM/GlueV.lean
a1aaa682e798b8c54bdace9ba4c6ae15eb8f4886a4cf619180de60412f883228  lean/TM/Host/LayerCerts.lean
1fd1c9a22d6396a2482770aab2a25895a602dcc5aa82f971d83fa8307e9ce948  lean/TM/HostFacts.lean
0f564dda158b246c9befa7de2cfaf09afe4ad00bc060d82058bac666cfcff009  lean/TM/HostFactsReal.lean
dbd38c10007a1193a754b0ef920cdff4f4ca58d4b0b083292e34b109e367b521  lean/TM/Interface.lean
5c746b7764a3bd269adf10500335585ea5033f03995c5c46711723eb600afc52  lean/TM/KernelSat.lean
39a87971b9106cc1d62bfccdd89b1d98a4b05ab8f71aff4d887071e9c87ab8eb  lean/TM/Lib32Bridge.lean
48b7897c121090ae489eb72a6d4f6ca2d7beac96bac2719fbc91c191e3851ef9  lean/TM/Look/Inner.lean
9edd170c6221c44821b7845953bbbe8d2b1694159fd52c36057336784473866e  lean/TM/Look/P10Full.lean
a0d1a6fce17e98c0028b37d8dec818ab86e1001e8588c8ba7611c9d30ffb0808  lean/TM/Look/P10_RECORD.txt
dbbf7d640e3892b09535164630b7bf5d26d265ca4e179aafdce99747a4ddc0ae  lean/TM/Look/P11Bridge.lean
6791a2de614eabf3edef3950cc47a7de351191b2c7263de9ecda272260b82bee  lean/TM/Look/P11Proof.lean
ba8e020453ba8a4069e05e69db946605ded50c1af42c2c0fe36d5a6aa9257334  lean/TM/Look/P11_G6.sha256
9c9b03a69d4b846115123d0aceda5f36311233f46eff1634675af02a4db35f0c  lean/TM/Look/P12.lean
37e752310a96661c598dd76d52dcbc688f96cec1d7904ae1c6340f0bef3fa388  lean/TM/Look/P12_RECORD.txt
b5553b789ac2cf870c3381bbc24f3f608cbcc5b0f5481dd915134f58de6578a1  lean/TM/MainFile.lean
a9781c9eaaffddcf010eb9991cb69417dcb62ce23b8ce9d90aab9824e339ef0c  lean/TM/MainFinal.lean
7d2e33c7de0b25a9e26a8e4c21217831294b1f619b7abc224f7117189b384c91  lean/TM/MainReal.lean
35e4bc47b3467208126f1e6616611f89fc28be1b8e5e6593ba67ec30664ef873  lean/TM/MainRealCore.lean
6d2b57591ff8c00512083a54b15e3a5e820f23e8c5387e80cbfe78fabcc6a600  lean/TM/Parse/Axioms6.lean
a40b3c76be3ac69728a608e2707e8e77cf59374d545851101430bbd8836182d7  lean/TM/Parse/G1/Main.lean
dfe09e9d40ee3843fc7bd7e78fdd4a920036fccc8eb3e0e9c124a0b4532ee9ab  lean/TM/Parse/G8/Main.lean
479813e730b99ed03496bef5e2c5f3fc094939ebcb1461387c28c60dfafa0ec3  lean/TM/Parse/GateFacts.lean
02a67e37a493bd447c9e46c62c23ce0c67815d2da33421d02cbee0bc1c0eb620  lean/TM/Parse/LemmaP.lean
4a3904f652919524b28864871573d87503080ee5b25c95f9b4ef0b284283ed35  lean/TM/Parse/LemmaPAll.lean
91df2c67cc6e688d6e353623a937d00492ab2c8f4ff48bcef069452690ade6f0  lean/TM/Parse/LemmaPClosed.lean
64dabaa07bbd39c0f9da55f317a1be39e444b1ad9c7376c1a6380c15852db2d0  lean/TM/Parse/LemmaPClosedOf.lean
60ea2a794a590092a039c8cb72234374392a37f9c338dbbdfe9d93f782b36bb3  lean/TM/Parse/LemmaPDM.lean
4f5841347354ced4a518afaec43b1cc1ada25f9658f60a04fb74bce713714bb1  lean/TM/Parse/LemmaPSlot.lean
74ac6ec3a8040dd9201655d943269c12b42558f467576586d2524f2a89c16c8a  lean/TM/Parse/Nums.lean
cb96bc042b7ecb86c97270eb629a6f4390dc170cf83d4d5124033fd71073dc5c  lean/TM/Parse/Rows.lean
56048811016b3ae4598447e8c50cab43820a04035cbea47e3a2720a1e22bdf59  lean/TM/Parse/Sem/DS8.lean
385619de6257e3e8c4b73adea905419e90fe3f8952617210a58bf49dc76a0fb9  lean/TM/Parse/Sem/DS89_RECORD.txt
68980152ecb1d7d42feb34e93b2be1c3d21532da1a60aa9bde3ee6bdd6847283  lean/TM/Parse/Sem/DS9.lean
2142f0781dd667d5f58ac3a34749e7974e06b010991e2570cb314c626a03f32a  lean/TM/Parse/Sem/ES.lean
ee8b5efc9af0adbacea4b4a883e39f93a1e5805bb41994f3651b7670f7945c7f  lean/TM/Parse/Sem/P5.lean
71fe97cddda72c7520485970265ced3c024f5ab861120ff285240c3e479460fa  lean/TM/Parse/Sem/P5All.lean
6db7fb722a76dded1f671c63a5607e7a1728c52dc663fac5460e33be329aa197  lean/TM/Parse/Sem/REGIME_RECORD.txt
78a845560b0cb39b74a96e2cecaf9f4f60daf5af8c897f1935dbc9f00339f1b3  lean/TM/Parse/Sem/Regime.lean
7741e644256833891be1b1a006f5446dae94af9a5da83004a252cf1e9d2fffba  lean/TM/Parse/Sem/Test/P5AllAx.lean
99b1be7171abd0d7087be5ff14c5f18a0942f7464d7b513d2053c4b7b837a381  lean/TM/Parse/Slot/Inst8.lean
31d2d69dc24d420363ef27e8ad92d37f72c1c044dff9a6534c72544ef47149c9  lean/TM/Parse/Slot/Inst9.lean
4d8910060986a8810ed07bf6927f163c5f6275224346e4628664c8589c4cb581  lean/TM/Parse/Slot_SLOT_G6.sha256
7d10f516e1f5869ac8361c551492ffa9eecf1c5f1111fe37c3d8f4078a311d21  lean/TM/Statement.lean
28beafe143d759571e554057dea444fbb4a3e241b80c406c0f4427d0fcbf0c96  lean/TM/System1/Iface.lean
80cd5d438e487ccd4a442dc3447e6bc020ab01ac9d6370c268aad9050230db70  lean/records/FINAL_TREE_20270101T0742Z.sha256
69440a8481066192aa39d3e867986bb9f19e1db8faddb66eabf66d796ff6cb04  lean/records/host_tie_20270101T0610Z.json
410277b16f381ce27b78d5ce62781c2d9d78493402530d419612a0f91826e983  lean/records/lib32_counterexample_20270101T0608Z.txt
020f9be6a05d7af353744b3ca99c3fd914347a688f2456a13eea450deca0a203  lean/records/system1_chain_20261231T234801Z.log
6bcd076340b42d20be15c5728f84247546e5a0f4da41b9129abdd15a86c8b687  builder/reserved_columns.json
5a47880f8c4927964fbb6ff87dad41b1008d3a33817d917c233baa3cef147b8b  lean/inputs/tie/TIE_RECORD.txt
85a30783e3072c9733c5865bfcaad9bb524c66fa86227eec8dea5bdbacb6c7c9  lean/inputs/tie/extract_file.py
1bec5a3c4a6b481baad37d4cf5aac887619f6dfcbef61b8a3c50d5050bef939f  tests/machine/eqrows/README.md
e0d13023c7a7116f91d4c7dfe157d31a7ff2e0298872c6f9470b7e10648a6e46  tests/machine/eqrows/SHA256SUMS
58845dcb4c915922d6583b1b15e8e162d30efb17709ba7d249d37922171e8ce2  tests/machine/eqrows/a100/SUMMARY.txt
36897ba91ab10d63b2f89097b1792b510c865a4cfdbab78f8f6bf21ead7fb349  tests/machine/eqrows/l4/SUMMARY.txt
a82073f490ae07518f1030a6fc10a9ea0896da0bea7b03fa117076339cc8d8e9  tests/machine/sampler/s1_s7_result.json
11a7a2f3b41f12168d045762b30a674d1dfc9a379cc02f0159690988dcb9375f  tests/machine/sampler/test_s1_s7.py
f5e36a3a52840a39c4e8fbe53b0959296bb5ae8c18f796d7721b8ab58df7b3df  lean/inputs/margins/check_row.py
7a0a1ad88f847bf58743978632f90e7aa5f23456b462e2542f0b0bdd76969ccd  lean/inputs/margins/check_row_verdicts_2.log
2ff630223c9d5f4d82caafafcd96af7f4077a02beb705471635b8e08c8f35bd5  lean/inputs/margins/gen_gap_n.py
3917840bd64523e00cac97523e374996f9400f8470bbc2cf0d5f76abc875629f  lean/TM/GlueV.lean
ae62b2106dc4dcbaabca62d5387707fa44af4c6b720f6886ae36da8ddc07cf38  compiler/mark_vectors.json
```
