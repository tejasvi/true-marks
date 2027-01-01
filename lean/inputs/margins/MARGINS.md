# MARGINS: the verdict rows, the mark vectors and their margins (2026-12-31; version 2)

> Release copy. This record names files of the folder where it was written. This release holds `verdict_rows.json`
> (`builder/`), `mark_vectors.json`, `margins_cert.py`, `mark_row_125.npy`, `margins_mark125.json` and
> `margins_cert_mark125.log` (`compiler/`), `gen_gap_n.py`, `check_row.py` and `check_row_verdicts_2.log` (this folder),
> and the Lean modules (`lean/`). `PATHS.md` says where every other cited file stands, or what replaced it. The changes to
> the text are listed in `CHANGES_FROM_FROZEN.md`.

## Result

At every mark, under the machine contract of the joint paper (contract v2, `NetSem2/Answer2.lean`), the forced verdict's logit
leads the logit of EVERY other token of the head by at least

| verdict | id | certified gap against every other row | closest row | against the other two verdicts | against the mark row 1.02 x row 83399 | against any mark row 1.02 x a public row |
|---|---|---|---|---|---|---|
| YES | 151670 | **296.85** | public 76058 | 315.96 (NO), 316.45 (GIVEN) | 319.88 | 296.06 |
| NO | 151671 | **300.32** | public 77782 | 314.91 (YES), 316.48 (GIVEN) | 314.42 | 299.64 |
| GIVEN | 151672 | **302.12** | public 130497 | 314.86 (YES), 315.95 (NO) | 318.52 | 301.43 |

Worst case over the three verdicts and every row: **296.85** with the mark row of that time (1.02 times the public row of ` ※`, 83399,
rounded to bfloat16 nearest even), and **296.06** for ANY mark output row whose entries are 1.02 e_c (1 + delta_c), |delta_c| <= 2^-8,
for the row e of any public token (so the mark row could move to another sign, or be rounded differently, without a new certificate).
[SUPERSEDED 2027-01-01 00:40Z: the file's mark output row is now bf16(1.25 x row 83399), which this 1.02 bound does not cover; see
"2027-01-01: the mark output row 1.25 x row 83399" below for the gap with the actual row.]

Against the two thresholds at T0 = 2:

| threshold | value | slack of 296.06 | temperature it allows |
|---|---|---|---|
| true point: exp((z - max)/T) is 0 in fp32 below ln(2^-150) = -103.97, so 2 ln(2^150) | 207.94 | **88.11** | T0 = 296.06 / 103.97 = 2.85 |
| the Lean statement's sampler rule S6 (exp exactly 0 from -128 on): needGap = 128 T0 + 4 | 260 | **36.06** | T0 = (296.06 - 4) / 128 = 2.28 |

`margins_cert.py` fails hard (exit code 1, "HARD FAILURE") when any certified gap of a head is below 260 (`--need`): for our rows
with that mark row and for the any-1.02-times-public bound, or for the exact gap of a mark row given with `--mark-row`. Any later
change of a row, the mark row included, must pass it.

The verdict's own logit at its mark is at least 318.4; the largest logit of a public row there is 19.8 (YES), 16.6 (NO), 14.6 (GIVEN).

## What is fixed

- Output rows (`verdict_rows.json`, sha256 c41776c0d275f56b30c90e8b93d0626b7284f5a4269fc83cc9432d6e8ca4e115): the untied head keeps every
  public row; rows 151670..151672 are the verdict rows (bfloat16 bits and values); row 151669 is the mark's output row. h_v = bf16(w_v / g), g = model.norm.weight,
  w_v the effective weights of `effective_weights.npy`. Row sizes sum_c |h_v[c] g_c| = 187.58 / 187.82 / 187.90 (above the largest public
  row, 174.50 at row 18826; kappa times it is 0.016, far below mu / 8); largest entry 118.5 (column 0, where g = 0.0055); no subnormal entry.
- Mark vectors (`mark_vectors.json`, sha256 ae62b2106dc4dcbaabca62d5387707fa44af4c6b720f6886ae36da8ddc07cf38, unchanged from version 1):
  u_v = 63 sign(h_v g) entrywise (0 where the product is 0), the joint paper's construction, written as 2^k u_v with **k = eZ = 49**.
  Supports: 853 / 855 / 856 columns, pairwise disjoint except columns 0 and 4, which all three share (cos(u_v, u_w) = 2/854). As the first
  original layer must see them: at the mark position the stream entering original layer 0 holds exactly u_v[c] 2^49 in every column of
  the support and at most **Ymax = 2^35** in size in every other column. A write of 2^49 u_v[c] onto a column that holds less than 2^46
  in size gives exactly u_v[c] 2^49 (63 2^49 is a bfloat16 number; its ulp is 2^47).
- Versions. Version 1 (mark logit 300, worst gap 271.63) was frozen at 21:17:48Z before its test; it is kept in `v1/` with its hashes
  and numbers. Version 2 keeps version 1's supports and signs (so u and k are byte-identical) and re-optimises the sizes at mark logit
  325; it was frozen at 21:48:24Z, and the rule for replacing version 1 was written at 21:49:16Z, both before its own fresh test sample
  existed (`v2/ROWS_FROZEN_BEFORE_TEST2.sha256`, `v2/DECISION_RULE.txt`). It met the rule on every verdict (below).

## 2027-01-01: the mark output row 1.25 x row 83399

The mark's output row (151669) was then fixed at bf16(1.25 x row 83399), nearest, ties to even (sha256 of its 2,560 values as 16-bit
little-endian numbers: 8a1f96889d80fda0f6582d6b6298becea1e823b7acc943ead1e1b3fb7dca22ec; `mark_row_125.npy`, generated here and compared).
With that row (`margins_cert.py --mark-row mark_row_125.npy`; `margins_mark125.json`, `margins_cert_mark125.log`):

| verdict | certified gap against every other row | closest row | against the mark row 1.25 x row 83399 |
|---|---|---|---|
| YES | **296.852** | public 76058 | 320.21 |
| NO | **300.319** | public 77782 | 313.48 |
| GIVEN | **302.120** | public 130497 | 318.54 |

The gaps against every row are unchanged (the closest rows are public rows), the check against 260 passes, and `gen_gap_data.py
--mark-row` confirms every row in exact integers at G = 260 with the same constants (only the head's sha256 changes, 41b97709... ->
10d9f7a9...; the 1.02 versions of the gap data are kept as `gap_data_*_mark102.json`).  In the Lean certificate only the chunk that holds
row 151669 (H1184 of each verdict) and the three Mains change; they were rebuilt on the build machine's kept disk.

## The bound behind the numbers (same certificate style as the joint paper)

The survival chain (`Cert/LayerSurvive4B.lean`, `survive_range4`) needs only |u_c| <= 256 and eZ in 34..49; with eZlo = eZhi = 49 it
keeps Held at the end of the 36 layers: x_c = u_c 2^49 exactly on the support, |x_c| <= kappa 2^49 off it, with
kappa = 4/3 (Ymax + 72 (Bmax + 1)) / 2^49 = 8.31e-5 (Bmax = 9,950,623, the layer bound of the chain).

`final_logits2` (`NetSem2/Answer2.lean`) proves, inside its proof (the step `key`), for every row t of the head:

    |logit_t - sigma L_t| <= sigma D_t / 50 + (103/100) sigma kappa W_t + 2^-60,
    L_t = sum_c head_t[c] g_c u_c,  D_t = sum_c |head_t[c] g_c u_c|,  W_t = sum_c |head_t[c] g_c|,  sigma = 2^eZ / rho,

with rho = sqrt(sum_c x_c^2 / d + eps), 0 < eps <= 1 (the contract). From Held, rho^2 <= 2^98 (sum_c u_c^2 + (d - nnz) kappa^2) / d + 1,
so sigma >= 1 / Q with Q^2 = (sum_c u_c^2 + (d - nnz) kappa^2) / d + 2^-98. Taking `key` for v and for t:

    logit_v - logit_t >= G_t := (L_v - L_t - (D_v + D_t)/50 - (103/100) kappa (W_v + W_t)) / Q - 2^-59.

The tables are min over t of G_t, with a rational Q+ >= Q (Q+ = 36.365962 / 36.408570 / 36.429856). For u = 63 sign(h g),
L_v = D_v = 63 W_v. The joint paper's own condition (AnsSpec2: win with margin mu, off: kappa W_t <= mu / 8) holds as well:
mu = 10,625.8 / 10,769.7 / 10,836.9, kappa max_t W_t = 0.016 <= mu / 8.

How the numbers were computed (`margins_cert.py`, output `margins.json`, log `margins_cert.log`):
1. every one of the 151,936 rows in float64: each product of two bfloat16 values and u is exact in float64; a sum of 2,560 terms is
   off by at most gamma sum |terms|, gamma = 2560 2^-53 / (1 - 2560 2^-53); that allowance is subtracted, so the float minimum is a
   rigorous lower bound;
2. for the 40 closest rows of each verdict, the other two verdict rows and the mark row: L, D, W again in exact whole numbers (units
   2^-266, as in the joint paper's `check_mark_row.py`) and G_t as an exact rational lower bound; both passes agree;
3. `gen_gap_data.py` repeats the check for every row in exact whole numbers in the form a kernel check takes (below).

## Ordinary positions

The verdict rows push their own logits DOWN at ordinary positions: the weight of verdict v in column c has the sign opposite to the
mean of the normed hidden state xh_c = y_c / g_c there, and the sizes are optimised (smooth maximum of verdict minus best ordinary,
bagged over half samples of texts: `design_rows.py` for the supports, then the sizes again at mark logit 325) on the fitting samples.
At its mark, u_v lights only its own block of columns, so the other two verdicts read about 0 there and the public rows at most 19.8.

Samples: the public Qwen3-4B in bfloat16 on one GPU, written to follow the transformers eager path (`box_fwd.py`; argmax equals the next
token in 78-81% of positions): model texts written behind the page that asks for checked lines, with the sign ` ※`, plus prose and code chunks
as user turns. "Best ordinary" = the largest logit over every row except 151669..151672. The verdict logit is y (bf16) times the stored
row, rounded to fp32 and to bf16 as the file computes it (`ordinary_eval.py`).

| sample | positions | role for version 2 | YES: largest (verdict - best) | NO | GIVEN | medians |
|---|---|---|---|---|---|---|
| fit | 73,959 | fitting | -40.9 | -42.3 | -39.8 | -131 / -117 / -129 |
| check | 96,811 | fitting | -45.3 | -42.5 | -48.4 | -130 / -117 / -128 |
| test | 104,929 | fitting (version 1's fresh test) | -23.9 | -38.6 | -46.8 | -132 / -118 / -130 |
| **test2** | **103,465** | **fresh: 265 new texts, never used** | **-25.5** | **-37.1** | **-32.3** | -132 / -118 / -130 |
| test2, version 1 (paired) | 103,465 | fresh for version 1 too | -15.0 | -20.6 | -30.2 | -131 / -119 / -128 |

Version 1 on its own fresh test sample: -14.6 / -18.1 / -31.7 (`v1/ordinary_test_eval.txt`).

On test2 (version 2): in the model texts the largest value is -30.9 / -43.4 / -32.3; 99.99% of the positions lie below -31.6 /
-43.3 / -42.5. Largest probability of a verdict at temperature 1 anywhere in test2: 10^-11.1 (YES), 10^-16.1 (NO), 10^-14.0 (GIVEN).
Note on the worst YES position: in both test samples it is the same code line, "from vllm import LLM," (in different scripts); one
instance of it was in version 2's fitting data (the first test sample); on test2 it stands in a different file and context.
Details and the worst positions: `ordinary_test2_eval.txt` (and `ordinary_fit_eval.txt`, `ordinary_check_eval.txt`, `ordinary_test_eval.txt`).

## Conditions on the rest of the file (for the certificate to apply)

- At every mark, the added layers write exactly 2^49 u_v for the forced verdict v (Held at the input of original layer 0): every column
  of the support of u_v holds less than 2^46 before the write, every other column at most 2^35 after the added layers. The look-up's
  writes at the mark are at most 2^-6 (its design note), far inside both.
- The head: public rows, our three rows, and a mark row 151669 inside the 1.02-times-a-public-row bound above; for any other mark row,
  run `margins_cert.py ... --mark-row BITS.npy` (exact; it fails hard below 260).
- Everything else as in the joint paper's chain: AnsSpec2's range conditions hold for the new head (finite entries; every row's sum of
  sizes below 2^20; no entry of 2^14 or more; |g| <= 2^10).

## The Lean proof (built 2026-12-31/2027-01-01)

Statement proven for each verdict v (`Models.TMG_YES/NO/GIVEN.gap_main`, G = 260): for every network with the stored head (all
151,936 rows, the chunks below), the stored final norm and 36 original layers carrying `LayerCertW` with a bound Bd <= 9,950,623, under
contract v2 (`K.Ok2`, eps in (0, 1], the shapes of Qwen3-4B, T <= Tmax), whenever the stream entering original layer 0 holds `Held x p u_v
49 (63 * 2^49 + 2^20) Y` with Y <= 2^35, the logits at p satisfy the form of the statement's `Decides`: every logit finite and at most 2^20
in size, and z_t + 260 <= z_v for every t != v.  The proof modules (`lean/`):
- `TM/VerdictGap.lean`: `logit_close2` (the bound inside `final_logits2`, as a lemma; same proof), `final_gap2` (the gap from the per-row
  inequality and sigma >= 1/Q+ from Held), `logit_small` (|z_t| <= (256 * 51/50 + 1.03 kappa) Wm + 2^-60, with sigma <= 1 from sum u^2 >= d),
  `survive_gap4`, `survive_small4` (both after the 36 layers, as `survive_range4`);
- `Cert/LayerGap4B.lean`: the kernel check `pG4` per head row, on the joint paper's one-pass sums `CertL.lH`: no entry of 2^14 or more, sum of
  sizes <= 2^20, row size W_t <= Wm, the own row's sums Pv, Nv, Wv, and for t != v
  2^40 C0 + n1 (Wv + W_t) + 2^40 (5000 (Nv + P_t) + 100 (Pv + Nv + P_t + N_t)) <= 2^40 5000 (Pv + N_t),
  n1 / 2^40 >= 5150 kappa, C0 >= 5000 (260 + 2^-59) Q+ 2^266, Q+^2 >= sum u^2 / d + kappa^2 + 2^-98; and `usq`;
- `Cert/LayerGapSound4B.lean`: `pG4_spec`, `gap_sound4` (the soundness of pG4, as the joint paper's `head_sound4` for pH4);
- `Cert/GapMain4B.lean`: `usq_spec`, `gap_of_check`, `verdict_gap4`, `verdict_decides4`;
- `TM/GlueV.lean`: `lemmaV_of_certs`, lemma (V) of the interface (`LemmaV host base rowH 260`) from (i) the host's 36 layer certificates,
  (ii) the stored final norm, (iii) `(tailNet host rowH).head` = the stored head; `uVec v = uOf4 Q_v` by ten kernel checks of 256
  columns per verdict (`uagreeR`, `uagreeR_spec`; one check over all 2,560 columns took more than 12 GiB). Built against the frozen
  Interface 1.2 (Interface 82d519d5, Q4Data 7e624a7d): rc 0, leanchecker rc 0, axioms standard (`lean_build/mark125/`).
Per verdict (`gen_gap_n.py`, data `gap_data_*.json` from `gen_gap_data.py`, every row checked there in exact integers first): a C module
(constants, `fn_ok`, `q_ok`, `usq_ok` by decide +kernel), 1,187 chunk modules H0..H1186 (128 head rows each, 8 kernel checks of 16 rows),
and Main (`HC_ok`, the numeric side conditions by norm_num, `gap_main`).  Build on a spot machine with 180 cores: 3,564 of
3,564 modules rc 0; the three Mains built; `#print axioms`: every gap_main and all eight lemmas [propext, Classical.choice, Quot.sound],
HC_ok [propext, Quot.sound]; leanchecker by module name, one at a time: 7 of 7 rc 0 (3 Mains, 4 proof modules); no `sorry` anywhere.
After the mark row became 1.25 x row 83399 (2027-01-01), the three chunks H1184 and the three Mains were rebuilt from the kept disk
(the other 3,558 chunk sources are byte-identical, `lean_build/mark125/ax/CHUNK_SOURCES_2.sha256`): H1184 x3 rc 0, Mains rc 0,
gap_main axioms standard, leanchecker on the three Mains rc 0, and TM.GlueV (Interface 1.2) rc 0 with leanchecker rc 0.
Liveness: with a planted claim G = 313 on the chunk that holds the mark row and the verdict rows (H1184 of YES), the kernel rejects exactly
the 16-row blocks 0, 1, 2 and 5, as the float gaps of those blocks predict (312.50, 311.17, 312.13, 306.71 < 313 <= the other four),
on two machines.  The sources of all 3,561 chunks are listed with
sha256 in `lean_build/ax/CHUNK_SOURCES.sha256` (regenerable byte for byte); the compiled chunks stayed on the build machine's disk
for the final assembly.

## Files (the folder where this record was written)

`verdict_rows.json`, `mark_vectors.json`, `effective_weights.npy`, `margins.json`, `margins_cert.log`, `gap_data_*.json`,
`ordinary_*_eval.txt`; scripts `make_rows.py`, `margins_cert.py`, `gen_gap_data.py`, `gen_gap_n.py`, `ordinary_eval.py`, `design_rows.py`,
`design_sizes.py`, `box_fwd.py`, `build_tokens.py`; the Lean sources in `lean/` and the build record in `lean_build/`; the samples and their checksums in `sample/`
(`SHA256SUMS`); version 1 in `v1/`, version 2's frozen record in `v2/`. `check_row.py` and its tests (`test_check_row.py`, logs
`test_check_row.log`, `check_row_verdicts.log`) for the input rows. Cost: four spot L4 machines (one preempted), 42 minutes in all,
0.30 dollars, and the Lean build machines, 78 + 34 minutes, 2.70 dollars; the disk was kept for the final assembly (about 0.50 dollars a day).

## Limits

- Ordinary positions were measured on the public model, i.e. on texts without marks; positions after a mark and a verdict depend on
  the whole file and are measured when it exists.
- The gap covers fp32 logits of the bf16 file as the contract models them; a bf16 softmax is outside the claim (FORMAT.md section 8).
- The ordinary-position numbers are measurements on samples, not a theorem.
