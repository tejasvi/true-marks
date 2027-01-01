# The data match of lemma P, part P5 (b): the target

Written 2027-01-01. The statement is Lean (TM.Parse.Sem.DataMatch); this note says what it contains and what it
rests on. All files are in a/lean/TM/Parse/Sem/ and build with no sorry.

## What to prove

    def DataStep (l : ℕ) : Prop :=
      ∀ win : ℕ → ℕ, (∀ c, c < 2560 → zAt BsQ win l c = Mrow (symWin win) l c) →
        ∀ c, c < 2560 → zAt BsQ win (l + 1) c = Mrow (symWin win) (l + 1) c

    def RegimeAll (vq : ℕ) : Prop :=
      ∀ win : ℕ → ℕ, ∀ l, l < 9 → Regime (BsQ l) vq (zAt BsQ win l) (firedAt win l (zAt BsQ win l)) (zAt BsQ win (l + 1))

for l = 0..8, and RegimeAll Models.Qwen3_4B.vq. `dataMatch_of_steps` (proved) composes the nine steps into `DataMatch`
(after every layer 0..9, every column below 2560). zAt, firedAt, Regime: TM.Parse.IntChain / IntModel (agreed,
sha256 36a76d2e.. / e1895861..); BsQ l = TM.Parse.Data.L0(l+1).B (Sem/Chain.lean).
IntModel.lean was later corrected in comments only (old e1895861, new 82033a27); see records/COMMENT_FIXES_20270101T0732Z.md

The statement is for every window `win : ℕ → ℕ` (any tokens, not only texts of the shape): the integer model looks at the window
only through `fired1` and `firedS`, and the model only through `symWin win = tokSym ∘ win`.

## The target row

`Mrow w l c` (Sem/Target.lean) is what column c holds after layer l, for the window's symbols w (place p = 1..32):

* `role l c`: the role of column c after layer l, from `roleTable` (every column layers 1-9 write, with its group and index,
  built from the generated lists of Sem/Cols.lean = layout.json sha256 75fbfcae.. and layout_b.json sha256 883b869e..) and
  `Role.life` (the layers from the one that writes the group to the one before the one that erases it). At every layer
  l = 0..9 each column has at most one live role (checked in Python, see below; the alive columns number 0, 447, 497, 591,
  1019, 1427, 1428, 1073, 1010, 969 after layers 0..9).
* `roleVal w l r`: the value, one definition of Sem/Model.lean (frozen, sha256 a9411fe7..) or Sem/Model89.lean per role,
  codes in units of 2^-14 (DF, DV, DB: 256 times the value in units of 2^-6).
* every column without a live role holds 0 (anchors included: the integer row has 0 there).

Lifetimes (Role.life), as build_layers.py writes and erases:

| group | written in layer | alive after layers | value |
|---|---|---|---|
| CLS[p][i], IND_BR[p], IND_OP[p] | 1 | 1-6 | vN vD vB vNB, vBR, vOP |
| PLACE_SP[p], PLACE_SG[p] (the columns of DIST[1], DIST[2]) | 1 | 1-2 | vSP, vSG |
| Bk[k] | 2 | 2-7 | bk |
| RUN[r], DIVR[c] | 2 | 2-6 | run, divr |
| OPm[q] | 3 | 3-6 | opm |
| DIST0_default | 3 | 3-7 | d0def |
| SCR S0EQ E1 E2 CNT_* CNT_BP* | 3 | 3-6 | s0eq e1 e2 cnt bp1..bp8 (CNT_LTGT = cnt 8 + cnt 9) |
| SCR T_* | 4 | 4-6 | tEQB1 .. tOP2, tBP |
| VEND[e] | 3 | 3-6 | vend |
| T[p][c] | 4 | 4-6 | tT |
| DIST[f][p], p <= 31 | 5 | 5-7 (f <= 6), 5-8 (f >= 7) | dist5 after layer 5, dist6 after 6 |
| DIST[f][32] | 7 | 7 (f <= 6), 7-8 (f >= 7) | dist7def |
| form given, lt, gt, eq | 3 | 3- | fGiven fLt fGt fEq |
| form product exact quot rem sum | 5 | 5- | fProduct fExact fQuot fRem fSum |
| WF | 6 | 6- | ws |
| V1 | 3 (erased on < > in 4) | 3- | v1L3 after 3, v1L4 after 4.. |
| V2 | 3 (erased off // % in 6) | 3- | v2a after 3-5, v2L6 after 6.. |
| DF | 3 | 3- | 256 df |
| DV | 4 | 4- | 256 dvL4 |
| number.s, HASNAME_s, value bits of s (s = 1..13), minus.s (s = 2..13) | 7 | 7- | numberF hasF valF minusS |
| name.s, slot code SC[s][b] (the columns of CLS) | 8 (s <= 6), 9 (s >= 7) | from there | nameM, scM |
| DB[b] | 9 | 9- | 256 dbM |

Head output columns (layer 1 features, slot features) hold 0 in the integer model; T, SCR and VEND, which share POOL_A with
the slot features of layers 8/9, are erased in layer 7.

## Layers 8 and 9 (Sem/Model89.lean)

`selVal w s i` is the code of selection column i of slot s after layer 7 (slot 0: bk w i for i <= 31, d0def w for i = 32;
slot s >= 1: dist6 w s i for i <= 31, dist7def w s for i = 32), `selVals w s` the list in the order of Feat.selCols,
`flagM` / `selM` are IntModel's `flag` / `selPlace` on it. `nameOfM w s` = the name n when flagM = 1 and the symbol at selM is
`.pn n` (slot 0) / `.sn n` (slots 1..13), else none; nameM = [some], scM s b = +1 / -1 by `codeBitN n b` (Q4.nameCode, as
TM.Interface.codeBit), 0 without a name; dbM b = andOut (scM 0 b + df) 2.

What the step proofs of layers 1, 8, 9 need of the data, besides the unit rows: featL1's tokens at each place are the thirty
skeleton tokens (digitIds, spaceId, signIds, breakIds), so `tokSym` gives their class, and every other token fires nothing;
featL8's tokens of slot 0 are the 474 plain ids `(Q4.nameIds.getD n).1`, featL8/featL9's tokens of slot s >= 1 the 474 spaced
ids `.2`, and the down rows of the unit of name n write name.s = +1 and SC[s][b] = +1 / -1 by Q4.nameCode n.

## The units behind each value (from build_layers.py)

Each Model definition is one unit family with its terms, constant and threshold as built: an AND unit is `andOut S N`
(hidden value G / 128 with G = 256 (S - N) + 128, written with 2^-14), a clipped pair `thr S c`, the pair of layer 6
`keepOut (keepGate ..)` (its gate is 384 mod 512, so never between -128 and 384), an erasure 0, the conditional erasures
V1 (layer 4) and V2 (layer 6) `x - andOut (..) * x`. The DV and DB units read DF with the coefficient 1/256, so their S
contains df (not 256 df).

## Check before the proof

The script check_target.py (kept outside a/lean; a copy can be added) runs IntModel's integer model (zAt, fired1, firedS) on
the layer files a/lookup/layers/layer01-09.json (the sources of Data/L01-L09) against a transcription of Mrow, at every column
below 2560 after every layer 0..9: 243 windows (56 well-formed lines of the nine forms, 125 mutated or malformed lines, 62 random windows
over the skeleton, names and other tokens), 0 differences, no fractional step. (The transcription follows Model.lean line by
line; evaluating the Lean functions themselves on windows is too slow without memoization. Test/TargetEval.lean checks some
roles by the kernel.)

## Proved on the model side

* Sem/Sel.lean `selVals_onehot`: the selection codes of every slot are one-hot for every window; `flagM_zero`, `flagM_pos`.
* Sem/SelMatch.lean `sel_of_match : DataMatch → ∀ win, (∀ s < 7, SelOK (zAt BsQ win 7) s) ∧ (∀ s, 7 ≤ s → s < 14 →
  SelOK (zAt BsQ win 8) s)`, i.e. `sel8` / `sel9` of ChainOK; and `flag_selPlace_eq`: on a row that is the model's after
  layer 7 (8), IntModel's `flag z s` / `selPlace z s` are `flagM w s` / `selM w s` (what the firing of the name units needs).
* Sem/P5.lean `chain_row`: `row` of ChainOK (every real row in integer form with Mrow 9 is the ParseRow of the line).

For the Regime, the facts of the model that the gate clauses need are in Sem/L13, L3b, L47, L67 (every value as bI of a
predicate, with uniqueness lemmas). The one the V1 erasure of layer 4 needs, fLt + fGt <= 1, follows from fLt_eq, fGt_eq,
lt_first, gt_first and firstSign_unique.
