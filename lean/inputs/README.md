# lean/inputs/: records and inputs that the Lean statements cite

The hypotheses of the main theorem name files outside the Lean sources: the reference build of the file, a recorded run of the
released file, the tie between the file's bytes and the Lean data, the margins of the verdict rows, and the certificates of the
embedding table. This folder holds them. `PATHS.md` (in `lean/`) maps every project path that a Lean file or record cites to its
place in this release.

| folder | what it holds |
|---|---|
| `reference_build/` | the lists of the first whole build of the file: `MANIFEST.sha256` (7e361448..., before the chat template was set) and the verifier's report `VERIFY.json` (ALL CHECKS PASS; its tensor list equal to that of a second, separate build) |
| `build_v2/` | `record_v2.json`: one recorded run of the released file (MANIFEST cab30970...) at temperature 0.6, with its tokens, the probability of every drawn token, and the verdicts at its five marks |
| `tie/` | `TIE_RECORD.txt`: the sha256 of every Lean module that ties the file's bytes to the Lean data, and the axioms of each tie theorem; `extract_file.py`: the program that read the added layers and the new rows back out of the built file |
| `margins/` | `MARGINS.md` and `MARGINS_NOTE_1.md`: the record of the verdict rows and their certified margins; `gen_gap_n.py`: the generator of the Lean modules of the margin certificate; `check_row.py` and `check_row_verdicts_2.log`: the check that the added layers stay silent on the input rows of the three verdict tokens |
| `gap_certs/` | the 3,561 generated chunk modules of the gap certificate of the three verdicts (`gap_src.tar.zst`), their sha256 (`GAP_SOURCES.sha256`) and a README |
| `cert_table/` | the Lean sources of the certificates about the embedding table (`cert_src.tar.zst`), their build logs (`cert_logs.tar`) and a README |

`CHANGES_FROM_FROZEN.md` lists every file here that differs from its project copy, with both sha256 and the kind of change.
`SHA256SUMS` lists every file of this folder.
