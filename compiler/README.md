# compiler/: the programs that made the added layers, and the checks

The 15 added layers in `builder/layers/` were made by the programs in this folder. `check_all.sh` reruns every check of those
layers and compares each output with the stored one.

**The setting.** The checks here are exact computations on the CPU. The file's guarantee, when it runs, holds only with
`torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False` (PyTorch's default is `True`); the machine rules were
tested with that switch and with PyTorch's other settings at their defaults (`tests/machine/`).
No TF32: the rules were tested without it. On an L4 we found no effect, because transformers 5.27.1 computes the rotation
angles without a matrix product.

## Rerun every check

Run these in the folder `true-marks/`. You need Python 3 with numpy. PUBLIC is the folder of the public Qwen3-4B, as in
`builder/README.md`.

    bash compiler/check_all.sh              # 6 checks, about 1.5 minutes, 0.2 GB of memory
    bash compiler/check_all.sh PUBLIC       # the same and 2 more with the public model, about 2 minutes, 0.8 GB

Each check prints one line that begins with PASS or FAIL, and the last line gives the totals. The exit status is 0 only if
every check passed. The outputs and logs go to `compiler/check_output/`.

| check | what must hold |
|---|---|
| block check | every unit of the 15 layer files meets the veto and gate clauses: 0 units failing |
| veto clause, second program | the same clause, checked by a program written separately, with the margin 109727/10 of the sparse veto: 0 violations |
| look-up leads | computed from the stored weights of layers 10 and 11: smallest lead 569.2 (at least 200 are needed); the output equals `leads_final.json` byte for byte |
| moduli of the residue checks | recomputed: the output equals `moduli.json` byte for byte |
| rebuild of layers 13-15 | the arithmetic and decision layers, rebuilt from their tables: the three layer files equal `builder/layers/` byte for byte |
| certificate of layers 13-15 | every table, at every input that its argument allows: ALL CHECKS PASS; the output equals `cert.json` |
| rebuild of layers 1-12 (with PUBLIC) | from the public model and the design data: 12 of 12 layer files equal `builder/layers/` byte for byte |
| verdict margins (with PUBLIC) | at a mark, each verdict's output leads every other row of the output table by at least 296.852 (at least 260 are needed) |

## Files

| files | what they are |
|---|---|
| `build_layers.py`, `gates_lib.py`, `record_units_yes.py`, `verdict_rows.py` | build layers 1-12: the reading of the lines, the names, the records and the look-up |
| `layout.json`, `layout_b.json`, `name_codes.json`, `column_maxima.json`, `record_units_yes.json`, `gates/`, `reserved_columns.json`, `alphabet.json` | the design data of layers 1-12 |
| `block_check_layers.py`, `block_check_layers.json` | the block check of every unit, and its stored output |
| `check_veto_layers_k40.py` | the second program for the veto clause |
| `leads_from_layer.py`, `lookup_leads.py`, `RotQwen3.lean`, `leads_final.json` | the leads of the look-up heads: read from the layer files, computed exactly with the rotation table of `RotQwen3.lean`; the stored output |
| `ac.py`, `build_arith.py`, `write_layers.py` | build layers 13-15, the arithmetic and the verdict, as exact SwiGLU units |
| `moduli.py`, `moduli.json` | the moduli of the residue checks of the arithmetic, their bounds and their tables of representatives |
| `iface.json`, `mark_vectors.json` | the other inputs of layers 13-15: the columns and scales in which layers 1-12 leave the codes of a line, and the vectors of yes, no and given that the state holds at a mark when it enters the public layers |
| `arith_layers.json`, `arith_columns.json` | the stored tables of layers 13-15 |
| `cert_arith.py`, `cert.json` | the certificate of layers 13-15, and its stored output |
| `cut_tables.py`, `margins_cert.py`, `mark_row_125.npy` | the margins of the verdict rows: the two tables cut out of the public model, the exact bound, and the output row of the mark |
| `margins_mark125.json`, `margins_cert_mark125.log` | the stored output of the margins |
| `check_all.sh` | runs all of the above and compares |

`RotQwen3.lean` and the reading layer `builder/read_layer.json` are taken unchanged from the released material of our earlier
work (https://doi.org/10.5281/zenodo.25834541). Comments in the programs call that work "the joint paper" and name some of its
files.

## Changes from the frozen programs

Three programs here differ from their frozen originals, in comments only; `check_all.sh` and `cut_tables.py` are new. See
`CHANGES_FROM_FROZEN.md`.

`SHA256SUMS` lists every file of this folder.
