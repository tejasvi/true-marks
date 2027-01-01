# Changes of the library part from the project copies

This file belongs to the library part, the files listed in `SHA256SUMS_LIBRARY`. Every file of the library part that differs from its copy in the project is listed here with both sha256 and the kind of change. `AXIOMS_LIBRARY.txt` holds the 8 lines of `records/final/machine1/axioms.txt` that `AXIOMS.txt` leaves out (those of `TM.main_real_core_lib32`, `TM.ok3_of_lib` and `TM.Lib32.*`), and `COPIED_LIBRARY.sha256` the 18 lines of the project's `COPIED.sha256` for the files of `Chip/`. `SHA256SUMS_LIBRARY` and this file were written for this material; every other file of the library part is a byte copy.

| file | sha256 of the project copy | sha256 of this copy | kind of change |
|---|---|---|---|
| TM/Lib32Norm.lean | caf46f16ab7860a3701adf426462966375c1f44d17485d90a7a1b701a9cedfd3 | 48f49b32adf69471992685218a09ecbe94d6f32ea611cedde5fc2f4319994cc5 | comments only: the project path of the copied LibNorm.lean replaced by copies/Chip/LibNorm.lean (library part) |
| records/final/machine1/tools/axioms_final.lean | d155af51a1a08235cb75cd12e39f0d755fcdd0d57bd36255cdaea7a1dd67ec5b | d155af51a1a08235cb75cd12e39f0d755fcdd0d57bd36255cdaea7a1dd67ec5b | final build record: renamed (the file or folder name held a machine name) |
| tools/libnorm_compare.py | 222d66fd86ff63737caadc711561de2898af339485fcf61067c9c1760d72f905 | ef2972da6b7f3f1b7e9024956933b8fd488ab1a9cd3c9d123ee5793f55067c21 | comments only: the project path of the copied LibNorm.lean replaced by copies/Chip/LibNorm.lean (library part) |

## Project paths of the library part

As in `PATHS.md`: the project paths that the shipped files cite for the library part, with their places in this material (paths from the folder `true-marks/`). The last column counts the files of lean/ that cite the project path; 0 means that it was replaced in the document that cited it (TM/HYPOTHESES_REAL.md).

| project path | here | note | cited by |
|---|---|---|---|
| `a/lean/TM/Lib32Bridge.lean` | `lean/TM/Lib32Bridge.lean` |  | 0 |
| `a/lean/records/lib32_counterexample_20270101T0556Z.txt` | `lean/records/lib32_counterexample_20270101T0608Z.txt` | the regenerated record, in the library part | 0 |
