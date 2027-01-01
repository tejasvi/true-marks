# lean/: the statements and proofs in Lean

This folder is the Lean 4 project with the statement about the released file and its proof. Theorem 1 of the paper is
`TM.main_final` with `TM.forcing_final` (`TM/MainFinal.lean`); the statement's definitions are in `TM/Statement.lean`. The
hypotheses of the theorem, and whether each one is proven in Lean or met by a test or a record, are listed in
`TM/HYPOTHESES_REAL.md`.

On 1 January 2027 every module of the tree was compiled from source and then re-checked by Lean's second checker, `leanchecker`,
by module name: 20,691 modules, all 20,691 builds and all 20,691 re-checks with return code 0. The record is in `records/final/`
(`FINAL_RECORD.md`: the summary; `MODULES.txt`: the build and re-check that count for each module; `ALL_RUNS.txt`: every run).
`AXIOMS.txt` lists the axioms of 72 top theorems, as printed after that build; `AXIOMS_LIBRARY.txt` lists those of the other 8,
which belong to the library part below, and `records/final/machine1/axioms.txt` is the printed output of all 80. `TM.main_final`
and `TM.forcing_final` depend on `propext`, `Classical.choice` and `Quot.sound` only.

## What is where

| folder or file | contents |
|---|---|
| `TM/` | the statement, the interface between the added layers and the public model, and the proofs (the look-up, the parse, the arithmetic, the host layers, the ties to the file's bytes) |
| `Cert/`, `NetSem/`, `NetSem2/`, `M3/`, `M6att/`, `VC/`, `R1/`, `Attack/` | the certificate checkers and the network semantics they rest on (partly copied from our earlier work; `COPIED.sha256` lists the copied files) |
| `Models/` | the certificate modules of the public model's embedding table (`Qwen3_4B/`), of the verdict gaps (`TMG_*/`), of the host layers (`Q4C/`, and `Q4S/` as described in `Models/README_Q4S.md`) |
| `inputs/` | records and inputs that the hypotheses cite, and the archives of two generated parts (`inputs/README.md`) |
| `records/` | the final build record (`records/final/`), the list of the tree it built (`FINAL_TREE_20270101T0742Z.sha256`), and a few other records |
| `tools/` | the build and re-check programs (`lean_par.py`, `replay_list.py`, `full_replay.sh`), the import graph without the library part (`graph_base.tsv`), and the generators of data modules |
| `PATHS.md`, `CHANGES_FROM_FROZEN.md` | project paths cited in these files and their places here; every file that differs from the project's copy (for the library part: `CHANGES_FROM_FROZEN_LIBRARY.md`) |

The library part. In the variant of this material that goes with our processor paper (https://doi.org/10.5281/zenodo.25851644),
this folder also holds that paper's library of exact 32-bit sums (`Chip/`), our bridge from it (`TM/Lib32Bridge.lean`,
`TM/Lib32Norm.lean`, `TM/Lib32Unit.lean`, `TM/MainLib32.lean`), a copy of one library file (`copies/Chip/LibNorm.lean`), two tools
and their records, and the axioms of its theorems (`AXIOMS_LIBRARY.txt`). `SHA256SUMS_LIBRARY` lists these files, and
`CHANGES_FROM_FROZEN_LIBRARY.md` those of them that differ from the project's copies; the lines of the part's 22 modules
are counted in `records/LINES_LIB32_PART_20270101T1523Z.txt`, a record of both variants. Only those four modules import the library, and no other module imports
them (the tops are `TM.MainLib32` and `TM.Lib32Unit`). So everything else builds with or without the library part,
`TM.main_final` and `TM.forcing_final` included.

## The generated parts

Three sets of generated modules are not stored here as loose files. Run these in the folder `true-marks/` before a build:

    # the host layer certificates, 11,594 files: see Models/README_Q4S.md (unpack Q4S.tar.zst, or regenerate)
    # the embedding table's chunks, 2,374 files (the folder's own Models/Qwen3_4B files stay as they are):
    zstd -dc lean/inputs/cert_table/cert_src.tar.zst | tar -xf - -C lean --skip-old-files
    # the verdict gaps' chunks, 3,561 files, with their check:
    zstd -dc lean/inputs/gap_certs/gap_src.tar.zst | tar -xf - -C lean
    (cd lean && sha256sum -c --quiet inputs/gap_certs/GAP_SOURCES.sha256) && echo "all 3561 chunks equal"

The two packed files are in the archive true-marks-generated-proofs.tar of the data record.

`records/final/machine1/tree.sha256` lists the sha256 of all 20,691 sources that the final build compiled. The files whose
comments differ here from the built copies are listed in `CHANGES_FROM_FROZEN.md` (those of the library part in
`CHANGES_FROM_FROZEN_LIBRARY.md`), with both sha256.

## Build and re-check

You need Lean 4.35.0-rc3 (commit 470d5ce1) and Mathlib at c55e6e78 (`lean-toolchain`, `lakefile.toml`), with Mathlib's compiled
modules. One requirement of the operating system: the top modules open about 20,600 compiled files at once, and at Linux's default
limit Lean fails with a misleading "failed to read file ... .olean". If `sysctl vm.max_map_count` shows less than 262144, raise the limit first:

    sudo sysctl -w vm.max_map_count=262144

Then, in the folder `lean/`, with PATH reaching the Lean toolchain and MATHLIB_PATH holding Mathlib's compiled module folders
(colon-separated):

    python3 tools/lean_par.py both . BUILD records/final/machine1/graph.tsv tools/FINAL_CAPS.txt OUT --jobs J --mem M

This builds every module of the import graph `records/final/machine1/graph.tsv` and re-checks it with `leanchecker` by name,
each in its own memory-capped scope (passwordless `sudo` for `systemd-run` is needed). It writes nothing but the compiled
modules into the new folder BUILD, the record into the new file OUT, and each run's output into the folder OUT.logs. J is
the number of modules at a time and M the memory in GiB that they may use together, at least 40 (the largest cap in
`tools/FINAL_CAPS.txt`). That graph is the final build's: `tools/replay_list.py` wrote it from the built tree, and it holds
all 20,691 modules. `tools/graph_base.tsv` is the same graph without the 22 modules of the library part (20,669 modules); give
it instead for a build without that part. The final build took 8.18 million process-seconds (3.84 million for the builds,
4.34 million for the re-checks), on two machines with 360 cores in about 7 hours.

The top theorems: `TM.main_final` and `TM.forcing_final` (Theorem 1), `TM.glue_final`, `TM.main_real`, `TM.main_real_core`,
`TM.Host.hLs_real`, `TM.kernelRules_nonempty`, `TM.machineRules_nonempty`, and the file ties `TM.FileTie.*`; with the library part
also `TM.main_real_core_lib32`, `TM.ok3_of_lib` and the theorems `TM.Lib32.*`. After the build, in the folder `lean/`, this
prints the axioms of the 72 (`AXIOMS.txt`):

    LEAN_PATH="$MATHLIB_PATH:$PWD/BUILD" lean tools/axioms_base.lean

With the library part, `records/final/machine1/tools/axioms_final.lean` in its place prints those of all 80.

## Checksums

`SHA256SUMS` lists every file of this folder outside the library part; run `sha256sum -c SHA256SUMS` in `lean/`.
`SHA256SUMS_LIBRARY` lists the files of the library part, in the variant that holds it.

Besides, `inputs/SHA256SUMS` and `inputs/cert_table/SHA256SUMS` list files of `inputs/`, and `Models/HOST_CERTS_Q4S.sha256` and
`inputs/gap_certs/GAP_SOURCES.sha256` list generated parts, whose files appear when their archives are unpacked. All other checksum
lists are records, kept as they were written at their step: `COPIED.sha256`, `COPIED_LIBRARY.sha256`, `HOST_CERTS_COPIED.sha256`,
`VC/COPIED_VC.sha256`, `R1/H4B/GENERATED_H17_H31.sha256`, `inputs/reference_build/MANIFEST.sha256` (the files of the model's
reference build, which are not in this folder), the lists in `TM/` and its subfolders, the list in section 6 of
`TM/HYPOTHESES_REAL.md`, and the lists in `records/`. For some files they hold the checksum of an earlier version or of the copy in
our earlier work, and some name files that are not in this folder, such as compiled files, so `sha256sum -c` reports some of their
lines as FAILED and others as missing. What counts was compared instead: each of the 20,691 modules that the final build compiled
is here, loose or in the packed parts, with the checksum that the build recorded for its source (`records/final/machine1/tree.sha256`),
or differs from that source in comments only; these files are listed in `CHANGES_FROM_FROZEN.md` and `CHANGES_FROM_FROZEN_LIBRARY.md`
with both checksums. Five files that were copied from elsewhere differ from the copy whose checksum their copy list gives in one
comment line each, from which a label was removed before the final build; without their comments they are the same byte for byte:
`Cert/GapMain4B.lean`, `Cert/LayerGapSound4B.lean`, `TM/GlueV.lean` and `TM/VerdictGap.lean` (in `COPIED.sha256`) and
`Cert/LayerSound4B.lean` (in `HOST_CERTS_COPIED.sha256`).
