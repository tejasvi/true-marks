# Final build and replay of the true-marks Lean tree, 2027-01-01

## Result

Every module of the tree was compiled from source and then re-checked by the second checker, `leanchecker`, by module name.
There were 20,691 modules. All 20,691 builds ended with rc 0, and so did all 20,691 replays. The only runs that did not end with
rc 0 are the 14 memory kills listed under "Incidents"; each is followed in the log by its rebuild with rc 0.

The axioms of 80 top theorems were printed after the build (`machine1/axioms.txt`). There is no error and no `sorryAx`.
- `TM.main_final`, `TM.forcing_final`, `TM.glue_final`, `TM.main_real`, `TM.main_real_core`, `TM.main_real_core_lib32`,
  `TM.Host.hLs_real`, `TM.lemmaV_of_certs`, `TM.Arith.lemmaG_arith`, `TM.Parse.lemmaP_closedQ`, `TM.Look.p10`, `TM.Look.L11.p11f`,
  `TM.Look.P12.p12`, `TM.kernelRules_nonempty` and the Lib32 leaves depend on `propext`, `Classical.choice` and `Quot.sound` only.
- The file-tie theorems and `TM.hc_no` / `TM.hc_given` depend on no axioms.
- `TM.Host.hlen_real` depends on `propext` only.

## What was checked

- The tree is the Lean folder as frozen at 07:42Z: `records/FINAL_TREE_20270101T0742Z.sha256`, 14,756 `.lean` files, list sha256
  80cd5d43…. The generated certificate chunks come in addition:
  - the table certificate, 2,374 chunks, from `lean/inputs/cert_table/cert_src.tar.zst`;
  - the gap certificate of the three verdicts, 3,561 chunks, from the verdict build's checked archive.
- On the first machine, every file of the frozen list was checked against it before the build (all 14,756 equal). The sha256 of
  all 20,691 source files built is `machine1/tree.sha256` (list sha256 6fd9c135…).
- The 11,593 sources of the host layer certificates (Models/Q4S) came from a checked copy of the joint paper's archive on the
  project's Lean machine. That copy passed `sha256sum -c` against `HOST_CERTS_COPIED.sha256`
  (all 11,593 equal), and the machine checked them again as part of the frozen list. a/lean's own Q4S files equal the archive's
  sources by `records/Q4S_SOURCES_COMPARE_20270101T0636Z.txt` (644e6aee; archive list
  `Q4S_SOURCES_ARCHIVE_20270101T0636Z.sha256`, f666761c).
- Toolchain: Lean 4.35.0-rc3 (commit 470d5ce1) with Mathlib c55e6e78, on both machines from the same pack (sha256 6f8c5496…).
- Every Lean process ran in its own systemd scope with a memory cap and no swap, at nice 10. Builds and replays were run by
  `tools/lean_par.py` with the caps of `tools/FINAL_CAPS.txt` and the later variants `FINAL_CAPS2-4.txt`, kept in the records.

## Where and how

- **machine-1**, spot machine with 360 cores, 07:43:37-12:52:34Z: all builds; the replays of the whole theorem chain (the 862 modules
  that are not generated chunks); and about 7,200 chunk replays.
- **machine-2**, spot machine with 360 cores, 10:55:42-14:40Z: the remaining chunk replays (11,065 Q4S, table and gap chunks; 1,187 G1;
  1,187 G8), the replays of 8 chain modules, and the rebuild of 216 chunks described below.
- machine-2 received machine-1's compiled files in three copies. Each was checked on machine-2 against a sha256 list made on
  machine-1, and all files were equal:
  - 17,685 files outside TM/ (`b2_oleans_*`). This list was made after the copy; the files had been finished by 10:26Z and
    nothing rewrote them.
  - 1,794 TM files (`b2_tm_*`), list made before the copy.
  - the 1,187 G8 chunks (`b2_g8c_*`), list made before the copy.
- Every run line of every log is in `ALL_RUNS.txt`: 41,459 lines, each prefixed with its machine and lane.
- `MODULES.txt` gives, for each module in import order, the build run and the replay run that count (machine, lane, rc, wall time,
  cap, peak), and the number of earlier runs that did not end with rc 0.

## Incidents

1. **Scheduler swap.** The first scheduler left cores idle because its memory caps, not real memory, were the limit. It was
   paused at 10:26Z, its running builds were allowed to finish, and it was stopped at 10:40Z. This stop is what ends
   `machine1/run.log` with "FAILED: lean_par"; it is not an error. Later lanes built the rest (`BUILD_2` to `BUILD_10`). Extra
   replay lanes ran beside them (`CHAIN_*`, `SIDE_*`).
2. **Fourteen memory kills.** The gate unit modules `TM.Parse.G8.U8_0`-`U8_6` and `U9_0`-`U9_6` were killed for memory at
   6 GiB (signal 9, peak 11.96 GB). The cap file of one lane set 6 GiB for all of `TM.Parse.G8.*` instead of only the chunks
   `TM.Parse.G8.C.*`. The automatic rerun did not fire either, because a memory kill reaches the scheduler as signal 9 and the
   rerun rule only caught 137. The killed runs stay in the log; all 14 were rebuilt at 24 GiB with rc 0 (`BUILD_6`). The cap
   file and the rerun rule were corrected.
3. **216 builds without record lines.** 216 chunks `TM.Parse.G8.C.*` finished while their scheduler was paused, so they have
   compiled files but no record lines (`machine1/unrecorded.txt`, with each file's sha256). The tail on machine-1 used these
   files. machine-2 rebuilt the 216 from source, with sources checked against the frozen list, and all 216 compiled files are
   byte-identical to machine-1's (`machine2/COMPARE_RB.txt`: 216 equal, 0 differ). Their build lines are machine-2's (`BUILD_RB`).
4. **Eight late replays.** Eight chain modules built by the second scheduler were missed by the chain replay lanes: TM.MainReal,
   TM.Parse.Slot.Inst8a and Inst9a, TM.Parse.Sem.DMC.F8_03, F8_04, F9_01 and F9_02, and TM.Parse.Sem.Regime. machine-2 replayed
   them from the checked TM copy, all rc 0 (`REPLAY_LAST`).

## Files in this folder

- `FINAL_RECORD.md`: this summary.
- `MODULES.txt` (a9920fdc…) and `ALL_RUNS.txt` (4f760b77…).
- `machine1/`: the logs of every lane on machine-1, `run.log`, `graph.tsv`, `tree.sha256` (6fd9c135…), `axioms.txt` (ec76fd61…),
  `unrecorded.txt`, the copy lists, and the per-run outputs `logs_machine1.tar.zst`. The same as one archive:
  `records_machine1.tar` (2f37a497…).
- `machine2/`: the replay and rebuild logs, `COMPARE_RB.txt` (cae466d7…), the copy checks, and `logs_machine2.tar.zst`. The same
  as archives: `records_machine2.tar` (4efb5019…) and `records_machine2_last.tar` (a8eb80f6…).

## Cost

machine-1 about 22.40 dollars, machine-2 about 16.30 dollars. Both machines, and the Lean machine with its disk, were deleted and checked
gone by name.
