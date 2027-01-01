# Project paths and their places in this material

The Lean files and records were written in the project's folders. Every project path that a shipped document cites stands here with its place in this material (paths from the folder `true-marks/`), or with the note that the file is not included. The last column counts the files of lean/ that cite it; 0 means that the path was replaced in the documents that cited it (TM/HYPOTHESES_REAL.md, ATTACK_STATEMENT.md). Names of machines and helpers inside project paths are written as <machine> and <helper>, the two machines of the final build as <machine1> and <machine2>.

| project path | here | note | cited by |
|---|---|---|---|
| `a/arith` | `compiler/` | the programs and data of the arithmetic layers | 2 |
| `a/arith/DESIGN_ARITH.md` | the design of the arithmetic layers | not included | 1 |
| `a/arith/cert_tables.json` | an export of the arithmetic tables | not included; the Lean data of layers 13-15 in lean/ were generated from it | 1 |
| `a/arith/iface.json` | `compiler/iface.json` |  | 4 |
| `a/arith/layers` | `builder/layers/` |  | 1 |
| `a/arith/layers/layer13.json` | `builder/layers/layer13.json` |  | 2 |
| `a/cert_table/README.md` | `lean/inputs/cert_table/README.md` |  | 0 |
| `a/cert_table/SHA256SUMS` | `lean/inputs/cert_table/SHA256SUMS` |  | 0 |
| `a/decode/REPORT_DECODE.md` | `tests/machine/decode/REPORT_DECODE.md` |  | 0 |
| `a/file/build_<machine>/MANIFEST.sha256` | `lean/inputs/reference_build/MANIFEST.sha256` |  | 0 |
| `a/file/build_<machine>/VERIFY.json` | `lean/inputs/reference_build/VERIFY.json` |  | 0 |
| `a/file/build_v2` | `builder/` | the released folder's lists | 0 |
| `a/file/build_v2/MANIFEST.sha256` | `builder/MANIFEST.sha256` |  | 0 |
| `a/file/build_v2/record_v2.json` | `lean/inputs/build_v2/record_v2.json` |  | 0 |
| `a/file/verify_file.py` | `builder/verify_file.py` |  | 0 |
| `a/lean` | `lean/` |  | 7 |
| `a/lean/COPIED.sha256` | `lean/COPIED.sha256` |  | 0 |
| `a/lean/HOST_CERTS_COPIED.sha256` | `lean/HOST_CERTS_COPIED.sha256` |  | 0 |
| `a/lean/Models/Q4C/Final.lean` | `lean/Models/Q4C/Final.lean` |  | 0 |
| `a/lean/Models/Qwen3_4B/P.lean` | `lean/Models/Qwen3_4B/P.lean` |  | 3 |
| `a/lean/R1/H4B/GENERATED_H17_H31.sha256` | `lean/R1/H4B/GENERATED_H17_H31.sha256` |  | 0 |
| `a/lean/TM/Arith/G.lean` | `lean/TM/Arith/G.lean` |  | 0 |
| `a/lean/TM/FileTie/Head.lean` | `lean/TM/FileTie/Head.lean` |  | 0 |
| `a/lean/TM/FileTie/Rows.lean` | `lean/TM/FileTie/Rows.lean` |  | 0 |
| `a/lean/TM/Glue.lean` | `lean/TM/Glue.lean` |  | 0 |
| `a/lean/TM/GlueV.lean` | `lean/TM/GlueV.lean` |  | 0 |
| `a/lean/TM/Host/LayerCerts.lean` | `lean/TM/Host/LayerCerts.lean` |  | 0 |
| `a/lean/TM/HostFacts.lean` | `lean/TM/HostFacts.lean` |  | 0 |
| `a/lean/TM/HostFactsReal.lean` | `lean/TM/HostFactsReal.lean` |  | 0 |
| `a/lean/TM/Interface.lean` | `lean/TM/Interface.lean` |  | 0 |
| `a/lean/TM/KernelSat.lean` | `lean/TM/KernelSat.lean` |  | 0 |
| `a/lean/TM/Look/Inner.lean` | `lean/TM/Look/Inner.lean` |  | 0 |
| `a/lean/TM/Look/P10Full.lean` | `lean/TM/Look/P10Full.lean` |  | 0 |
| `a/lean/TM/Look/P10_RECORD.txt` | `lean/TM/Look/P10_RECORD.txt` |  | 0 |
| `a/lean/TM/Look/P11Bridge.lean` | `lean/TM/Look/P11Bridge.lean` |  | 0 |
| `a/lean/TM/Look/P11Proof.lean` | `lean/TM/Look/P11Proof.lean` |  | 0 |
| `a/lean/TM/Look/P11_G6.sha256` | `lean/TM/Look/P11_G6.sha256` |  | 0 |
| `a/lean/TM/Look/P12.lean` | `lean/TM/Look/P12.lean` |  | 0 |
| `a/lean/TM/Look/P12_RECORD.txt` | `lean/TM/Look/P12_RECORD.txt` |  | 0 |
| `a/lean/TM/MainFile.lean` | `lean/TM/MainFile.lean` |  | 0 |
| `a/lean/TM/MainFinal.lean` | `lean/TM/MainFinal.lean` |  | 0 |
| `a/lean/TM/MainReal.lean` | `lean/TM/MainReal.lean` |  | 0 |
| `a/lean/TM/MainRealCore.lean` | `lean/TM/MainRealCore.lean` |  | 0 |
| `a/lean/TM/Parse/Axioms6.lean` | `lean/TM/Parse/Axioms6.lean` |  | 0 |
| `a/lean/TM/Parse/G1/Main.lean` | `lean/TM/Parse/G1/Main.lean` |  | 0 |
| `a/lean/TM/Parse/G8/Main.lean` | `lean/TM/Parse/G8/Main.lean` |  | 0 |
| `a/lean/TM/Parse/GateFacts.lean` | `lean/TM/Parse/GateFacts.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaP.lean` | `lean/TM/Parse/LemmaP.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaPAll.lean` | `lean/TM/Parse/LemmaPAll.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaPClosed.lean` | `lean/TM/Parse/LemmaPClosed.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaPClosedOf.lean` | `lean/TM/Parse/LemmaPClosedOf.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaPDM.lean` | `lean/TM/Parse/LemmaPDM.lean` |  | 0 |
| `a/lean/TM/Parse/LemmaPSlot.lean` | `lean/TM/Parse/LemmaPSlot.lean` |  | 0 |
| `a/lean/TM/Parse/Nums.lean` | `lean/TM/Parse/Nums.lean` |  | 0 |
| `a/lean/TM/Parse/Rows.lean` | `lean/TM/Parse/Rows.lean` |  | 1 |
| `a/lean/TM/Parse/Sem` | `lean/TM/Parse/Sem` |  | 1 |
| `a/lean/TM/Parse/Sem/DS8.lean` | `lean/TM/Parse/Sem/DS8.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/DS89_RECORD.txt` | `lean/TM/Parse/Sem/DS89_RECORD.txt` |  | 0 |
| `a/lean/TM/Parse/Sem/DS9.lean` | `lean/TM/Parse/Sem/DS9.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/ES.lean` | `lean/TM/Parse/Sem/ES.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/P5.lean` | `lean/TM/Parse/Sem/P5.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/P5All.lean` | `lean/TM/Parse/Sem/P5All.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/REGIME_RECORD.txt` | `lean/TM/Parse/Sem/REGIME_RECORD.txt` |  | 0 |
| `a/lean/TM/Parse/Sem/Regime.lean` | `lean/TM/Parse/Sem/Regime.lean` |  | 0 |
| `a/lean/TM/Parse/Sem/Test/P5AllAx.lean` | `lean/TM/Parse/Sem/Test/P5AllAx.lean` |  | 0 |
| `a/lean/TM/Parse/Slot/Inst8.lean` | `lean/TM/Parse/Slot/Inst8.lean` |  | 0 |
| `a/lean/TM/Parse/Slot/Inst9.lean` | `lean/TM/Parse/Slot/Inst9.lean` |  | 0 |
| `a/lean/TM/Parse/Slot_SLOT_G6.sha256` | `lean/TM/Parse/Slot_SLOT_G6.sha256` |  | 0 |
| `a/lean/TM/Statement.lean` | `lean/TM/Statement.lean` |  | 0 |
| `a/lean/TM/System1/Iface.lean` | `lean/TM/System1/Iface.lean` |  | 0 |
| `a/lean/records/FINAL_20270101T0743Z` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/FINAL_20270101T0743Z/ALL_RUNS.txt` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/FINAL_RECORD.md` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/MODULES.txt` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/SHA256SUMS` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/records_<machine1>.tar` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/records_<machine2>.tar` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/records_<machine2>_last.tar` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/<machine1>/axioms.txt` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_20270101T0743Z/<machine1>/tree.sha256` | `lean/records/final/` | the final build record (machine folders renamed machine1, machine2) | 0 |
| `a/lean/records/FINAL_TREE_20270101T0742Z.sha256` | `lean/records/FINAL_TREE_20270101T0742Z.sha256` |  | 0 |
| `a/lean/records/G_replay_all_20270101T0428Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/H4B_build_20270101T0415Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/P10_replay_20270101T0411Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/P11_G6_replay_20270101T0613Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/P_replay_20270101T0507Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/<helper>_datamatch_20270101T0513Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/<helper>_host_tie_20270101T0610Z.json` | `lean/records/host_tie_20270101T0610Z.json` | renamed copy | 0 |
| `a/lean/records/<helper>_hostcerts_20270101T0640Z.log` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/lean/records/system1_chain_20261231T234801Z.log` | `lean/records/system1_chain_20261231T234801Z.log` |  | 0 |
| `a/lookup` | `compiler/` | the programs and data of the look-up layers | 3 |
| `a/lookup/DESIGN_LOOKUP.md` | the design of the look-up layers | not included | 3 |
| `a/lookup/build_layers.py` | `compiler/build_layers.py` | release copy (comments) | 5 |
| `a/lookup/gates` | `compiler/gates/` |  | 13 |
| `a/lookup/gates/skeleton_F32.json` | `compiler/gates/skeleton_F32.json` |  | 2 |
| `a/lookup/layers/layer01-09.json` | `builder/layers/layer01-09.json` |  | 1 |
| `a/lookup/layers/layer01.json` | `builder/layers/layer01.json` |  | 3 |
| `a/lookup/layers/layer02.json` | `builder/layers/layer02.json` |  | 1 |
| `a/lookup/layers/layer03.json` | `builder/layers/layer03.json` |  | 1 |
| `a/lookup/layers/layer04.json` | `builder/layers/layer04.json` |  | 1 |
| `a/lookup/layers/layer05.json` | `builder/layers/layer05.json` |  | 1 |
| `a/lookup/layers/layer06.json` | `builder/layers/layer06.json` |  | 1 |
| `a/lookup/layers/layer07.json` | `builder/layers/layer07.json` |  | 1 |
| `a/lookup/layers/layer08.json` | `builder/layers/layer08.json` |  | 14 |
| `a/lookup/layers/layer09.json` | `builder/layers/layer09.json` |  | 1 |
| `a/lookup/layers/layer10.json` | `builder/layers/layer10.json` |  | 1 |
| `a/lookup/layers/layer11.json` | `builder/layers/layer11.json` |  | 1 |
| `a/lookup/layers/layer12.json` | `builder/layers/layer12.json` |  | 2 |
| `a/lookup/layout.json` | `compiler/layout.json` |  | 8 |
| `a/lookup/layout_b.json` | `compiler/layout_b.json` |  | 4 |
| `a/lookup/name_codes.json` | `compiler/name_codes.json` |  | 5 |
| `a/lookup/reserved_columns.json` | `builder/reserved_columns.json` |  | 7 |
| `a/lookup/sparse_veto_40.json` | `builder/sparse_veto_40.json` |  | 5 |
| `a/lookup/tie/TIE_RECORD.txt` | `lean/inputs/tie/TIE_RECORD.txt` | release copy | 0 |
| `a/lookup/tie/extract_file.py` | `lean/inputs/tie/extract_file.py` | release copy | 2 |
| `a/lookup/tie/gen_p12.py` | a generator of Lean data | not included; the modules it wrote are in lean/ | 1 |
| `a/lookup/veto_v40_vetook` | the look-up design's veto check | not included | 1 |
| `a/runs/eqrows_4b_allT` | `tests/machine/eqrows/` |  | 0 |
| `a/runs/eqrows_4b_allT/README.md` | `tests/machine/eqrows/README.md` |  | 0 |
| `a/runs/eqrows_4b_allT/SHA256SUMS` | `tests/machine/eqrows/SHA256SUMS` |  | 0 |
| `a/runs/eqrows_4b_allT/a100/SUMMARY.txt` | `tests/machine/eqrows/a100/SUMMARY.txt` |  | 0 |
| `a/runs/eqrows_4b_allT/l4/SUMMARY.txt` | `tests/machine/eqrows/l4/SUMMARY.txt` |  | 0 |
| `a/runs/sampler_rules/s17run/s1_s7_result.json` | `tests/machine/sampler/s1_s7_result.json` |  | 0 |
| `a/runs/sampler_rules/test_s1_s7.py` | `tests/machine/sampler/test_s1_s7.py` | release copy | 0 |
| `a/verdict/MARGINS.md` | `lean/inputs/margins/MARGINS.md` | release copy | 0 |
| `a/verdict/check_row.py` | `lean/inputs/margins/check_row.py` | release copy | 0 |
| `a/verdict/check_row_verdicts_2.log` | `lean/inputs/margins/check_row_verdicts_2.log` | release copy | 0 |
| `a/verdict/gen_gap_n.py` | `lean/inputs/margins/gen_gap_n.py` |  | 0 |
| `a/verdict/lean/TM/GlueV.lean` | `lean/TM/GlueV.lean` | byte-identical proof; one comment line differs | 0 |
| `a/verdict/lean_build/ax/CHUNK_SOURCES.sha256` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/lean_build/ax/LEANCHECK_TIMES.txt` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/lean_build/mark125/ax/LEANCHECK_TIMES_2.txt` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/lean_build/p4/out1.tar.gz` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/lean_build/p4/out8.tar.gz` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/mark_vectors.json` | `compiler/mark_vectors.json` |  | 4 |
| `a/verdict/p4/P4_BUILD.txt` | `lean/records/final/` | superseded by the final build record, not included | 0 |
| `a/verdict/p4/P4_NOTE_1.md` | `lean/records/final/` | superseded by the final build record, not included | 0 |
