# The table certificates of Qwen3-4B

These archives hold the Lean certificates about the embedding table of Qwen3-4B that the host facts of the
interface (`TM.HostFacts`, version 1.3) need. The theorem `TM.hostFacts_real` (lean/TM/HostFactsReal.lean) proves those
host facts from them. Its only axioms are propext, Classical.choice and Quot.sound.

| file | contents |
|---|---|
| cert_src.tar.zst | the Lean sources: Models/Qwen3_4B (the 1187 chunks D0..D1186 with 128 rows each, Table, Main), Models/Qwen3_4B/V40 (P40, Src, SrcSound, the 1187 chunks E0..E1186, Table40, Main40) and Cert/Assemble.lean |
| cert_logs.tar | the run log, the axioms of the three theorems, the list of failed chunks (empty) |
| SHA256SUMS | sha256 of the two archives |

The three theorems:

- `Models.Qwen3_4B.table_ok`: the joint paper's table certificate, rebuilt from the bytes of `model.embed_tokens.weight`
  (sha256 eabe5625...). It says that every ordinary row is finite, has no minus zero, is at most 2^20 in size, has every
  entry at least its column's threshold, and meets the veto condition with the margin Kn / 2^64.
- `Models.Qwen3_4B.V40.v40_ok`: the veto condition for the sparse veto v40 (the same weights on 40 columns), with the margin
  Kn40 / 2^64 on every ordinary row. Kn40 / 2^64 is at least the interface's K40 = 10972.7.
- `Models.Qwen3_4B.V40.src_ok`: on every ordinary row, each of the 60 source columns of the layer-10 copy head (column 17,
  DF, DB, DV) is at most 6 rho in size.

The ordinary rows are all 151936 rows except MARK's (151669).

How they were made: lean/tools/gen_table_lean.py wrote the chunks from the embedding bytes and the veto. It is a port of
the joint paper's code/cert/gen_cert.py without numpy, with the same output for D, Table and Main. Each chunk was then
compiled, and its checks (`decide +kernel`) were run by the Lean kernel: Lean 4.35.0-rc3, Mathlib c55e6e78, 150 chunks at a
time, at most 4.5 GB each. The run took 54 minutes on a 180-core machine (2027-01-01, 01:38 to 02:32 UTC) and no chunk
failed. To check the certificates again, unpack cert_src.tar.zst into a copy of lean/ and compile Models/Qwen3_4B/Main.lean
and Models/Qwen3_4B/V40/Main40.lean.
