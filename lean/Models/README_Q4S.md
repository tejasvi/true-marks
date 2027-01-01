# lean/Models/Q4S: the host certificates

The Lean sources of the 36 layer certificates of the public Qwen3-4B are generated files: 36 x 322 chunk modules, `C.lean` and
`MANIFEST.json`, 11,594 files and 14.66 GB together, in `Models/Q4S/`. They are not in this folder. There are two ways to get
them, described below.

| file | what it is |
|---|---|
| `Q4S.tar.zst` | a separate archive of the released material, not in this folder: the 11,594 files, names sorted, owner 0, time 2027-01-01 00:00 UTC, GNU tar, zstd 1.5.5 at level 19; 5,660,362,789 bytes, sha256 2efa6c62dc97e623a16ab2de470287889c68f585c14ae651a5464abaaa6c0733 |
| `HOST_CERTS_Q4S.sha256` | the sha256 of every one of the 11,594 files, with paths `Q4S/...` |
| `regen_host_certs.sh` | the second way: it writes the same files from the public model with the generator below, and checks them against the list |
| `gen_layers_n.py` | the earlier work's generator of these files, as published in its data (below) |

Run the commands in the folder `true-marks/`.

1. From the archive (14.66 GB of disk):

       sha256sum Q4S.tar.zst        # 2efa6c62dc97e623a16ab2de470287889c68f585c14ae651a5464abaaa6c0733
       zstd -dc Q4S.tar.zst | tar -xf - -C lean/Models
       (cd lean/Models && sha256sum -c --quiet HOST_CERTS_Q4S.sha256) && echo "all 11594 files equal"

2. Regenerate from the public model:

       bash lean/Models/regen_host_certs.sh lean/Models/gen_layers_n.py PUBLIC lean/Models

   PUBLIC is the public Qwen/Qwen3-4B at revision 1cfa9a7208912126459214e8b04321603b3df60c. The script needs Python 3 with
   numpy, about 8.2 GiB of memory (the generator keeps every layer's matrices until it writes them; a machine with 16 GB is
   enough) and 14.66 GB of disk, and it ends with "ALL 11594 FILES EQUAL" when every file equals the list.
   This script, with the generator and the list of this folder and the public model, was run in full on 2027-01-01: it wrote all
   11,594 files (14,656,289,950 bytes), every one equal to the list, with no file missing and none extra. It took 31.7 minutes
   on a machine with 4 cores, and its largest process used 8.17 GiB. Its record is
   `lean/records/regen_q4s_full_20270101T1341Z.log` (sha256
   b1cf09b2ca4aa5d13eb82d24ef29009d49df2f1a052d82510376b1a13bdeb54d), a cleaned copy of the original record (sha256
   215ccdcf037fe59a25ab26ca1f65ac0012847bcc4de77baa086e184fcd42b4d2); `lean/CHANGES_FROM_FROZEN.md` lists the change.

The generator. `gen_layers_n.py` here is the copy published with the earlier work's data (https://doi.org/10.5281/zenodo.25834537,
archive `skills-with-proof-proofs.tar.gz`, path `skills-with-proof/proofs/lean/generators/lean/cert4b/gen/gen_layers_n.py`;
sha256 baefad52ed5898517dcd4b57218c0aec64b8ee3300fe5ec76dfe39c2f78d9c60). The copy that made the files of the archive has the
sha256 81585cc01a33e7ede927ce618f941feedf750bd815098294f7198693f6ce7f1e; that is the value in the header comment of
`regen_host_certs.sh`, which the script itself never checks. The two copies differ in one line only, line 3 of the docstring: where the public copy ends with "the certificate build, 2026-12-31.", the other copy names the internal role that
wrote it. The generator never writes its docstring into the files it makes, and it needs only Python's standard library and
numpy, so both copies write the same files.

The archive was made from the earlier work's own archive of these sources. All 11,594 files were checked against
`HOST_CERTS_Q4S.sha256` before and after packing, and were searched for private words (no hits).
