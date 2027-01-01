# The gap certificate's chunks

The Lean modules of the verdict-gap certificate are generated: for each verdict (YES, NO, GIVEN), 1,187 chunk modules
`Models/TMG_<verdict>/H0.lean` .. `H1186.lean`, 3,561 files and 4.7 GB of text together. `lean/` holds each verdict's `C.lean` and
`Main.lean`; the chunks come in `gap_src.tar.zst`: names sorted, owner 0, time 2027-01-01 00:00 UTC, GNU tar, zstd 1.5.7 at level 12.

Unpack them into the Lean folder and check them, from the folder `true-marks/`:

    zstd -dc lean/inputs/gap_certs/gap_src.tar.zst | tar -xf - -C lean
    (cd lean && sha256sum -c --quiet inputs/gap_certs/GAP_SOURCES.sha256) && echo "all 3561 chunks equal"

`GAP_SOURCES.sha256` lists the sha256 of the 3,561 files. They are the files that the final build compiled; their sha256 equal
the final build's list of sources (`lean/records/final/machine1/tree.sha256`). The generator of these files is
`inputs/margins/gen_gap_n.py` (`inputs/margins/MARGINS.md`, "The Lean proof").
