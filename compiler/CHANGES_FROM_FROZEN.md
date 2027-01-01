# Changes from the frozen programs

Three scripts in this folder differ from their frozen originals. In each, only comments and docstrings changed: they named project
documents or project paths that are not part of this material. No line of code changed. Every other program and data file here
is a byte copy of its frozen original. check_all.sh and cut_tables.py are new: they are not frozen programs, and they only run and
compare the others. moduli.py is a byte copy of the program that wrote moduli.json (sha256
541e14f296d001b381655f19ea4c8a5b3dd1a745ba5d24e448d934a69a6b19d2); no frozen list names it, and its output equals moduli.json byte
for byte (check 4 of check_all.sh).

| file | frozen sha256 | this copy's sha256 | kind of change |
|---|---|---|---|
| build_layers.py | de1818e2e7e2cbd44791e67dea9957959411c91b9a843b03b977db27b1e59443 | e7f747bacb107b0b73c3bba1d3e788c5ecf4f6127e43da94c6b90ad02d21e8c2 | comments only |
| build_arith.py | 9d2ee93b83811c41acf8cd3ddedc380e38d478738f6b17c59bbad358f0c98659 | 75a461b636b85fa6cbb5dde30b25aaef51803cf9c30804207187071caeb3a3e5 | comments only |
| write_layers.py | e457107dc2947b7c55d5cfd6ac5c37e643e3569d133d4a6eb7128934cba4c976 | 5c334c9d9cf3202cc1fec442e2f4696cf5eb2a82ad2bde1f9cdfb931ebc4b53c | comments only |

The comment changes:
- build_layers.py: "DESIGN_LOOKUP.md, section "The layers"" became "the paper's section on the layers".
- build_arith.py: "(DESIGN_ARITH.md)" became "(the paper's section on the arithmetic layers)", and "(section 6a of
  DESIGN_ARITH.md)" became "(the design of the decision layer)".
- write_layers.py: a comment named build_layers.py by its path in the project; it now says "build_layers.py".

None of the three scripts writes its own checksum into its output. With the copies here, the rebuilt layer files, the rebuilt
arith_layers.json and arith_columns.json, and the certificate output equal the frozen files byte for byte (check_all.sh, whose
checks README.md lists).

lookup_leads.py is kept as the byte-identical frozen copy, although its comments name a project document. The reason: the look-up
leads check writes the sha256 of every program it runs into its output, and that output must equal leads_final.json byte for byte.
