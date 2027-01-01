# Changes from the frozen builder

One script in this folder differs from its frozen original: build_file.py. verify_file.py and set_template.py are byte copies of
their frozen originals; the data files (layers/, the five JSON inputs, chat_template.jinja, MANIFEST.sha256, TENSORS.sha256)
are byte copies too.

| file | frozen sha256 | this copy's sha256 | kind of change |
|---|---|---|---|
| build_file.py | 03db3159ef447e5206dbe1ae6045f721d1c12b1d298cb7c1264bc1fbc35ed98e | f99cdec634b2f02fb4a8c1a538996d50c6e6ea3c1d683797cc8e3c116e703c22 | the one label line (380), and one comment line (8) |

The two changed lines:

    8   - What the file holds (FORMAT.md, DESIGN_LOOKUP.md, DESIGN_ARITH.md, the verdict part's files):
        + What the file holds (the format of the checked lines and the designs of its layers):
    380 -            name = name.split('/true-marks/')[-1] if '/true-marks/' in name else 'public/' + os.path.basename(name)
        +            name = 'public/' + os.path.basename(name)

Line 8 is a comment; it named project documents that are not part of this material.

Line 380 names each input in BUILD_INPUTS.sha256. The old line labelled an input by its path when the path contained a folder
named true-marks, so a reader who unpacked the material into such a folder got other labels. That gave a different
BUILD_INPUTS.sha256 and MANIFEST.sha256, although every tensor was the same. With the new line, every input is labelled
public/<file name> wherever it lies. The builder then writes exactly the files it wrote before, whatever the folder is called:
- the same weights and TENSORS.sha256 (f5a398f4...);
- BUILD_INPUTS.sha256 dfc9ce2b...;
- MANIFEST.sha256 7e361448... before the chat template is set and cab30970... after it.

The check of this is described in README.md, section "Changes from the frozen builder".
