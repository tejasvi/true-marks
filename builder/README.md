# builder/: the added layers, and the program that joins them with the public model

The model file has 51 decoder layers in the stock Qwen3 format: 15 added layers, then the 36 layers of the public Qwen3-4B,
unchanged. The added layers read the lines of the fixed format, look up earlier results by name, check the arithmetic, and
write the verdict after each mark. The file is about 11.9 GB and is not included. This folder makes it, byte for byte, from the
public model.

`load/make_model.py` does all of it in one command (see `load/README_FIRST.md`). This page shows the steps by hand.

**The setting.** The file's guarantee holds only with `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`;
PyTorch's default is `True`. The machine rules were tested with that switch and
with PyTorch's other settings at their defaults (`tests/machine/`).
No TF32: the rules were tested without it. On an L4 we found no effect, because transformers 5.27.1 computes the rotation
angles without a matrix product.

## Files

| file | what it is |
|---|---|
| `layers/layer01.json` .. `layer15.json` | the 15 added layers as text, in a sparse format: layers 1-12 read the lines and look up names, layers 13-15 check the arithmetic and decide the verdict |
| `read_layer.json` | the reading layer of our earlier work (https://doi.org/10.5281/zenodo.25834541), taken unchanged from its released material |
| `sparse_veto_40.json` | the sparse veto: 40 columns of the state and their weights, with its margin |
| `reserved_columns.json` | the 101 columns that are +0 in the new input rows of yes and given (the row of no has none) |
| `verdict_rows.json` | the output rows of yes, no and given, with the rule that made them |
| `alphabet.json` | the ids and texts of the format's tokens, the four new ones included |
| `build_file.py` | the builder: it joins the public model with the added layers and writes the file folder |
| `verify_file.py` | checks a built folder against its sources, tensor by tensor, with code of its own (none shared with the builder) |
| `set_template.py`, `chat_template.jinja` | set the chat template in `tokenizer_config.json` and change nothing else |
| `MANIFEST.sha256` | the reference list of every file of the released folder (sha256 cab30970...) |
| `TENSORS.sha256` | the reference list of every tensor of the file (sha256 f5a398f4...) |

## Make the file by hand

You need Python 3 with numpy. The verifier's check of the tokenizer also needs the `tokenizers` library.

Fetch Qwen/Qwen3-4B at revision 1cfa9a7208912126459214e8b04321603b3df60c into a folder PUBLIC. It must hold exactly these ten
files: `config.json`, `generation_config.json`, `merges.txt`, `model-00001-of-00003.safetensors`,
`model-00002-of-00003.safetensors`, `model-00003-of-00003.safetensors`, `model.safetensors.index.json`, `tokenizer.json`,
`tokenizer_config.json` and `vocab.json`. The builder names every `.json`, `.txt` and `.safetensors` file of PUBLIC in
`BUILD_INPUTS.sha256` and copies a `LICENSE` into the file folder, so another such file there gives other lists.

Run these in the folder `true-marks/`:

    B=builder; L=""
    for n in 13 14 15 01 02 03 04 05 06 07 08 09 10 11 12; do L="$L $B/layers/layer$n.json"; done
    ARGS="--public PUBLIC --layers $L --read-layer $B/read_layer.json --sparse-veto $B/sparse_veto_40.json --reserved $B/reserved_columns.json --verdict-rows $B/verdict_rows.json --alphabet $B/alphabet.json --mark-factor 1.25 --mark-row-sha256 8a1f96889d80fda0f6582d6b6298becea1e823b7acc943ead1e1b3fb7dca22ec"
    python3 -I $B/build_file.py $ARGS --out FILE
    python3 -I $B/verify_file.py $ARGS --file FILE --out VERIFY.json --compare $B/TENSORS.sha256
    python3 -I $B/set_template.py FILE $B/chat_template.jinja FILE --v1-manifest-sha256 7e361448bc11237ea5184c4d899e5e7fccf6c1ab4d0a804696f792801190aa2a --tensors-sha256 f5a398f48a9a6335c808d849b420c01f5ff6652b437d84f99134fd2dbfe0dd6a
    cmp FILE/MANIFEST.sha256 $B/MANIFEST.sha256 && cmp FILE/TENSORS.sha256 $B/TENSORS.sha256 && echo "the file equals the released one"

What the four programs do:
1. `build_file.py` reads the public file once and writes the folder FILE, with a MANIFEST of every file (sha256 7e361448...).
2. `verify_file.py` checks every tensor against the layer files and the public model. It ends with ALL CHECKS PASS, and its
   list of tensors equals `TENSORS.sha256`. It checks that `tokenizer_config.json` equals the public one apart from the new
   tokens, so it runs before the chat template is set.
3. `set_template.py` sets the chat template. The MANIFEST becomes the released one (cab30970...).
4. `cmp` compares both lists with the released ones.

On one A100 machine with 12 cores, the four steps took 4 minutes together and at most 3.8 GB of memory. The file needs 12 GB of
disk.

The layers are given in the order shown because that order fixes the order of the lines in `BUILD_INPUTS.sha256`. The builder
places each layer by its own index, so the weights do not depend on the order.

## Changes from the frozen builder

`build_file.py` differs from its frozen original in one label line and one comment. The weights, the lists and the MANIFEST are
the same; see `CHANGES_FROM_FROZEN.md`.

Check of the changed line (2027-01-01, on an A100 machine): in a folder named `true-marks/`, the released `build_file.py` wrote
`BUILD_INPUTS.sha256` with sha256 dfc9ce2b..., the list of the reference build. The frozen original, run in the same folder, gave
ee5e4447... instead. Its tensors were the same.

`SHA256SUMS` lists every file of this folder.
