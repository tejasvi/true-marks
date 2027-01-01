# true-marks

This folder goes with the paper "A language model that cannot mark a false statement as proven" (https://doi.org/10.5281/zenodo.25856502). It makes a version of the public language model Qwen3-4B that writes its calculations as short lines, each followed by a special mark. Layers that a compiler has added to the model read each line and force the next token: yes, no or given. Our display puts these verdicts into the margin:

        given | a = 146
      refused | b = 3 * a = 428
       proven | b = 3 * a = 438
       proven | c = b / 2 = 219
    last line | 219 = (3 * 146) / 2
              | true for the numbers written in it; all of them stand in the request
    unchecked | whether this line answers the question

A theorem, proven in Lean about this file, says that for every prompt and for every token that a sampler can take, a line with a yes is true, if the starting numbers (the lines marked given) are. A prompt must be text: if a user types the names of the new tokens, they have to stay letters. The programs in `load/` see to that; the chat address of a server does not.

## First: one setting of PyTorch

The marks can be relied on only with

    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False

PyTorch's default is `True`. With the default we measured 1,164 wrong verdicts at 151,742 marks in texts made to break the file, and three false calculations got a yes. All of them stood in texts of fewer than 1,500 tokens, where 16% of the marks went wrong. With `False` none went wrong. Its other settings have to stay at their defaults, in particular no TF32 (`torch.backends.cuda.matmul.allow_tf32 = False`). The file cannot change a setting by itself. `load/true_marks.py` sees to both, tests itself and gives you no model if one verdict is wrong. For vLLM install the small add-on `load/exact_sums`.

## Make the model file

    cd load
    python3 make_model.py ../model
    python3 example.py ../model          # one word problem from end to end

`make_model.py` fetches the public model (8 GB), joins it with the added layers in `builder/`, compares the checksum of every file with the released list and runs the self-test. From nothing it took us about nine minutes: 110 s to install PyTorch and transformers, 216 s for the download on a fast line, and 223 s for the rest. You need Python 3.10 or newer with numpy, PyTorch 2.9.1 and transformers 5.27.1, a graphics card with 16 GB for the self-test (`--no-test` leaves it out), and 21 GB of disk. `load/README_FIRST.md` says what a mark means and what you have to take care of.

## The folders

| folder | what is in it |
|---|---|
| `load/` | everything to make, load and try the model file |
| `builder/` | the added layers as text, and the program that joins them with the public model |
| `compiler/` | the programs that write the added layers and check them |
| `lean/` | the proofs; `lean/README.md` says how to check them. The generated files that it names, two packed sets in `lean/inputs/` and `Q4S.tar.zst`, are too large for this place; they are in the data record (`true-marks-generated-proofs.tar` and `Q4S.tar.zst`) |

The tests of the paper, with every text and every verdict, are in the data record (https://doi.org/10.5281/zenodo.25856500).

## Limits

The theorem covers lines of arithmetic with whole numbers of up to nine digits, in texts of at most 4,096 tokens, one text at a time. It assumes rules of the machine's arithmetic and of the sampler; they were tested on two graphics cards (A100 and L4), not proven. A yes says that a line is true. It does not say that the line answers the question, and the words around the lines are not checked.

## Licence

Apache License 2.0. The public model Qwen3-4B, which `make_model.py` fetches, has its own licence (also Apache 2.0).
