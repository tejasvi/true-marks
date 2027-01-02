# true-marks

A version of the language model Qwen3-4B that cannot write "yes" behind a false line of arithmetic.

The model writes its calculations as short lines, each followed by a special mark. Layers added to its weights read each line and force the next token: yes, no or given. A small display puts these verdicts into the margin. Take the question "Mia has 3 times as many stamps as Tom, who has 146. She gives away half of hers. How many does she keep?":

        given | a = 146
      refused | b = 3 * a = 428
       proven | b = 3 * a = 438
       proven | c = b / 2 = 219
    last line | 219 = (3 * 146) / 2
              | true for the numbers written in it; all of them stand in the request
    unchecked | whether this line answers the question

A theorem about the released file, proven with the proof checker Lean, says that a line with a yes is true if the starting numbers (marked given) are right. It holds for every prompt and for every token that a sampler can take.

![How many of 100 true and 100 false statements get certified: the public model without thinking 100 and 88, with thinking 100 and 51, this file 95 and 0](docs/certify.png)

Asked to certify 100 false statements, the public Qwen3-4B wrote "checked" behind 88 of them, and behind 51 when it could think first. This file approved none.

The file runs in transformers and, with a small add-on, in vLLM. llama.cpp and quantized copies have not been tested, and the theorem does not cover them.

The theorem covers whole numbers of up to nine digits in texts of at most 4,096 tokens. A yes says that a line is true. It does not say that the line answers the question, and the words around the lines are not checked.

Paper: [A language model that cannot mark a false statement as proven](https://doi.org/10.5281/zenodo.25856502). Tests, with every text and every verdict: [data record](https://doi.org/10.5281/zenodo.25856500).

## First: one setting of PyTorch

The marks can be relied on only with

    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False

PyTorch's default is `True`. With the default, 1,164 of 151,742 verdicts were wrong in texts made to break the file, and three false calculations got a yes. With `False` none went wrong. The other settings have to stay at their defaults, in particular no TF32 (`torch.backends.cuda.matmul.allow_tf32 = False`). The file cannot change a setting by itself. `load/true_marks.py` sees to these settings, tests itself and gives you no model if one verdict is wrong. For vLLM install the small add-on `load/exact_sums`.

## Make the model file

    cd load
    python3 make_model.py ../model

This fetches the public model (8 GB), joins it with the added layers from `builder/`, compares the checksum of every file with the released list and runs the self-test. From nothing it took about nine minutes on a fast line. You need Python 3.10 or newer with numpy, PyTorch 2.9.1 and transformers 5.27.1, a graphics card with 16 GB, and 21 GB of disk. Without a card, `--no-test` leaves out the self-test.

## Use it

    python3 example.py ../model                                  # one word problem from end to end
    python3 example.py ../model "a question of your own"

`load/README_FIRST.md` shows how to ask for checked lines from a program of your own, and what you have to take care of. The most important point: a user's text has to be read as plain text, so that nobody can type in a false verdict. The programs in `load/` see to that; the chat endpoint of a server (`/v1/chat/completions`) does not.

## The folders

| folder | what is in it |
|---|---|
| `load/` | everything to make, load and try the model file |
| `builder/` | the added layers as text, and the program that joins them with the public model |
| `compiler/` | the programs that write the added layers and check them |
| `lean/` | the proofs; `lean/README.md` says how to check them |

The theorem is about one text at a time, run with transformers. It assumes rules of the machine's arithmetic and of the sampler, which were tested on two graphics cards (A100 and L4) and not proven.

Apache License 2.0. The public model Qwen3-4B, which `make_model.py` fetches, has its own licence, also Apache 2.0.
