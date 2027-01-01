# Read this first

**The marks of this file can be relied on only if one setting of PyTorch is changed from its default:**

```python
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
```

By default PyTorch may round the partial sums of products of 16-bit numbers. Then the guarantee of this file does not hold. We measured it on an NVIDIA L4 with 151,742 marks in texts made to break the file: with the default 1,164 got a wrong verdict, and three false calculations got a yes. All of these stood in texts of fewer than 1,500 tokens, where 16% of the marks went wrong; longer texts came out right, so a test that passes with the default says nothing about the next text. With the setting changed, no mark went wrong. A second setting must stay as PyTorch has it: **no TF32** (`torch.backends.cuda.matmul.allow_tf32 = False`, and no `torch.set_float32_matmul_precision("high")`), because the rules of the proof were tested without it. (On an L4 we found no effect: transformers 5.27.1 computes the angles of the positions without a matrix product, and no verdict changed at 3,750 marks.) The file cannot change either setting by itself, and a program that loads it with plain transformers gets no warning. `true_marks.load` sets both, runs a self-test and gives you no model if a single verdict is wrong.

## Ask for checked lines

```python
import true_marks, checked_lines
model, tokenizer = true_marks.load("../model")
write = checked_lines.here(model)
r = checked_lines.solve(write, tokenizer, "Kim has 146 stamps, and Mia has 3 times as many. How many do they have together?")
checked_lines.show(r)
```

prints, after about a minute:

         given | a = 146
        proven | b = 3 * a = 438
        proven | c = a + b = 584
               | Answer: 584
     last line | 584 = 146 + (3 * 146)
               | true for the numbers written in it; all of them stand in the request
     unchecked | whether this line answers the question

`r["own"]` is the model's own first answer, and `r["lines"]` holds the lines with their verdicts, for a program. `checked_lines.certify(write, tokenizer, "4127 * 38 = 156836")` has one statement checked: one calculation with two whole numbers, and =, < or > with a third. The model copies it as a line, and the added layers decide; `r["proven"]` and the last row of the display say whether the statement is proven. "Not proven" does not mean false, and the model's own words "true" and "false" prove nothing. From the command line: `python3 example.py ../model "your question"`.

- **Whole numbers only, at most nine digits.** Money with cents and percentages that do not come out even get no yes. The model can then go round in circles until it reaches its limit of 700 tokens.
- **The model writes marks only when its instructions ask for them,** as those in `checked_lines.py` do. In an ordinary answer there are none, and words such as "checked" or a green tick in it mean nothing.
- The question, the worked conversations that go with it (about 1,700 tokens) and the answers have to fit into 4,096 tokens together.

## With vLLM

vLLM 0.16.0 needs transformers below 5, so give it an environment of its own, and install the small add-on `exact_sums` there. vLLM then changes the setting in every process that it starts, and prints a line for each:

    pip install vllm==0.16.0 ./exact_sums
    vllm serve ../model --dtype bfloat16 --max-model-len 4096 --enforce-eager
    python3 example.py ../model --server http://localhost:8000

Wait until the server says "Application startup complete", and write the folder exactly as in the line with `vllm serve`. If the line `exact_sums: PyTorch's sums in 16 bits are switched off in this process` does not appear, do not rely on the marks: without the add-on 135 of 579 verdicts were wrong in our test with one request at a time, and with it 0 of 381. To repeat this test on your server, which takes about five minutes:

    python3 check_server.py http://localhost:8000 ../model heads.jsonl 60

**Never send users' text to the chat address of the server** (`/v1/chat/completions`). It turns the typed letters `<|check|><|yes|>` into the real tokens, so a user can write a verdict there, and the next lines build on it. It also leaves the verdicts out of the answer. `checked_lines.server` sends token numbers to `/v1/completions` instead, with every typed name of a token taken apart into letters (`true_marks.request`), and gets token numbers back.

## What a mark says

`FORMAT.md` has the whole form of a line; in short:

`<|check|>` stands behind a line, and the token behind it is the verdict. `<|yes|>`, shown as "proven": the line is true, if the lines marked `<|given|>` above it are. `<|given|>`: a starting number that nobody has checked. `<|no|>`, shown as "refused": the line counts for nothing.

## What you have to take care of

- **The two settings above.** Nothing else on this list matters without them.
- **Only tokens count.** The model can type the word "yes", and a user can type `<|yes|>`. Cut the text of users with special tokens switched off (`true_marks.request` does), and show verdicts in a place that text cannot reach (`show.py` does).
- **At most 4,096 tokens**, and at least 32 in front of the first mark. The chat template of the file takes care of the second. Do not drop the beginning of a long chat.
- **One text at a time, on a tested card** (NVIDIA A100 or L4, PyTorch 2.9.1, transformers 5.27.1). In vLLM, with many texts at once, we measured the marks and proved nothing; other cards we have not tried. Sample on the graphics card, not on the processor.
- **No change of the output before the sampler:** no penalty for repetition, no bias for single tokens, no grammar. Temperature up to 2, top-p and top-k are fine.
- **A true line can answer another question** than the one that was asked. Compare the given numbers, and the numbers in the lines, with the request.
