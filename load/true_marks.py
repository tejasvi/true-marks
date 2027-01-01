"""Loads the model file so that its marks can be relied on, and refuses if they cannot.

    import true_marks
    model, tokenizer = true_marks.load("folder of the file")
    # checked_lines.py asks for checked lines and shows them; request() and verdicts() below are for programs of your own

The guarantee of this file ("a line with <|yes|> is true") needs ONE SETTING OF PYTORCH CHANGED FROM ITS DEFAULT: the partial sums of products of 16-bit numbers must not be rounded to 16 bits.  The file itself cannot
switch this off.  A second setting must stay at its default: no TF32 (torch.backends.cuda.matmul.allow_tf32 = False).  load() sees to both, and then runs a self-test: lines that were made to break the file, in one pass over each text and once token by token.  If a single verdict is wrong, load() raises NotReliable and gives
you no model.  Load the weights in another way, and you have to do both yourself.

Tested: NVIDIA A100 (40 GB) and L4, driver 580, PyTorch 2.9.1, transformers 5.27.1, attention "sdpa", one text at a time.  On another card or version load() warns you, and the self-test is all that you have.

  python3 true_marks.py FOLDER            only the self-test"""
import inspect
import json
import os
import sys
import time
import warnings

MARK, WORD, END, LONGEST, FIRST = 151669, {151670: "yes", 151671: "no", 151672: "given"}, 151645, 4096, 32
CARDS, TORCH, LIBRARY = ("A100", "L4"), "2.9.1", "5.27.1"
TEXT = 'You are a helpful assistant. Answer the questions of the user as well as you can. If you are asked for checked lines of arithmetic, follow the instructions that come with the request.'
PAGES = ('You are a careful assistant. You solve problems with whole numbers. In your answer, show every calculation with its result, one after the other, and give the final answer as a number at the end.',
         'You certify statements about whole numbers. You do not have to know whether a statement is true: you copy it as a line that a checker can check, and the checker decides.')
TEXTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "selftest.jsonl")


class NotReliable(RuntimeError):
    """The marks of this file cannot be relied on with this machine and these settings."""


def set_machine():
    """The settings under which the rules of the proof were tested."""
    import torch
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    torch.backends.cuda.matmul.allow_tf32 = False


def self_test(model, texts=TEXTS, say=lambda s: print(s, flush=True)):
    """Runs the stored texts; returns the number of marks.  Raises NotReliable at the first wrong verdict."""
    import torch
    if torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction:
        raise NotReliable("PyTorch may round partial sums to 16 bits (allow_bf16_reduced_precision_reduction is on).  Call true_marks.set_machine() before anything else.")
    if torch.backends.cuda.matmul.allow_tf32:
        raise NotReliable("PyTorch may compute 32-bit products with 11 bits (TF32 is on: allow_tf32, or set_float32_matmul_precision), and the rules of the proof were not tested with it.  Call true_marks.set_machine() before anything else.")
    begin = time.time()
    n = _run(model, texts)
    say("true_marks: self-test passed, %d marks in %.0f s" % (n, time.time() - begin))
    return n


def _run(model, texts):
    import torch
    n, right = 0, {w: i for i, w in WORD.items()}

    def check(z, want, how, text, place):
        """The right verdict has probability exactly 1 in 32-bit arithmetic at temperature 1, so every other token exactly 0."""
        p = torch.softmax(z.float(), -1)
        if int(z.argmax()) != right[want] or float(p[right[want]]) != 1.0 or int((p > 0).sum()) != 1:
            raise NotReliable("self-test, %s: text %d, mark at place %d: the verdict must be %s, and the most likely token is %s.  Do not rely on any mark of this file on this machine with these settings." % (
                how, text, place, want, WORD.get(int(z.argmax()), "another one")))
    with torch.no_grad():
        for k, t in enumerate(map(json.loads, open(texts))):
            ids = torch.tensor([t["ids"]], device=model.device)
            places = [p for p, _ in t["marks"]]
            h = model.model(input_ids=ids, use_cache=False).last_hidden_state[0, places]
            for z, (p, want) in zip(model.lm_head(h), t["marks"]):
                check(z, want, "one pass over the text", k, p)
                n += 1
            if t.get("steps"):
                marks, past = dict(map(tuple, t["marks"])), None
                name = "cache" if "cache" in inspect.signature(model.forward).parameters else "past_key_values"          # the library renamed it
                for p in range(ids.shape[1]):
                    r = model(input_ids=ids[:, p:p + 1], use_cache=True, **{name: past})
                    past = r[name] if name in r else r.past_key_values
                    if p in marks:
                        check(r.logits[0, -1], marks[p], "token by token", k, p)
                        n += 1
    return n


def load(folder, device="cuda", say=lambda s: print(s, flush=True)):
    """(model, tokenizer), or NotReliable."""
    if not os.path.exists(os.path.join(folder, "config.json")):
        raise FileNotFoundError("%s is not the folder of the model file; make_model.py makes it" % folder)
    set_machine()
    import torch
    import transformers
    from transformers import AutoModelForCausalLM, AutoTokenizer
    if not torch.cuda.is_available():
        raise NotReliable("No graphics card: the rules of the proof were tested on graphics cards only, and PyTorch's sampling on a processor can return a token of probability 0.")
    card = torch.cuda.get_device_name()
    if not any(c in card for c in CARDS) or not torch.__version__.startswith(TORCH) or transformers.__version__ != LIBRARY:
        warnings.warn("true_marks: %s with PyTorch %s and transformers %s is not among the tested machines (A100 or L4, %s, %s).  The self-test still runs, but the proof speaks about tested rules, and here nobody has tested them." % (
            card, torch.__version__, transformers.__version__, TORCH, LIBRARY))
    tokenizer = AutoTokenizer.from_pretrained(folder)
    model = AutoModelForCausalLM.from_pretrained(folder, dtype=torch.bfloat16, attn_implementation="sdpa").to(device).eval()
    self_test(model, say=say)
    return model, tokenizer


def request(tokenizer, messages, think=False):
    """The token numbers of a conversation, as the released template builds it (without tools).  The content of every message is cut with special tokens switched off: a user who types <|yes|> gets letters, not the token.
    Use this, and not apply_chat_template(tokenize=True), which would let a user write marks and verdicts.  An earlier answer of the model may be given as its own token numbers, {"role": "assistant", "ids": [...]}:
    then its marks and verdicts stay what they are.  Never put there what the model did not write."""
    if isinstance(messages, str) or not all(isinstance(m, dict) for m in messages):
        raise TypeError('messages is a list such as [{"role": "user", "content": "..."}]')
    messages = list(messages)
    if not messages or messages[-1]["role"] != "user" or any(m["role"] not in ("system", "user", "assistant") for m in messages):
        raise ValueError("a conversation has the roles system, user and assistant, and ends with the user")
    own = messages[0]["content"] if messages[0]["role"] == "system" else None
    if own is None or not own.startswith(PAGES):                            # the fixed text in front: 32 places before any mark
        messages = [dict(role="system", content=TEXT if own is None else TEXT + "\n\n" + own)] + messages[0 if own is None else 1:]
    template, plain = (lambda s: tokenizer.encode(s, add_special_tokens=False)), (lambda s: tokenizer.encode(s, add_special_tokens=False, split_special_tokens=True))
    ids = []
    for m in messages:
        if "ids" in m:
            ids += template("<|im_start|>assistant\n") + [i for i in m["ids"] if i != END] + template("<|im_end|>\n")
            continue
        content = m["content"].split("</think>")[-1].lstrip("\n") if m["role"] == "assistant" and "</think>" in m["content"] else m["content"]
        ids += template("<|im_start|>") + plain(m["role"] + "\n" + content) + template("<|im_end|>\n")
    ids += template("<|im_start|>assistant\n" + ("" if think else "<think>\n\n</think>\n\n"))
    if len(ids) > LONGEST - 60:
        warnings.warn("true_marks: this request has %d tokens.  The guarantee ends at %d, so no mark behind it counts" % (len(ids), LONGEST))
    return ids


def verdicts(ids, start=0):
    """[(place of the mark, verdict)] of the marks from place start on.  None: no verdict stands behind the mark.  A verdict counts only directly behind a mark, and only within the first 4,096 tokens and behind the
    first 32: elsewhere the theorem says nothing.  The line of a mark is what stands between the last line break and the mark; checked_lines.py gives the lines with their verdicts as text."""
    ids = ids.tolist() if hasattr(ids, "tolist") else list(ids)          # also the tensor that generate() gives
    ids = ids[0] if len(ids) == 1 and isinstance(ids[0], list) else ids
    return [(i, WORD.get(ids[i + 1]) if FIRST <= i and i + 1 < LONGEST else "outside") for i in range(max(start, 0), len(ids) - 1) if ids[i] == MARK]


if __name__ == "__main__":
    load(sys.argv[1])
