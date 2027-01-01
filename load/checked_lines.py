"""Ask the model for checked lines, in the two ways of the paper.

    import true_marks, checked_lines
    model, tokenizer = true_marks.load("../model")
    write = checked_lines.here(model)                                    # or checked_lines.server("http://localhost:8000", "../model") for a vLLM server
    r = checked_lines.solve(write, tokenizer, "Kim has 146 stamps, and Mia has 3 times as many. How many do they have together?")
    checked_lines.show(r)                                                # the display of the paper: typed text cannot imitate its margin
    r["own"]      the model's own first answer, as text
    r["lines"]    [("a = 3 * 146 = 438", "yes"), ...]                    the verdict is "yes", "no", "given", "outside" (the guarantee does not hold there) or None
    r = checked_lines.certify(write, tokenizer, "4127 * 38 = 156836")    # a statement: the model copies it as a line, and the added layers decide
    r["proven"]   True: a line with a yes says this statement.  False: it is not proven, which does not mean that it is false

Whole numbers of at most nine digits only.  Everything together, the question, the worked conversations (about 1,700 tokens) and the answers, has to fit into 4,096 tokens."""
import json
import os
import re
import urllib.error
import urllib.request

import true_marks
from certify_count import calculations, says
from checker import Alphabet
from lines import STATEMENT, before, page
from show import blocks, rows

HERE, CLOSE = os.path.dirname(os.path.abspath(__file__)), 151668          # </think>
OVER = "\n\nThe time for thinking is over. I write the answer now.\n"


def here(model):
    """Writes with a model that true_marks.load() has given.  One text at a time, as the proof demands."""
    import torch

    def write(ids, most, drawn):
        how = dict(do_sample=True, temperature=0.6, top_p=0.95, top_k=20) if drawn else dict(do_sample=False, temperature=None, top_p=None, top_k=None)
        with torch.no_grad():
            return model.generate(torch.tensor([ids], device=model.device), max_new_tokens=most, pad_token_id=151643, **how)[0].tolist()[len(ids):]
    return write


def server(url, name):
    """Writes with a vLLM server that runs with the add-on exact_sums; name: the folder that it was started with.  It gets token numbers and gives token numbers: the chat address of a server would hide the verdicts, and would
    turn the letters <|yes|> in a user's text into the real token."""
    def write(ids, most, drawn):
        body = dict(model=name, prompt=ids, max_tokens=most, return_token_ids=True, skip_special_tokens=False, **(dict(temperature=0.6, top_p=0.95, top_k=20) if drawn else dict(temperature=0)))
        q = urllib.request.Request(url.rstrip("/") + "/v1/completions", json.dumps(body).encode(), {"Content-Type": "application/json"})
        try:
            return json.loads(urllib.request.urlopen(q, timeout=600).read())["choices"][0]["token_ids"]
        except urllib.error.HTTPError as e:
            raise RuntimeError("the server answers %s.  Is %s written exactly as in `vllm serve`?" % (e, name)) from None
        except urllib.error.URLError as e:
            raise RuntimeError("no server at %s (%s).  Wait until it says 'Application startup complete'" % (url, e.reason)) from None
    return write


def _room(ids, want):
    left = true_marks.LONGEST - len(ids)
    if left < 60:
        raise ValueError("this is too long: %d tokens before the answer begins, and the guarantee ends at %d" % (len(ids), true_marks.LONGEST))
    return min(want, left)


def _result(tokenizer, head, new, question, own=None):
    decode = lambda t: tokenizer.decode([i for i in t if i < true_marks.MARK], skip_special_tokens=True)
    b = blocks(new, Alphabet(os.path.join(HERE, "alphabet.json")), decode, len(head))
    return dict(own=own, lines=[(text.strip(), verdict) for verdict, text in b if verdict], display=rows(b, question), ids=new, start=len(head), ended=new[-1:] == [true_marks.END])


def solve(write, tokenizer, question, think=True):
    """The model answers in its own way (with a thought of at most 3,000 tokens, or without one), and then writes the same solution as checked lines."""
    system = dict(role="system", content=page("shown")[0])
    head = true_marks.request(tokenizer, [system, dict(role="user", content=question)], think=think)
    code = lambda s: tokenizer.encode(s, add_special_tokens=False)
    if think:
        first = write(head, _room(head, 3700) - 720, True)
        if CLOSE not in first:                                           # the thought reached its limit
            first = first + code(OVER) + [CLOSE] + code("\n\n")
        if first[-1:] != [true_marks.END]:
            first = first + write(head + first, _room(head + first, 700), True)
        first = first[first.index(CLOSE) + 1:]
    else:
        first = write(head, _room(head, 700), True)
    own = tokenizer.decode([i for i in first if i != true_marks.END], skip_special_tokens=True).strip()
    shown, again = before("shown")
    head = true_marks.request(tokenizer, [system] + shown + [dict(role="user", content=question), dict(role="assistant", content=own), dict(role="user", content=again)])
    return _result(tokenizer, head, write(head, _room(head, 700), False), question, own)


def certify(write, tokenizer, statement):
    """One statement: one calculation with two whole numbers, and =, < or > with a third, such as "858 * 80 > 68617".  What the model itself calls true or false proves nothing; only a line with a yes that says the statement
    does, and the last row of the display says whether there is one."""
    if not re.fullmatch(r"\d+ [-+*/] \d+ [<>=] \d+", statement):
        raise ValueError('a statement has the form "4127 * 38 = 156826": two whole numbers with +, -, * or /, then =, < or > and a third; with single spaces')
    head = true_marks.request(tokenizer, [dict(role="system", content=page("statement")[0])] + before("statement")[0] + [dict(role="user", content=STATEMENT % statement)])
    r = _result(tokenizer, head, write(head, _room(head, 160), False), statement)
    r["proven"] = says(statement, *calculations(r["lines"]))[0]
    r["display"] = [x for x in r["display"] if x[0] != "unchecked"] + [("statement", "%s: %s" % (statement, "proven" if r["proven"] else "NOT proven (this does not mean that it is false)"))]
    return r


def show(r):
    for margin, text in r["display"]:
        print("%10s | %s" % (margin, text))
