"""Shows a text with checked lines so that nothing typed can pass for a verdict.

  python3 show.py ALPHABET.json TOKENIZER_DIR TEXT.json [--request "..."] [--html OUT.html]        TEXT.json: {"ids": [token numbers of the answer], "start": how many tokens stood in front of them}

Every row of the text begins behind a margin.  Only this program writes into the margin, and only for a verdict token that stands directly behind the mark; control
signs in the text are written out.  A verdict behind the first 4,096 tokens of the text, or among its first 32, is shown as "outside": the guarantee does not hold there.  Below the text: the last approved calculation with its whole expression, the names of the given lines put in, and every number in
it that does not stand in the request."""
import argparse
import html
import json

from checker import Alphabet
from rests import in_request

WORDS, LONGEST = {"yes": "proven", "no": "refused", "given": "given", "outside": "outside"}, 4096
FIRST = 32


def blocks(ids, a, text_of, start=0):
    """[(verdict or None, text)] in the order of the text; a line of its own for every mark with a verdict."""
    out, now, i = [], [], 0
    verdict = {a.YES: "yes", a.NO: "no", a.GIVEN: "given"}
    while i < len(ids):
        t = ids[i]
        if t == a.MARK and i + 1 < len(ids) and ids[i + 1] in verdict:
            k = len(now)
            while k and now[k - 1] not in a.breaks:
                k -= 1
            if now[:k]:
                out.append((None, text_of(now[:k])))
            out.append((verdict[ids[i + 1]] if FIRST <= start + i and start + i + 1 < LONGEST else "outside", text_of(now[k:])))
            now, i = [], i + 2
            continue
        if t not in verdict and t != a.MARK:                             # a verdict without a mark, or a mark without a verdict, means nothing and is not shown
            now.append(t)
        i += 1
    if now:
        out.append((None, text_of(now)))
    return out


def expression(lines):
    """The last approved calculation with its names replaced, as (text, value, numbers in it, names of given lines in it)."""
    tree, last = {}, None
    for verdict, line in lines:
        if verdict in ("yes", "given") and " = " in line:
            name, _, rest = line.partition(" = ")
            if verdict == "given":
                tree[name] = ([rest], rest)
            elif " = " in rest:
                left, _, value = rest.rpartition(" = ")
                tree[name] = (left.split(), value.split(",")[0])
                last = name
    if last is None:
        return None
    numbers = []

    def put(name, outer):
        parts, _ = tree[name]
        if len(parts) == 1:
            numbers.append(int(parts[0]))
            return parts[0]
        words = []
        for p in parts:
            if p in tree:
                words.append(put(p, parts[1]))
            else:
                words.append(p)
                if p.isdigit():
                    numbers.append(int(p))
        text = " ".join(words)
        return "(%s)" % text if outer else text
    return put(last, None), int(tree[last][1]), numbers


def rows(lines, request):
    """(margin, text) for every row."""
    clean = lambda s: "".join(c if c.isprintable() else {"\t": "    "}.get(c, "\\x%02x" % ord(c)) for c in s)
    out = []
    for verdict, text in lines:
        for j, row in enumerate(text.split("\n") if verdict is None else [text]):
            if row.strip() or verdict:
                out.append((WORDS[verdict] if verdict and j == 0 else "", clean(row)))
    if any(v == "outside" for v, _ in lines):
        out.append(("", "outside: among the first {} tokens of the text or behind the first {:,}; nothing is guaranteed there".format(FIRST, LONGEST)))
    e = expression([(v, t) for v, t in lines if v])
    if e:
        odd = sorted(set(e[2]) - in_request(request)) if request else []
        out.append(("last line", "%d = %s" % (e[1], e[0])))
        out.append(("", "true for the numbers written in it" + ("; not in the request: " + ", ".join(map(str, odd)) if odd else "; all of them stand in the request" if request else "")))
        out.append(("unchecked", "whether this line answers the question"))                # added after the attack: without it the row above reads like an all-clear
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("alphabet")
    ap.add_argument("tokenizer")
    ap.add_argument("text")
    ap.add_argument("--request", default="")
    ap.add_argument("--html")
    args = ap.parse_args()
    from transformers import AutoTokenizer
    tok, a = AutoTokenizer.from_pretrained(args.tokenizer), Alphabet(args.alphabet)
    text = json.load(open(args.text))
    if "start" not in text:
        ap.error('%s has no "start": how many tokens stood in front of the answer.  Without it nobody can say which marks stand behind the first 4,096 tokens, where the guarantee ends' % args.text)
    table = rows(blocks(text["ids"], a, lambda t: tok.decode([i for i in t if i < a.MARK], skip_special_tokens=True), text["start"]), args.request)
    if args.html:
        body = "".join('<tr class="%s"><td>%s</td><td>%s</td></tr>\n' % ({"proven": "yes", "refused": "no", "given": "given", "last line": "last", "unchecked": "no"}.get(m, "text"), html.escape(m), html.escape(t)) for m, t in table)
        style = "td{padding:2px 10px;font:14px monospace;vertical-align:top}td:first-child{width:5em;text-align:right;border-right:3px solid #888}.yes td:first-child{background:#1b7837;color:#fff}.no td:first-child{background:#b2182b;color:#fff}.given td:first-child{background:#ddd}.last td{border-top:1px solid #888}"
        open(args.html, "w").write('<!doctype html><meta charset="utf-8"><style>%s</style><table>%s</table>\n' % (style, body))
    for m, t in table:
        print("%10s | %s" % (m, t))


if __name__ == "__main__":
    main()
