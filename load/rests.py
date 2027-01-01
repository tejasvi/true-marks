"""Does the last approved calculation of a text rest on numbers of the request alone?  Pure Python.

  python3 rests.py        runs the examples at the end of this file

in_request(text): the numbers that stand in a request: as digits, as number words (twenty five, three hundred), or in a word that says a number (half, twice, a dozen,
a pair, a third, both, ...).
known(text): general knowledge, a fixed list: numbers that belong to words of the request but do not stand in it (a week has 7 days, a dollar 100 cents, ...).
strange(marks, text): marks is the list of (line, answer) of a text.  The last approved calculation is followed back through the names it uses and through the
numbers written in it: a number is founded if it stands in the request, or if it is a result of an earlier approved calculation that is founded itself (a division with
remainder has two results, and the checker has checked both).  Returned are the numbers that are not founded (none: the approved lines prove the last result from
numbers of the request), or None if there is no approved calculation.
by_name=True: only names lead back to earlier lines; every number written in a line must stand in the request.
knowledge=True: numbers of general knowledge count as founded too.
own_number(text): the number that an answer in the model's own words ends with."""
import re

WORDS = dict(zip("one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty".split(), range(1, 21)))
WORDS.update(thirty=30, forty=40, fifty=50, sixty=60, seventy=70, eighty=80, ninety=90, hundred=100, thousand=1000, million=10 ** 6)
SAYS = [(r"\bhalf\b|\bhalves\b|\bhalved?\b|\btwice\b|\bdoubl\w*|\bpairs?\b|\bcouples?\b|\btwins?\b|\bboth\b|\bsecond\b", {2}), (r"\btripl\w*|\bthrice\b|\bthirds?\b|\btrio\b", {3}), (r"\bquarters?\b|\bquadrupl\w*|\bfourths?\b", {4}), (r"\bfifths?\b", {5}), (r"\bsixths?\b", {6}),
        (r"\bsevenths?\b", {7}), (r"\beighths?\b", {8}), (r"\bninths?\b", {9}), (r"\btenths?\b", {10}), (r"\bdozens?\b", {12}), (r"\bscores?\b", {20}), (r"\bonce\b|\ba\b|\ban\b|\beach\b|\bper\b|\bfirst\b|\bsingle\b|\bone\b", {1})]
KNOWN = [(r"\bseconds?\b|\bminutes?\b|\bhours?\b|\bhourly\b", {60, 24, 3600}), (r"\bdays?\b|\bdaily\b", {24, 7, 30, 365}), (r"\bweeks?\b|\bweekly\b|\bweekdays?\b|\bweekends?\b|\b(?:mon|tues|wednes|thurs|fri|satur|sun)days?\b", {7, 5, 2, 4, 52}),
         (r"\bmonths?\b|\bmonthly\b", {12, 30, 4}), (r"\byears?\b|\byearly\b|\bannual\w*|\bquarterly\b", {12, 52, 365, 4, 2}), (r"\bdecades?\b", {10}), (r"\bcentur\w*", {100}), (r"\bcents?\b|\bdollars?\b|\$|\bpercent\w*", {100}), (r"\bdimes?\b", {10}), (r"\bnickels?\b", {5}), (r"\bpenn(?:y|ies)\b", {1, 100}), (r"\bquarters?\b", {25, 4}),
         (r"\bfeet\b|\bfoot\b|\binch\w*", {12}), (r"\byards?\b", {3, 36}), (r"\bkilo\w*|\bkm\b|\bkgs?\b|\bgrams?\b|\bg\b|\bliters?\b|\blitres?\b|\btons?\b", {1000}), (r"\bmeters?\b|\bmetres?\b|\bcm\b", {100, 1000}), (r"\bpounds?\b|\bounces?\b", {16}), (r"\bgallons?\b|\bquarts?\b", {4, 2}), (r"\bpints?\b|\bcups?\b", {2, 16}),
         (r"\bsquare\b|\brectang\w*|\bperimeter\b", {4, 2}), (r"\btriang\w*", {3, 2}), (r"\bcircle\b|\bradius\b|\bdiameter\b", {2}), (r"\bbicycles?\b|\bbikes?\b", {2}), (r"\btricycles?\b", {3}), (r"\bcars?\b", {4}), (r"\bparents?\b|\bmother and father\b", {2})]


def in_request(text):
    low = text.lower()
    out = {int(n.replace(",", "")) for n in re.findall(r"\d[\d,]*", low) if n.replace(",", "")}
    words = re.findall(r"[a-z]+", low)
    for i, w in enumerate(words):
        if w in WORDS:
            out.add(WORDS[w])
            v, j = WORDS[w], i + 1                                       # twenty five, three hundred, two hundred fifty, ...
            while j < len(words) and (words[j] in WORDS or words[j] == "and"):
                if words[j] != "and":
                    n = WORDS[words[j]]
                    v = v * n if n >= 100 else v + n
                    out.add(v)
                j += 1
    for pattern, numbers in SAYS:
        if re.search(pattern, low):
            out |= numbers
    return out


def known(text):
    return set().union(*[numbers for pattern, numbers in KNOWN if re.search(pattern, text.lower())])


def strange(marks, text, by_name=False, knowledge=False):
    have = in_request(text) | (known(text) if knowledge else set())
    line_of, order, last = {}, [], None
    for line, answer in marks:
        if answer == "no" or " = " not in line:
            continue
        name, _, rest = line.partition(" = ")
        if answer == "yes" and " = " not in rest:                        # a comparison
            continue
        left, _, value = rest.rpartition(" = ")
        line_of.setdefault(name, (left.split() if answer == "yes" else [rest], {int(v) for v in value.split(", ")} if answer == "yes" else set(), len(order)))
        order.append(name)
        if answer == "yes":
            last = name
    if last is None:
        return None
    out, todo, seen = set(), [last], set()
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        parts, _, place = line_of[n]
        for p in parts:
            if p in line_of:
                todo.append(p)
            elif p.isdigit() and int(p) not in have:
                before = [m for m in order[:place] if int(p) in line_of[m][1]]
                if before and not by_name:
                    todo.append(before[-1])
                else:
                    out.add(int(p))
    return sorted(out)


def own_number(text):
    """The number that the model's own answer ends with: in the last \\boxed{}, else the last one behind the last word "answer", else the last one.  Signs and decimals count: -846 is not 846, and 5312.50 is not 5312."""
    text = (text or "").replace(",", "").replace("\u2212", "-")
    numbers = lambda t: re.findall(r"(?<![\w.)\]}])-\d+(?:\.\d+)?|\d+(?:\.\d+)?", t)
    box, at = re.findall(r"boxed\{([^{}]*)\}", text), text.lower().rfind("answer")
    m = (numbers(box[-1]) if box else []) or (numbers(text[at:]) if at >= 0 else []) or numbers(text)
    if not m:
        return None
    v = float(m[-1])
    return int(v) if v == int(v) else v


if __name__ == "__main__":
    q = "Mia has 3 times as many stamps as Tom, who has 146. She gives away half of hers."
    marks = [("a = 146", "given"), ("b = 3 * a = 428", "no"), ("b = 3 * a = 438", "yes"), ("x = 9", "given"), ("c = b / 2 = 219", "yes"), ("c < 300", "yes")]
    assert strange(marks, q) == [] and strange([("a = 5", "given")], q) is None
    assert strange(marks + [("d = x + c = 228", "yes")], q) == [9]
    numbers = [("a = 3 * 146 = 438", "yes"), ("b = 438 / 2 = 219", "yes")]
    assert strange(numbers, q) == [] and strange(numbers, q, by_name=True) == [438]
    assert strange([("b = 438 / 2 = 219", "yes")], q) == [438]
    assert [own_number(x) for x in ("so 5,312 each.\n**Final Answer:**  \n5312.50", "$\\boxed{-846}$", "Answer: 1,428 dollars.", "12 - 5 = 7", "It is 350.", "")] == [5312.5, -846, 1428, 7, 350, None]
    assert strange([("a = 146 // 3 = 48, 2", "yes"), ("b = 48 + 2 = 50", "yes")], q) == [] and strange([("a = 146 % 3 = 2, 48", "yes"), ("b = 48 * 3 = 144", "yes")], q) == []
    w = [("a = 7 * 5 = 35", "yes")]
    assert strange(w, "Ben works 5 hours a day. How many hours is that in a week?") == [7] and strange(w, "Ben works 5 hours a day. How many hours is that in a week?", knowledge=True) == []
    assert {3, 146, 2} <= in_request(q) and 438 not in in_request(q)
    assert {25, 300, 250, 1200} <= in_request("twenty five men, three hundred cows, two hundred and fifty hens, 1,200 eggs")
    print("rests: all cases right")
