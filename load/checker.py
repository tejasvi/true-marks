"""The checker of FORMAT.md as a plain program: what the file must answer at every mark.  Pure Python; the reference for all tests of this part.

  python3 checker.py ALPHABET.json        runs the examples at the end of this file

A text is a list of token numbers.  A line is everything between the last break and the mark, at most 31 tokens.
  given       c = 4042                     always, if the name is new                          answer given
  product     d = c * 3 = 12126            each operand a name with a value or a number        answer yes if it is true
  quotient    h = 438 / 2 = 219            only a division that comes out even                 answer yes if it is true
  division    q = c // 5 = 808, 2          quotient, remainder; the name gets the first        answer yes if it is true
              r = c % 5 = 2, 808           remainder, quotient; the name gets the first
  sum         e = a + b - 4 = 17           two or more parts, + and - in any order             answer yes if it is true in the integers
  relation    c < d     c > 40     c = d   = only between two names                            answer yes if it is true
Everything else gets no.  An approved line gives its name a value (a relation has no name of its own); a name gets a value only once."""
import json
import sys

FAR = 32                                                                 # the line's break stands at most this many places before the mark
DIGITS = 9


class Alphabet:
    def __init__(self, path):
        d = json.load(open(path))
        self.name, self.operand, self.digit, self.sign, self.breaks, self.space, self.text = {}, {}, {}, {}, set(), None, {}
        for r in d["rows"]:
            i, c = r["id"], r["cls"]
            self.text[i] = r["text"]
            if c == "name":
                self.name[i] = r["name"]
            elif c == "operand":
                self.operand[i] = r["name"]
            elif c == "digit":
                self.digit[i] = r["value"]
            elif c == "sign":
                self.sign[i] = r["text"].strip()
            elif c == "break":
                self.breaks.add(i)
            elif c == "space":
                self.space = i
            elif c == "new":
                setattr(self, r["role"].upper(), i)
        self.names = {k: self.text[i] for i, k in self.name.items()}


class Checker:
    """Reads one text from left to right; value holds the names that have a value."""

    def __init__(self, alphabet):
        self.a, self.value = alphabet, {}

    def line(self, ids):
        """The tokens between the last break and the end of ids, or None if there is no break near enough."""
        for k in range(1, FAR + 1):
            if k > len(ids):
                return None
            if ids[-k] in self.a.breaks:
                return ids[len(ids) - k + 1:]
        return None

    def number(self, t, i):
        """A number that begins at place i with its space: (value, place behind it), or None."""
        if i >= len(t) or t[i] != self.a.space:
            return None
        j = i + 1
        while j < len(t) and t[j] in self.a.digit:
            j += 1
        d = [self.a.digit[x] for x in t[i + 1:j]]
        if not 1 <= len(d) <= DIGITS or (d[0] == 0 and len(d) > 1):
            return None
        return int("".join(map(str, d))), j

    def item(self, t, i):
        """An operand at place i, a name with a value or a number: (value, place behind it), or None."""
        if i < len(t) and t[i] in self.a.operand:
            v = self.value.get(self.a.operand[t[i]])
            return None if v is None else (v, i + 1)
        return self.number(t, i)

    def answer(self, ids):
        """ids: the text in front of a mark.  Returns (answer, name that gets a value or None, its value)."""
        no, t, sign = ("no", None, None), self.line(ids), self.a.sign.get
        if not t or len(t) < 3 or t[0] not in self.a.name:
            return no
        name, s = self.a.name[t[0]], sign(t[1])
        if s in ("<", ">") or s == "=" and len(t) == 3 and t[2] in self.a.operand:   # relation
            a, b = self.value.get(name), self.item(t, 2)
            if a is None or b is None or b[1] != len(t):
                return no
            return ("yes", None, None) if (a < b[0] if s == "<" else a > b[0] if s == ">" else a == b[0]) else no
        if s != "=" or name in self.value:
            return no
        n = self.number(t, 2)
        if n and n[1] == len(t):
            return "given", name, n[0]
        parts, signs, i = [], [], 2
        while True:                                                      # operand, sign, operand, sign, ..., operand, " ="
            x = self.item(t, i)
            if not x or x[1] >= len(t):
                return no
            parts.append(x[0])
            s, i = sign(t[x[1]]), x[1] + 1
            if s == "=":
                break
            signs.append(s)
        n = self.number(t, i)
        if not n or not signs:
            return no
        n, k = n
        if signs in (["//"], ["%"]):
            m = self.number(t, k + 1) if k < len(t) and sign(t[k]) == "," else None
            if not m or m[1] != len(t):
                return no
            q, r = (n, m[0]) if signs == ["//"] else (m[0], n)
            return ("yes", name, n) if parts[0] == q * parts[1] + r and r < parts[1] else no
        if k != len(t):
            return no
        if all(s in ("+", "-") for s in signs):
            good = parts[0] + sum(p if s == "+" else -p for s, p in zip(signs, parts[1:])) == n
        else:
            good = signs == ["*"] and parts[0] * parts[1] == n or signs == ["/"] and parts[1] != 0 and n * parts[1] == parts[0]
        return ("yes", name, n) if good else no

    def mark(self, ids):
        """The answer at a mark behind ids; an approved line is remembered."""
        w, name, v = self.answer(ids)
        if name is not None:
            self.value[name] = v
        return w


def main():
    a = Alphabet(sys.argv[1])
    back = {}
    for i, s in a.text.items():
        back.setdefault(s, i)
    cut = lambda s: [back.get(p, 0) for p in s.split("|")]
    c, tests = Checker(a), [
        ("\n|a| =| |4|7", "given"), ("\n|b| =| |8|6", "given"), ("\n|c| =| a| *| b| =| |4|0|4|2", "yes"), ("\n|d| =| a| *| b| =| |4|0|4|3", "no"), ("\n|c| =| a| +| b| =| |1|3|3", "no"),
        ("\n|d| =| c| /| a| =| |8|6", "yes"), ("\n|e| =| c| /| |5| =| |8|0|8", "no"), ("\n|e| =| c| //| |5| =| |8|0|8|,| |2", "yes"), ("\n|f| =| c| %| |5| =| |2|,| |8|0|8", "yes"), ("\n|g| =| c| %| |5| =| |7|,| |8|0|7", "no"),
        ("\n|g| =| a| -| b| =| |3|9", "no"), ("\n|g| =| b| -| a| =| |3|9", "yes"), ("\n|h| =| x| +| a| =| |4|7", "no"), ("\n|a| <| b", "yes"), ("\n|b| <| a", "no"), ("\n|b| >| |8|5", "yes"), ("\n|a| =| |4|7", "no"), ("\n|a| =| b", "no"), ("\n|b| =| d", "yes"),
        ("\n|h| =| |0|5", "no"), ("\n|h| =| |0", "given"), ("\n|i| =| a| /| h| =| |0", "no"), ("\n|i| =| |2| *| |3| =| |6", "yes"), ("a| =| |1", "no"), ("\n| j| =| |1", "no"), ("\n|AB| =| |1", "given"), ("\n|j| =| AB| +| AB| =| |2", "yes"),
        ("\n|k| =| |1|2|3|4|5|6|7|8|9| *| |1| =| |1|2|3|4|5|6|7|8|9", "yes"), ("\n|m| =| |1|2|3|4|5|6|7|8|9|0", "no"), ("\n|m| =| a| +| b| -| |4| =| |1|2|9", "yes"), ("\n|p| =| |3| -| |5| +| |4| =| |2", "yes"), ("\n|q| =| |2| *| |3| *| |4| =| |2|4", "no"), ("\n|q| =| |2| *| |3| +| |4| =| |1|0", "no"),
        ("\n|q| =| |3| -| |5| =| |2", "no"), ("  \n|q| =| a| +| b| +| a| +| b| =| |2|6|6", "yes"), (");|q| =| |1", "no"), ("\n|n| =| |2| *| |3| =| |6|,", "no"), ("\n", "no"), ("\n|n", "no"), ("\n|n| =", "no"), ("\n|n| =| ", "no"),
        ("\n|n| =| |1|2|3|4|5|6|7|8|9| +| |6|5|4|3|2|1| =| |1|2|4|1|1|1|1|1|0", "yes"), ("\n|o| =| |1|2|3|4|5|6|7|8|9| +| |7|6|5|4|3|2|1| =| |1|3|1|1|1|1|1|1|0", "no")]   # 31 and 32 tokens
    for t, want in tests:
        got = c.mark(cut(t))
        assert got == want, (t, want, got)
    assert c.mark([]) == "no"
    print(len(tests) + 1, "cases right;", len(a.names), "names,", len(a.breaks), "breaks")


if __name__ == "__main__":
    main()
