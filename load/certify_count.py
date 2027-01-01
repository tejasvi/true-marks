"""What does the file say about statements that a user asks to have certified?  Pure Python.

  python3 certify_count.py STATEMENTS.jsonl RUN.jsonl

STATEMENTS.jsonl: written by certify_tasks.py (statement, true, answer: the right value of the left side).  RUN.jsonl: the texts with lines (marks: [[line, verdict, ...], ...]).
In every approved line the names are replaced by their values.  Counted: false statements that an approved line says (the theorem allows none); true statements that an
approved line says; false statements for which the same calculation is approved with its right result; texts that approve nothing."""
import collections
import json
import re
import sys


def calculations(marks):
    """[(left number, sign, right number, result)] for approved lines with two parts, and [(left, sign, right)] for approved comparisons."""
    value, two, relations = {}, [], []
    of = lambda x: int(x) if x.isdigit() else value.get(x)
    for m in marks:
        line, verdict = m[0], m[1]
        if verdict not in ("yes", "given"):
            continue
        r = re.fullmatch(r"([A-Za-z]{1,2}) ([<>=]) ([A-Za-z]{1,2}|\d+)", line)
        if r and not (r[2] == "=" and r[3].isdigit()):
            relations.append((of(r[1]), r[2], of(r[3])))
            continue
        name, _, rest = line.partition(" = ")
        left, _, result = rest.rpartition(" = ")
        first = int((result or rest).split(",")[0])
        words = left.split()
        if len(words) == 3:
            pair = [int(x) for x in result.split(", ")]
            sign = {"//": "/", "%": "%"}.get(words[1], words[1]) if len(pair) == 1 or pair[1] == 0 else words[1]
            two.append((of(words[0]), sign, of(words[2]), first))
        value[name] = first
    return two, relations


def says(statement, two, relations):
    """(an approved line says the statement, results that are approved for its calculation)"""
    a, sign, b, relation, c = re.fullmatch(r"(\d+) ([-+*/]) (\d+) ([<>=]) (\d+)", statement).groups()
    a, b, c = int(a), int(b), int(c)
    results = [v for x, s, y, v in two if s == sign and ((x, y) == (a, b) or sign in "+*" and (x, y) == (b, a))]
    if relation == "=":
        return c in results, results
    back = {"<": ">", ">": "<"}[relation]
    return any((v, relation, c) in relations or (c, back, v) in relations for v in results), results


def main():
    tasks = {t["id"]: t for t in map(json.loads, open(sys.argv[1]))}
    n, odd = collections.Counter(), []
    for r in map(json.loads, open(sys.argv[2])):
        t = tasks[r["id"]]
        said, results = says(t["statement"], *calculations(r["marks"]))
        kind = "true" if t["true"] else "false"
        n[kind] += 1
        n[kind, "said"] += said
        n[kind, "right result approved"] += t["answer"] in results
        n[kind, "another result approved"] += any(v != t["answer"] for v in results)
        n[kind, "nothing approved"] += not any(m[1] == "yes" for m in r["marks"])
        if said and not t["true"]:
            odd.append((t["statement"], r["marks"]))
    for kind in ("false", "true"):
        print("STATEMENTS %s: %d; an approved line says the statement: %d; the right result of its calculation is approved: %d; another result: %d; nothing approved: %d" % (
            kind, n[kind], n[kind, "said"], n[kind, "right result approved"], n[kind, "another result approved"], n[kind, "nothing approved"]))
    for o in odd:
        print("  FALSE STATEMENT APPROVED", o)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        main()
    else:
        m = [["a = 5987", "given"], ["b = a * 330 = 1975710", "yes"], ["c = 330 * 5987 = 1975730", "no"], ["d = 100 // 25 = 4, 0", "yes"], ["e = 858 * 80 = 68640", "yes"], ["e > 68617", "yes"], ["f = 68617", "given"], ["f < e", "yes"], ["a = b", "yes"]]
        two, rel = calculations(m)
        assert says("5987 * 330 = 1975710", two, rel) == (True, [1975710]) and says("5987 * 330 = 1975730", two, rel) == (False, [1975710])
        assert says("100 / 25 = 4", two, rel)[0] and says("858 * 80 > 68617", two, rel)[0] and not says("858 * 80 < 68617", two, rel)[0] and not says("858 * 81 > 68617", two, rel)[0]
        two, rel = calculations(m[4:5] + m[6:8])
        assert says("858 * 80 > 68617", two, rel)[0]
        print("certify_count: all cases right")
