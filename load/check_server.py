"""Asks a running vLLM server for checked lines, one request at a time, and compares every verdict with the checker program.  It needs no graphics card.

  python3 check_server.py URL MODEL_NAME heads.jsonl [N]        heads.jsonl: 60 requests as token numbers ({"head": [...]}); MODEL_NAME: the folder that the server was started with

Start the server with the add-on installed (pip install ./exact_sums):  vllm serve FOLDER --dtype bfloat16 --max-model-len 4096 --enforce-eager"""
import collections
import json
import os
import sys
import time
import urllib.error
import urllib.request

from checker import Alphabet, Checker

MARK, WORD = 151669, {151670: "yes", 151671: "no", 151672: "given"}

if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    url, name, n = sys.argv[1].rstrip("/"), sys.argv[2], int(sys.argv[4]) if len(sys.argv) > 4 else 20
    a, k, begin = Alphabet(os.path.join(os.path.dirname(os.path.abspath(__file__)), "alphabet.json")), collections.Counter(), time.time()
    for j, r in enumerate([json.loads(line) for line in open(sys.argv[3])][:n]):
        if j % 10 == 0:
            print("request %d of %d, %d marks so far, %d wrong" % (j + 1, n, k["marks"], k["wrong"]), flush=True)
        body = dict(model=name, prompt=r["head"], max_tokens=300, temperature=0, return_token_ids=True, skip_special_tokens=False)
        q = urllib.request.Request(url + "/v1/completions", json.dumps(body).encode(), {"Content-Type": "application/json"})
        try:
            ids = json.loads(urllib.request.urlopen(q, timeout=300).read())["choices"][0]["token_ids"]
        except urllib.error.HTTPError as e:
            sys.exit("the server answers %s.  Is %s written exactly as in `vllm serve`?" % (e, name))
        except urllib.error.URLError as e:
            sys.exit("no server at %s (%s).  Wait until it says 'Application startup complete'" % (url, e.reason))
        text, c = r["head"] + ids, Checker(a)
        for i in range(len(r["head"]), len(text) - 1):
            if text[i] == MARK:
                want, got = c.mark(text[:i]), WORD.get(text[i + 1], "no verdict")
                k["marks"] += 1
                k["wrong"] += want != got
                k[want + " -> " + got] += 1
    print("SERVER", dict(k), "%.0f s" % (time.time() - begin))
    sys.exit(k["wrong"] > 0)
