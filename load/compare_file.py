"""Is a model file of unknown origin the released one?  Compares it tensor by tensor with the public model and with the released file.

  python3 compare_file.py UNKNOWN_DIR PUBLIC_DIR [RELEASED_DIR]

A compiler that puts a check into a model can also hide something else there.  So every tensor of the unknown file is named: equal to the public model's (an original
layer may have moved up by the number of added layers), equal to the released file's, or different; for the two tables, which rows differ.  Nothing is trusted but
the bytes: names, shapes, number types and values are compared.  Files that are not tensors (template, tokenizer, settings) are compared by checksum."""
import hashlib
import json
import os
import re
import sys

import torch
from safetensors import safe_open


def tensors(path):
    """name -> function that reads the tensor."""
    out = {}
    for f in sorted(os.listdir(path)):
        if f.endswith(".safetensors"):
            full = os.path.join(path, f)
            with safe_open(full, "pt") as s:
                for k in s.keys():
                    assert k not in out or f.startswith("no_table"), "the tensor %s stands in two files" % k
                    out[k] = full
    index = os.path.join(path, "model.safetensors.index.json")
    if os.path.exists(index):                                            # only what the index names is loaded by the library
        named = json.load(open(index))["weight_map"]
        out = {k: os.path.join(path, v) for k, v in named.items()}
    return out


def get(table, name):
    with safe_open(table[name], "pt") as s:
        return s.get_tensor(name)


def same(a, b):
    return a.dtype == b.dtype and a.shape == b.shape and torch.equal(a.view(torch.uint8) if a.dtype == torch.bfloat16 else a, b.view(torch.uint8) if b.dtype == torch.bfloat16 else b)


def main():
    unknown, public = sys.argv[1:3]
    released = sys.argv[3] if len(sys.argv) > 3 else None
    u, p, r = tensors(unknown), tensors(public), tensors(released) if released else {}
    layers = lambda t: 1 + max(int(m[1]) for m in (re.match(r"model\.layers\.(\d+)\.", k) for k in t) if m)
    shift, count, odd = layers(u) - layers(p), {}, []
    for k in sorted(u):
        m = re.match(r"model\.layers\.(\d+)\.(.*)", k)
        origin = "model.layers.%d.%s" % (int(m[1]) - shift, m[2]) if m else k
        a, said = get(u, k), "DIFFERENT"
        if origin in p and same(a, get(p, origin)):
            said = "public"
        elif k == "lm_head.weight" and k not in p and same(a, get(p, "model.embed_tokens.weight")):
            said = "public (the input table)"
        elif k in r and same(a, get(r, k)):
            said = "released"
        elif k in ("lm_head.weight", "model.embed_tokens.weight"):
            b = get(p, k if k in p else "model.embed_tokens.weight")
            if a.shape == b.shape and a.dtype == b.dtype:
                rows = (a.view(torch.uint8).view(len(a), -1) != b.view(torch.uint8).view(len(b), -1)).any(1).nonzero()[:, 0].tolist()
                said = "public but for the rows %s" % (rows if len(rows) < 40 else "%d rows, %d to %d" % (len(rows), rows[0], rows[-1]))
        count[said] = count.get(said, 0) + 1
        if not said.startswith(("public", "released")) or "rows" in said:
            odd.append("%-60s %s" % (k, said))
    print("layers: unknown %d, public %d; tensors: %s" % (layers(u), layers(p), count))
    print("\n".join(odd) if odd else "every tensor is one of the public or the released file")
    new = sum(bool(re.match(r"model\.layers\.(\d+)\.", x)) and int(re.match(r"model\.layers\.(\d+)\.", x)[1]) < shift for x in odd)
    if new and not released:
        print("%d of these tensors belong to the %d added layers, which the public model does not have; to check them too, give the released file as the third folder" % (new, shift))
    for name in sorted(set(os.listdir(unknown))):
        if name.endswith((".json", ".txt", ".jinja", ".py")):
            s = [hashlib.sha256(open(os.path.join(d, name), "rb").read()).hexdigest() if d and os.path.exists(os.path.join(d, name)) else None for d in (unknown, public, released)]
            print("%-32s %s" % (name, "as the public one" if s[0] == s[1] else "as the released one" if released and s[0] == s[2] else "NEW: look at it"))
    missing = sorted(set(p) - {re.sub(r"layers\.(\d+)\.", lambda m: "layers.%d." % (int(m[1]) - shift), k) for k in u})
    print("missing public tensors:", missing or "none")


if __name__ == "__main__":
    main()
