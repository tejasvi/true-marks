"""One word problem from end to end: load the file safely, ask, ask again for checked lines, and show them with the verdicts in the margin.

  python3 example.py FOLDER ["a question about whole numbers"] [--server http://localhost:8000]        --server: a vLLM server that was started with FOLDER and the add-on exact_sums; then no card is needed here"""
import argparse
import os
import sys

import checked_lines
import true_marks

QUESTION = "A theatre has 23 rows with 18 seats each. 57 seats are broken. For a show, every third seat that works is sold at 12 dollars. How many dollars does the show bring in?"

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder")
    ap.add_argument("question", nargs="?", default=QUESTION)
    ap.add_argument("--server")
    a = ap.parse_args()
    if not os.path.exists(os.path.join(a.folder, "config.json")):
        sys.exit("%s is not the folder of the model file: make_model.py makes it" % a.folder)
    if a.server:
        from transformers import AutoTokenizer
        tokenizer, write = AutoTokenizer.from_pretrained(a.folder), checked_lines.server(a.server, a.folder)
    else:
        model, tokenizer = true_marks.load(a.folder)
        write = checked_lines.here(model)
    print("The question:\n" + a.question + "\n\n(the model thinks about it first; this can take four minutes)", flush=True)
    try:
        r = checked_lines.solve(write, tokenizer, a.question)
    except (RuntimeError, ValueError) as e:
        sys.exit(str(e))
    print("\nThe model's own answer:\n" + r["own"] + "\n\nThe same as checked lines (proven: the line is true, if the given lines are):")
    checked_lines.show(r)
    if not r["ended"]:
        print("(the text reached its limit of tokens)")
