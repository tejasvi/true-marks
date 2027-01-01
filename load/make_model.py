"""Makes the model file: fetches the public Qwen3-4B, joins it with the added layers, checks every checksum, and runs the self-test.

  python3 make_model.py OUT [--public FOLDER] [--builder FOLDER] [--keep-public] [--no-test]

OUT: a folder that does not exist yet.  It needs 21 GB of disk while it runs, and 12 GB afterwards.  --public: the public model, if you have it already (revision below).  --builder: the folder with the added layers and the
program that joins them (default: ../builder).  --no-test: without the self-test, for a machine without a graphics card.  The file is written byte for byte as the released one: the manifest is compared at the end.
Python 3.10 or newer with numpy; for the self-test also PyTorch 2.9.1, transformers 5.27.1 and a graphics card with 16 GB (a text of 4,090 tokens took 12.4 GiB)."""
import argparse
import hashlib
import importlib.util
import os
import shutil
import socket
import subprocess
import sys
import time
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
REPOSITORY, REVISION = "Qwen/Qwen3-4B", "1cfa9a7208912126459214e8b04321603b3df60c"
PUBLIC = {
    "config.json": "8ba006f74fecfaaeb392872a60f4a480e7ec9860153d2e1b769ec81f9a147f8a",
    "generation_config.json": "2325da0f15bb848e018c5ae071b7943332e9f871d6b60e2ed22ca97d4cb993d2",
    "merges.txt": "8831e4f1a044471340f7c0a83d7bd71306a5b867e95fd870f74d0c5308a904d5",
    "model-00001-of-00003.safetensors": "328a91d3122359d5547f9d79521205bc0a46e1f79a792dfe650e99fc2d651223",
    "model-00002-of-00003.safetensors": "6cd087b316306a68c562436b5492edbcf6e16c6dba3a1308279caa5a58e21ca5",
    "model-00003-of-00003.safetensors": "e4bf436957184f4eeb86a80e9db394503f1f56446b2e6b7edeac5b81470f4ca1",
    "model.safetensors.index.json": "6dc0981b8829fead746441f68f38f24c5ca4a3a66351f652c26c6df0efc43ab2",
    "tokenizer.json": "aeb13307a71acd8fe81861d94ad54ab689df773318809eed3cbe794b4492dae4",
    "tokenizer_config.json": "d5d09f07b48c3086c508b30d1c9114bd1189145b74e982a265350c923acd8101",
    "vocab.json": "ca10d7e9fb3ed18575dd1e277a2579c16d108e32f27439684afa0e10b1440910"}
MARK_ROW = "8a1f96889d80fda0f6582d6b6298becea1e823b7acc943ead1e1b3fb7dca22ec"
FIRST, TENSORS, FINAL = ("7e361448bc11237ea5184c4d899e5e7fccf6c1ab4d0a804696f792801190aa2a", "f5a398f48a9a6335c808d849b420c01f5ff6652b437d84f99134fd2dbfe0dd6a",
                         "cab3097006be6e6528f3196a6c0a780b3be4ae8f79374a2deff894c190c9e204")          # sha256 of the manifest before the chat template, of the list of tensors, and of the final manifest


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 24), b""):
            h.update(block)
    return h.hexdigest()


def fetch(folder):
    by_hand = "fetch the public model yourself (%s, revision %s) and name its folder with --public" % (REPOSITORY, REVISION)
    if not all(os.path.exists(os.path.join(folder, x)) for x in PUBLIC):
        print("  fetching %s, revision %s, into %s (8 GB)" % (REPOSITORY, REVISION[:8], folder), flush=True)
    if not all(os.path.exists(os.path.join(folder, x)) for x in PUBLIC) and "https" not in urllib.request.getproxies():
        try:
            socket.create_connection(("huggingface.co", 443), timeout=10).close()
        except OSError as e:
            sys.exit("huggingface.co cannot be reached from here (%s): %s" % (e, by_hand))
    os.makedirs(folder, exist_ok=True)
    for name, want in PUBLIC.items():
        path, begin = os.path.join(folder, name), time.time()
        if not os.path.exists(path):
            address = "https://huggingface.co/%s/resolve/%s/%s" % (REPOSITORY, REVISION, name)
            try:
                with urllib.request.urlopen(urllib.request.Request(address, headers={"User-Agent": "python-requests/2"}), timeout=120) as r, open(path + ".part", "wb") as f:
                    shutil.copyfileobj(r, f, 1 << 22)
            except OSError as e:
                sys.exit("%s could not be fetched (%s).  Start again (complete files are kept), or %s" % (address, e, by_hand))
            os.rename(path + ".part", path)
        if sha(path) != want:
            sys.exit("%s is not the file of the revision %s; delete it and start again" % (path, REVISION))
        print("  %-34s %6.2f GB, right, %.0f s" % (name, os.path.getsize(path) / 1e9, time.time() - begin), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out")
    ap.add_argument("--public")
    ap.add_argument("--builder", default=os.path.join(HERE, "..", "builder"))
    ap.add_argument("--keep-public", action="store_true")
    ap.add_argument("--no-test", action="store_true")
    a = ap.parse_args()
    b, out, public, begin = os.path.abspath(a.builder), os.path.abspath(a.out), os.path.abspath(a.public or a.out.rstrip("/") + "_public"), time.time()
    work = out + "_unfinished"                                           # the file gets its name only when every checksum is right
    if os.path.exists(out):
        whole = os.path.exists(os.path.join(out, "MANIFEST.sha256")) and sha(os.path.join(out, "MANIFEST.sha256")) == FINAL
        sys.exit("%s exists already%s" % (out, ", and it is complete: python3 true_marks.py %s runs the self-test" % out if whole else ": choose another name, or delete it first"))
    if os.path.exists(work):
        sys.exit("%s is there: another run is still writing it, or a run has not come to its end.  In the second case delete it and start again (files of the public model that are complete are not fetched again)" % work)
    if a.public and not os.path.isdir(public):
        sys.exit("--public: there is no folder %s" % public)
    missing = [x for x in ("build_file.py", "set_template.py", "chat_template.jinja", "read_layer.json", "layers/layer15.json") if not os.path.exists(os.path.join(b, x))]
    if missing:
        sys.exit("%s is not the folder with the added layers: %s is missing.  It stands beside this one in the same archive; --builder names another place" % (b, missing[0]))
    absent = [m for m in ["numpy"] + ([] if a.no_test else ["torch", "transformers"]) if importlib.util.find_spec(m) is None]
    if absent:
        sys.exit("this Python has no %s: %s" % (" and no ".join(absent), "pip install numpy" if absent == ["numpy"] else "pip install torch==2.9.1 transformers==5.27.1 numpy, or --no-test, which needs only numpy"))
    if not a.no_test:
        import torch
        if not torch.cuda.is_available():
            sys.exit("PyTorch finds no graphics card here, and the self-test needs one: add --no-test, and run python3 true_marks.py FOLDER later on a machine that has one")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    need, free = 12.5 if a.public else 21, shutil.disk_usage(os.path.dirname(out)).free / 1e9
    if free < need:
        sys.exit("%.1f GB are free in %s, and %.1f GB are needed" % (free, os.path.dirname(out), need))
    clock = lambda what: print("%s (%.0f s since the start)" % (what, time.time() - begin), flush=True)
    clock("1. the public model")
    fetch(public)
    clock("2. joining it with the added layers")
    at = lambda *p: os.path.join(b, *p)
    layers = [at("layers", "layer%02d.json" % i) for i in (13, 14, 15) + tuple(range(1, 13))]          # the order of the first build: the list of inputs in the manifest keeps it

    def run(*c):
        if subprocess.run([sys.executable, "-I"] + list(c)).returncode:
            sys.exit("%s ended with an error (see above).  %s is not complete: delete it" % (os.path.basename(c[0]), work))
    run(at("build_file.py"), "--public", public, "--layers", *layers, "--read-layer", at("read_layer.json"), "--sparse-veto", at("sparse_veto_40.json"), "--reserved", at("reserved_columns.json"),
        "--verdict-rows", at("verdict_rows.json"), "--alphabet", at("alphabet.json"), "--mark-factor", "1.25", "--mark-row-sha256", MARK_ROW, "--out", work)
    clock("3. the chat template, and every checksum")
    run(at("set_template.py"), work, at("chat_template.jinja"), work, "--v1-manifest-sha256", FIRST, "--tensors-sha256", TENSORS)
    if sha(os.path.join(work, "MANIFEST.sha256")) != FINAL:
        sys.exit("the manifest is not the released one: do not use this file")
    for line in open(os.path.join(work, "MANIFEST.sha256")):
        if not line.startswith("#"):
            want, name = line.split()
            if sha(os.path.join(work, name)) != want:
                sys.exit("%s is not as the manifest says: do not use this file" % name)
    shutil.copyfile(os.path.join(HERE, "README_FIRST.md"), os.path.join(work, "README.md"))          # whoever gets only this folder must learn of the setting; the manifest does not list this page
    os.rename(work, out)
    print("  the file is the released one, byte for byte")
    if not a.public and not a.keep_public:
        shutil.rmtree(public)
    if a.no_test:
        return clock("done, WITHOUT the self-test: load the file with true_marks.py, which runs it")
    clock("4. the self-test")
    sys.path.insert(0, HERE)
    import true_marks
    true_marks.load(out)
    clock("done: %s can be used; load it with true_marks.load()" % out)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit("\nstopped.  If there is a folder OUT_unfinished, delete it before you start again")
