"""Does the self-test find what it must find?

  python3 try_selftest.py FOLDER        first load() as it is; then the same texts with PyTorch's default sums for 16-bit products, which must fail on an L4; then with TF32, with which the rules of the proof were not tested (on an L4 no verdict changes)"""
import sys

import torch

import true_marks as T

model, tok = T.load(sys.argv[1])
m = torch.backends.cuda.matmul
for name, setting, value in (("the default sums for 16-bit products", "allow_bf16_reduced_precision_reduction", True), ("TF32", "allow_tf32", True)):
    T.set_machine()
    setattr(m, setting, value)
    try:
        T.self_test(model)
        print("WRONG: self_test did not see that the setting is on:", name)
    except T.NotReliable as e:
        print("the setting is seen (%s): %s" % (name, e))
    try:
        print("with %s the texts pass on this card: %d marks" % (name, T._run(model, T.TEXTS)))
    except T.NotReliable as e:
        print("with %s the texts fail: %s" % (name, e))
