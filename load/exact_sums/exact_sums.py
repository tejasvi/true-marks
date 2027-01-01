"""The marks of this model file need exact sums in the products of 16-bit numbers.  PyTorch may keep the partial sums of such a product in 16 bits; that is its default, and with it marks go wrong, also and most
often when one request runs alone.  vLLM calls this function in every process that it starts, once this small package is installed:  pip install ./exact_sums"""


def switch_off():
    import torch
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    torch.backends.cuda.matmul.allow_tf32 = False                        # the default; the rules of the proof were tested without it
    print("exact_sums: PyTorch's sums in 16 bits are switched off in this process", flush=True)
