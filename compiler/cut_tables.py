"""Cut two tables of the public Qwen3-4B out of its safetensors shards, as raw little-endian bf16 bytes, for margins_cert.py:
  embed_4b.bin  model.embed_tokens.weight (151,936 x 2,560; the public model ties its output table to it)
  fnorm_4b.bin  model.norm.weight (2,560)
The offsets come from each shard's own JSON header; the sha256 of both files is printed.

  python3 -I cut_tables.py PUBLIC_MODEL_DIR OUT_DIR
"""
import hashlib
import json
import os
import struct
import sys


def cut(model_dir, name, out_path):
    idx = json.load(open(os.path.join(model_dir, 'model.safetensors.index.json')))
    shard = os.path.join(model_dir, idx['weight_map'][name])
    with open(shard, 'rb') as f:
        n = struct.unpack('<Q', f.read(8))[0]
        meta = json.loads(f.read(n))[name]
        if meta['dtype'] != 'BF16':
            raise SystemExit('%s is %s, not BF16' % (name, meta['dtype']))
        a, b = meta['data_offsets']
        f.seek(8 + n + a)
        data = f.read(b - a)
    with open(out_path, 'wb') as g:
        g.write(data)
    print('%s  %s  %s %d bytes, shape %s' % (hashlib.sha256(data).hexdigest(), os.path.basename(out_path), name, len(data),
                                            meta['shape']))


def main():
    model_dir, out = sys.argv[1], sys.argv[2]
    os.makedirs(out, exist_ok=True)
    cut(model_dir, 'model.embed_tokens.weight', os.path.join(out, 'embed_4b.bin'))
    cut(model_dir, 'model.norm.weight', os.path.join(out, 'fnorm_4b.bin'))


if __name__ == '__main__':
    main()
