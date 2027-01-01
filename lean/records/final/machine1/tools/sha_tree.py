"""sha_tree.py ROOT [SKIP_RE]: the sha256 of every .lean file under ROOT ('sha256  relative/path' lines, sorted walk), skipping
paths that match SKIP_RE. Reads the files one after the other and gives each file's pages back to the kernel after reading it
(posix_fadvise DONTNEED), so a large tree does not fill the file cache."""
import hashlib
import os
import re
import sys

root = sys.argv[1]
skip = re.compile(sys.argv[2]) if len(sys.argv) > 2 else None
for dp, dn, fn in os.walk(root):
    dn[:] = sorted(d for d in dn if not d.startswith('.'))
    for f in sorted(fn):
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, root)
        if skip and skip.search(rel):
            continue
        h = hashlib.sha256()
        fd = os.open(p, os.O_RDONLY)
        try:
            while True:
                b = os.read(fd, 1 << 22)
                if not b:
                    break
                h.update(b)
            os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        finally:
            os.close(fd)
        print(h.hexdigest() + '  ' + rel)
