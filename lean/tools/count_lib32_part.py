import sys, os
root, lst = sys.argv[1], sys.argv[2]
rows = []
for line in open(lst):
    parts = line.split()
    if len(parts) < 2:
        continue
    p = parts[-1]
    if not p.endswith('.lean'):
        continue
    if p.startswith('Chip/') or p in ('TM/Lib32Bridge.lean', 'TM/Lib32Norm.lean', 'TM/Lib32Unit.lean', 'TM/MainLib32.lean'):
        c = 0
        with open(os.path.join(root, p), 'rb') as f:
            for b in iter(lambda: f.read(1 << 20), b''):
                c += b.count(b'\n')
        rows.append((p, c))
for p, c in sorted(rows):
    print('%-40s lines %7d' % (p, c))
print('library part: files %d lines %d' % (len(rows), sum(c for _, c in rows)))
