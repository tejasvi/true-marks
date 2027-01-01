import sys, os
root, lst = sys.argv[1], sys.argv[2]
groups = {}
def group(p):
    for pre in ('Models/Q4S/', 'Models/', 'R1/', 'TM/Parse/G1/C/', 'TM/Parse/G8/C/', 'TM/Parse/Sem/DMC/', 'TM/Look/Data/', 'TM/FileTie/', 'Chip/', 'TM/'):
        if p.startswith(pre):
            return pre
    return 'other'
for line in open(lst):
    parts = line.split()
    if len(parts) < 2 or not parts[-1].endswith('.lean'):
        continue
    p = parts[-1]
    g = group(p)
    a = groups.setdefault(g, [0, 0, 0])
    full = os.path.join(root, p)
    a[0] += 1
    a[2] += os.path.getsize(full)
    if g == 'Models/Q4S/':
        continue
    c = 0
    with open(full, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            c += b.count(b'\n')
    a[1] += c
for g, (k, c, s) in sorted(groups.items(), key=lambda x: -x[1][2]):
    print('%-20s files %6d lines %10d bytes %13d' % (g, k, c, s))
print('total files', sum(v[0] for v in groups.values()), 'lines outside Models/Q4S', sum(v[1] for v in groups.values()), 'bytes', sum(v[2] for v in groups.values()))
