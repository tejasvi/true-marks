"""replay_list.py ROOT OUT [--deps]
Writes the modules of the Lean tree ROOT (every .lean file but the lakefile, by module name) to OUT, one per line, in import
order: every module comes after each module of ROOT that it imports. Imports from outside ROOT (Mathlib, or modules compiled
elsewhere) are not listed. With --deps each line is 'MODULE<TAB>IMPORT,IMPORT,...' (the imports inside ROOT, '-' for none),
the graph that lean_par.py builds from. Only the header of each file is read (comments, then `import` lines)."""
import os
import re
import sys

root, out = sys.argv[1], sys.argv[2]
with_deps = len(sys.argv) > 3 and sys.argv[3] == '--deps'
sys.setrecursionlimit(100000)

mods = {}
for dp, dn, fn in os.walk(root):
    dn[:] = sorted(d for d in dn if not d.startswith('.') and d != 'build')
    for f in sorted(fn):
        if f.endswith('.lean'):
            rel = os.path.relpath(os.path.join(dp, f), root)
            if rel == 'lakefile.lean':
                continue
            mods[rel[:-5].replace(os.sep, '.')] = os.path.join(dp, f)


def header_imports(path):
    """the modules named by the import lines at the top of the file (block and line comments skipped); reads only the header,
    line by line, and stops at the first line that is neither blank, a comment, nor an import"""
    res, depth = [], 0
    with open(path, encoding='utf-8') as f:
        for line in f:
            i, n = 0, len(line)
            while i < n:
                if depth:
                    if line.startswith('/-', i):
                        depth, i = depth + 1, i + 2
                    elif line.startswith('-/', i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
                    continue
                if line[i].isspace():
                    i += 1
                elif line.startswith('/-', i):
                    depth, i = 1, i + 2
                elif line.startswith('--', i):
                    break
                else:
                    rest = line[i:]
                    if re.match(r'(prelude|module)\b', rest):
                        break
                    m = re.match(r'(public\s+|meta\s+)*import\s+(all\s+)?([A-Za-z0-9_.\u00c0-\uffff]+)', rest)
                    if not m:
                        return res
                    res.append(m.group(3))
                    break
    return res


order, state, inner = [], {}, {}


def visit(m, stack):
    s = state.get(m)
    if s == 'done':
        return
    if s == 'open':
        raise SystemExit('import cycle: ' + ' -> '.join(stack + [m]))
    state[m] = 'open'
    inner[m] = []
    for im in header_imports(mods[m]):
        if im in mods:
            visit(im, stack + [m])
            inner[m].append(im)
    state[m] = 'done'
    order.append(m)


for m in sorted(mods):
    visit(m, [])
with open(out, 'w') as f:
    for m in order:
        f.write((m + '\t' + (','.join(inner[m]) or '-') if with_deps else m) + '\n')
print(len(order), 'modules')
