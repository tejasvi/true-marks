#!/usr/bin/env python3
"""lean_par.py: builds and/or replays the modules of a Lean tree in parallel. Every Lean process runs in its own systemd scope,
capped in memory and without swap, at nice 10; at most J processes run at once, and the caps of the running processes add up to
at most M GiB.

  lean_par.py build  TREE BUILD GRAPH CAPS OUT [--jobs J] [--mem M] [--again A]
  lean_par.py replay TREE BUILD GRAPH CAPS OUT [--jobs J] [--mem M] [--again A]
  lean_par.py both   TREE BUILD GRAPH CAPS OUT [--jobs J] [--mem M] [--again A]

TREE   the Lean tree (the sources; Lean runs in it)
BUILD  the folder of the compiled modules (BUILD/X/Y.olean for the module X.Y); it follows MATHLIB_PATH on LEAN_PATH
GRAPH  lines 'MODULE<TAB>IMPORT,IMPORT,...' ('-' for none), in import order (replay_list.py --deps); only the imports of
       modules in GRAPH count, every other import must already be compiled (Mathlib, or BUILD)
CAPS   lines 'PATTERN CAP_GIB' (shell patterns on module names, the first match wins, default 12; '#' starts a comment)
OUT    the record: one line per run, '<build|replay> MODULE rc N wall S s cap C G peak P G' (peak: the largest resident
       size of the run's processes; rc 'skip': not run because an import failed), then a summary; each run's output in
       OUT.logs/<build|replay>.MODULE.log

build:  lean -DmaxHeartbeats=400000 -o BUILD/M.olean -i BUILD/M.ilean M.lean, once every import of M in GRAPH is built.
replay: leanchecker M, by module name (leanchecker is never called without one: without one it replays whole libraries).
both:   build, and replay each module as soon as it is built (builds go first when both wait).
A run killed for memory (exit code 137, or signal 9 as the scheduler sees it) below A GiB (default 40) runs once more at A GiB.
Environment: PATH reaches lean and leanchecker of the tree's toolchain; MATHLIB_PATH holds the compiled module folders of
Mathlib and its packages, colon-separated. Needs passwordless sudo for systemd-run --scope.
"""
import fnmatch
import os
import re
import subprocess
import sys
import time


def arg(flag, default):
    if flag in sys.argv:
        i = sys.argv.index(flag)
        v = sys.argv[i + 1]
        del sys.argv[i:i + 2]
        return v
    return default


def main():
    jobs = int(arg('--jobs', '1'))
    mem = float(arg('--mem', '64'))
    again = int(arg('--again', '40'))
    if len(sys.argv) != 7 or sys.argv[1] not in ('build', 'replay', 'both'):
        sys.exit(__doc__)
    mode = sys.argv[1]
    tree, build = os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3])
    graph_f, caps_f, out = sys.argv[4], sys.argv[5], sys.argv[6]
    mathlib = os.environ.get('MATHLIB_PATH')
    if not mathlib:
        sys.exit('set MATHLIB_PATH')
    logs = out + '.logs'
    os.makedirs(logs, exist_ok=True)

    order, deps = [], {}
    for line in open(graph_f):
        if not line.strip():
            continue
        parts = line.rstrip('\n').split('\t')
        m = parts[0].strip()
        if not re.fullmatch(r'[A-Za-z0-9_.]+', m):
            sys.exit('not a module name: %r' % m)
        order.append(m)
        deps[m] = [] if len(parts) < 2 or parts[1].strip() in ('', '-') else parts[1].strip().split(',')
    inside = set(order)
    for m in order:
        deps[m] = [d for d in deps[m] if d in inside]
    pats = []
    for line in open(caps_f):
        line = line.split('#', 1)[0].split()
        if len(line) >= 2:
            pats.append((line[0], int(line[1])))

    def cap_of(m):
        for p, c in pats:
            if fnmatch.fnmatchcase(m, p):
                return c
        return 12

    uid, gid = str(os.getuid()), str(os.getgid())
    env_path = os.environ.get('PATH', '')
    home = os.environ.get('HOME', '')
    rec = open(out, 'w', buffering=1)
    rec.write('LEAN_PAR %s start %s\n' % (mode, time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())))
    lv = subprocess.run(['lean', '--version'], capture_output=True, text=True).stdout.splitlines()
    rec.write('toolchain: %s\n' % (lv[0] if lv else '?'))
    rec.write('modules: %d; at most %d at once, caps adding up to at most %g GiB; default cap 12 GiB; second run at %d GiB\n'
              % (len(order), jobs, mem, again))

    # the scheduler: a count of unbuilt imports for each module, the modules that import it, two heaps of ready runs (builds
    # first, then replays) in the order of GRAPH; one run waiting for memory holds back its cap, so big runs are not starved
    import heapq
    state = {m: 'wait' for m in order}      # build state: wait, queued, ok, fail, skip
    idx = {m: i for i, m in enumerate(order)}
    rdeps = {m: [] for m in order}
    pending = {m: len(deps[m]) for m in order}
    for m in order:
        for d in deps[m]:
            rdeps[d].append(m)
    bq, rq = [], []
    tried_again = set()
    running = {}                            # pid -> (kind, module, cap, start, logfile, Popen)
    used = 0.0
    summary = []

    def push(kind, m, cap):
        heapq.heappush(bq if kind == 'build' else rq, (idx[m], m, cap))

    def skip_from(m):
        st = [m]
        while st:
            x = st.pop()
            for d in rdeps[x]:
                if state[d] in ('wait', 'queued'):
                    state[d] = 'skip'
                    rec.write('build %s rc skip wall 0 s cap %dG peak 0.00G\n' % (d, cap_of(d)))
                    summary.append(('build', d, 'skip', cap_of(d)))
                    st.append(d)

    def start(kind, m, cap):
        rel = m.replace('.', '/') + '.lean'
        if kind == 'build':
            ol = os.path.join(build, m.replace('.', '/') + '.olean')
            os.makedirs(os.path.dirname(ol), exist_ok=True)
            cmd = ['lean', '-DmaxHeartbeats=400000', '-o', ol, '-i', ol[:-6] + '.ilean', rel]
        else:
            cmd = ['leanchecker', m]
        full = ['sudo', '-n', 'systemd-run', '--scope', '-q', '-p', 'MemoryMax=%dG' % cap, '-p', 'MemorySwapMax=0',
                '--uid=' + uid, '--gid=' + gid, 'env', '-C', tree, 'PATH=' + env_path,
                'LEAN_PATH=' + mathlib + ':' + build, 'HOME=' + home, 'nice', '-n', '10'] + cmd
        if os.environ.get('LEAN_PAR_DRY'):
            full = ['sh', '-c', 'exit ${LEAN_PAR_DRY_RC:-0}']
        lf = open(os.path.join(logs, '%s.%s.log' % (kind, m)), 'w')
        p = subprocess.Popen(full, stdout=lf, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        running[p.pid] = (kind, m, cap, time.time(), lf, p)

    def try_start():
        nonlocal used
        reserve = 0.0
        for kind, heap in (('build', bq), ('replay', rq)):
            aside = []
            while heap and len(running) < jobs and len(aside) < 64:
                i, m, cap = heapq.heappop(heap)
                if cap > mem:
                    sys.exit('cap %d GiB of %s is above the memory budget' % (cap, m))
                if kind == 'build' and state[m] != 'queued':
                    continue
                if used + cap + reserve <= mem:
                    start(kind, m, cap)
                    used += cap
                else:
                    aside.append((i, m, cap))
                    if reserve == 0.0:
                        reserve = cap
            for it in aside:
                heapq.heappush(heap, it)

    if mode == 'replay':
        for m in order:
            push('replay', m, cap_of(m))
    else:
        for m in order:
            if pending[m] == 0:
                state[m] = 'queued'
                push('build', m, cap_of(m))
    while bq or rq or running:
        try_start()
        if not running:
            if bq or rq:
                time.sleep(0.2)
                continue
            break
        time.sleep(0.2)
        while True:
            try:
                pid, status, ru = os.wait4(-1, os.WNOHANG)
            except ChildProcessError:
                break
            if pid == 0:
                break
            if pid not in running:
                continue
            kind, m, cap, t0, lf, p = running.pop(pid)
            rc = os.waitstatus_to_exitcode(status)
            p.returncode = rc
            peak = ru.ru_maxrss / 1048576.0
            lf.close()
            used -= cap
            w = int(time.time() - t0)
            rec.write('%s %s rc %d wall %d s cap %dG peak %.2fG\n' % (kind, m, rc, w, cap, peak))
            if rc in (137, -9) and cap < again and (kind, m) not in tried_again:
                tried_again.add((kind, m))
                push(kind, m, again)
                continue
            summary.append((kind, m, rc, cap))
            if kind == 'build':
                if rc == 0:
                    state[m] = 'ok'
                    if mode == 'both':
                        push('replay', m, cap_of(m))
                    for d in rdeps[m]:
                        pending[d] -= 1
                        if pending[d] == 0 and state[d] == 'wait':
                            state[d] = 'queued'
                            push('build', d, cap_of(d))
                else:
                    state[m] = 'fail'
                    skip_from(m)
    for kind in ('build', 'replay'):
        rows = [s for s in summary if s[0] == kind]
        if not rows:
            continue
        ok = sum(1 for s in rows if s[2] == 0)
        bad = ['%s (rc %s)' % (s[1], s[2]) for s in rows if s[2] != 0]
        big = ['%s (%dG)' % (s[1], s[3]) for s in rows if s[3] > 12]
        rec.write('%s: modules %d, rc 0: %d, not 0 or skipped: %d\n' % (kind, len(rows), ok, len(bad)))
        rec.write('%s failed or skipped: %s\n' % (kind, ' '.join(bad) if bad else 'none'))
        rec.write('%s ran with more than 12 GiB: %s\n' % (kind, ' '.join(big) if big else 'none'))
    rec.write('LEAN_PAR %s end %s\n' % (mode, time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())))
    rec.close()


if __name__ == '__main__':
    main()
