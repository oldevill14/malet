#!/usr/bin/env python3
"""Compile every case of ../core/conformance, -io, -data and -files with ../compiler/compiler.mlt, sign-check
and run what comes out, and compare result, bytes, channel and exit code with section 1 of the spec.
Usage: suite.py [-v] [--with EXE] [DIR ...]   --with: a compiled compiler; without it ../core/ref.py runs the source.
A program that uses map must end as the compiler's limit; those cases are counted apart and -v names them.
Exit 1 when a case disagrees."""
from concurrent.futures import ThreadPoolExecutor
import collections, os, re, subprocess, sys, tempfile, threading, time

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HOME + '/core')
import ref

LOCK = threading.Lock()
args = [a for a in sys.argv[1:] if a != '-v']
EXE = os.path.abspath(args[args.index('--with') + 1]) if '--with' in args else None
if EXE:
    del args[args.index('--with'):args.index('--with') + 2]
COMPILER = [EXE] if EXE else [sys.executable, HOME + '/core/ref.py', '--in', '/dev/stdin', HOME + '/compiler/compiler.mlt']


def run(cmd, data=b''):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=600)
    return p.returncode, p.stdout, p.stderr


def contents(path):
    if not os.path.exists(path):
        return b''
    with open(path, 'rb') as f:
        return f.read()


def case(folder, line, tmp):
    name, want = line.split(' ', 1)
    path = os.path.join(folder, name)
    source = contents(path)
    began = time.time()
    made = run(COMPILER, source)
    took = time.time() - began
    if made == (2, b'', b'limit') and re.search(rb'\b(map|m(get|put|del|key))\b', re.sub(rb'"[^"]*"', b'', source)):
        return name, True, 'map', took
    if want == 'reject' or made[0] or made[2] or made[1][:4] != b'\xcf\xfa\xed\xfe':
        good = want == 'reject' and made == (2, b'', b'reject')
        return name, good, f'compiler {made[0]} {made[1][:20]} {made[2][:300]}', took
    exe = os.path.join(tmp, name[:-4])
    with open(exe, 'wb') as f:
        f.write(made[1])
    os.chmod(exe, 0o755)
    if run(['codesign', '--verify', exe])[0]:
        return name, False, 'bad signature', took
    got = run([exe], contents(path[:-4] + '.in'))
    kind = want.split()[0]
    if kind == 'value':
        right = [(0, want.encode() + b'\n', b'')]
    elif kind == 'stop':   # the channel depends on the form of main; ref.py tells which form this is
        right = [(1, b'', b'stop\n')] if takes_raw(source) else [(1, b'stop\n', b'')]
    else:
        out = contents(path[:-4] + '.out')
        right = [(0, out, b'')] if kind == 'output' else [(2, b'', out)]
    return name, got in right, f'{got[0]} {got[1][:80]} {got[2][:80]}, want {right[0][0]} {right[0][1][:80]} {right[0][2][:80]}', took


def takes_raw(source):
    with LOCK:   # ref.py keeps its state in globals
        ref.start()
        ref.check(ref.read(source.decode('utf-8', 'surrogateescape')))
        return ref.CTX['io']


bad = 0
for folder in args or [HOME + '/core/conformance' + x for x in ('', '-io', '-data', '-files')]:
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as pool:
        lines = [x.strip() for x in open(os.path.join(folder, 'expect.txt')) if x.strip()]
        results = list(pool.map(lambda x: (x.split()[1], *case(folder, x, tmp)), lines))
    good, total = collections.Counter(), collections.Counter()
    for kind, name, ok, why, _ in results:
        if why == 'map':
            kind = 'map-limit'
            if '-v' in sys.argv:
                print(f'limit {name}')
        total[kind] += 1
        good[kind] += ok
        if not ok and '-v' in sys.argv:
            print(f'FAIL {name}: {why}')
    times = sorted(r[4] for r in results)
    print(os.path.basename(folder) + ': ' + '  '.join(f'{k} {good[k]}/{total[k]}' for k in sorted(total))
          + f'  total {sum(good.values())}/{len(results)}; seconds per compile: median {times[len(times) // 2]:.3f}, longest {times[-1]:.3f}')
    bad += good != total
sys.exit(bad > 0)
