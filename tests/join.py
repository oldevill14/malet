#!/usr/bin/env python3
"""The two tools that join files, tools/join.mlt and ref.py --root, on the same folders: the same bytes, or both refuse
at the same place with the same word. Usage: tests/join.py [EXE] [--seed N] [--count N] [--big]
EXE is tools/join.mlt built with the compiler; without it ref.py runs the tool. --count: how many files with random
faults. --big: also a file of 1 MB, meant for EXE."""
import argparse, hashlib, os, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REF = [sys.executable, '-B', os.path.join(ROOT, 'core', 'ref.py')]
ap = argparse.ArgumentParser()
ap.add_argument('exe', nargs='?')
ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--count', type=int, default=200)
ap.add_argument('--big', action='store_true')
opts = ap.parse_args()
tmp = os.path.realpath(tempfile.mkdtemp())
tool = [os.path.abspath(opts.exe)] if opts.exe else REF
ran, wrong, refused = 0, 0, 0


def run(args):
    p = subprocess.run(args, stdin=subprocess.DEVNULL, capture_output=True)
    return p.returncode, p.stdout, p.stderr.decode('utf-8', 'replace')


def by_tool(root, start, log):
    args = ['--grant', f'root={root}', '--grant', 'out=term', '--grant', f'start={start}', '--log', os.path.join(tmp, log)]
    return run(tool + args + ([] if opts.exe else [os.path.join(tmp, 'join.mlt')]))


def one(name, root, start, log='log', want=None):
    """Compare on one folder. want: the outcome that both must have, 0 or 2. Returns (name, fault or None, exit code)."""
    code, out, err = run(REF + ['--root', root, start])
    got, bytes_, line = by_tool(root, start, log)
    lines = err.split('\n')
    fault = None
    if code not in (0, 2) or want not in (None, code):
        fault = f'ref.py gives {code}: {err[-200:]}'
    elif (got, bytes_) != (code, out):
        fault = f'exit {got}, not {code}, or other bytes: {line[:200]}\n   ref.py: {lines[1:4]}'
    elif code:
        head = lines[2].removeprefix('where: ') + ' ' + lines[1].removeprefix('what: ') + ': '
        if out or not line.startswith(head) or line.count('\n') != 1 or line[-1] != '\n':
            fault = f'{line!r} does not start with {head}'
    elif line:
        fault = f'says {line!r}'
    return name, fault, code


def count(result):
    global ran, wrong, refused
    name, fault, code = result
    ran, refused, wrong = ran + 1, refused + (code == 2), wrong + bool(fault)
    if fault:
        print(f'FAIL {name}: {fault}')


def folder(files, name='box'):
    """A new folder with the files {name: bytes}."""
    root = os.path.join(tmp, name)
    shutil.rmtree(root, ignore_errors=True)
    for f, data in files.items():
        os.makedirs(os.path.dirname(os.path.join(root, f)), exist_ok=True)
        with open(os.path.join(root, f), 'wb') as h:
            h.write(data)
    return root


# ---------- the folders ----------

def named():
    for f in sorted(os.listdir(os.path.join(ROOT, 'std'))):
        yield 'std/' + f, ROOT, 'std/' + f[:-4], 0
    for start in 'examples/food/app', 'examples/food/web', 'tools/join', 'pins:tools/join', 'pins:examples/food/web':
        yield start, ROOT, start, 0
    cases = os.path.join(ROOT, 'core', 'join-test')
    for f in sorted(os.listdir(cases)):
        if os.path.isdir(os.path.join(cases, f)):
            for s in sorted(os.listdir(os.path.join(cases, f))):
                if s.endswith('.mlt'):
                    yield f'{f} {s}', os.path.join(cases, f), s[:-4], None
    for start in '../x', '/x', 'a//b', 'a/', 'a.mlt', 'a-b', 'ก', 'pins:', 'pins:../x', 'pins:pins:app', 'app ', 'App', 'lib', 'lib/money':
        # an empty actor is refused before any program starts
        yield f'start {start!r}', os.path.join(cases, 'pinned'), start, 2


def made():
    """Files that are written here: (name, files, start, outcome)."""
    main = b'(use lib/a)\n(fn main () int (ensures true) a.K)\n'
    a = b'(export K)\n(const K 1)\n'
    h = hashlib.sha256(a).hexdigest().encode()
    right = {'app.mlt': main, 'lib/a.mlt': a}
    for name, body in {'no LF at the end': a[:-1], 'CR at the end': a[:-1] + b'\r', 'CR LF': a.replace(b'\n', b'\r\n'), 'empty': b'', 'only LF': b'\n'}.items():
        yield name, {**right, 'lib/a.mlt': body}, 'app', 0
        yield name + ' as start', {'a.mlt': body}, 'a', 0
    yield 'many uses', {'app.mlt': b''.join(b'(use lib/f%d)' % i for i in range(60)), **{f'lib/f{i}.mlt': b'(use lib/f%d)' % (i + 1) for i in range(59)}, 'lib/f59.mlt': b''}, 'app', 0
    other = b'0' * 64
    for name, pins, want in (('right pins', h + b' lib/a\n', 0), ('empty pins', b'', 0), ('extra pins', h + b' lib/a\n' + other + b' zoo/x\n', 0), ('pins of another folder', other + b' zoo/x\n', 0),
                             ('extra pins, same folder', h + b' lib/a\n' + other + b' lib/b\n', 0), ('wrong pins', other + b' lib/a\n', 2), ('missing pins', other + b' lib/b\n', 2),
                             ('no LF in pins', h + b' lib/a', 2), ('empty line in pins', h + b' lib/a\n\n', 2), ('two lines of a file', (h + b' lib/a\n') * 2, 2), ('order of pins', h + b' lib/b\n' + h + b' lib/a\n', 2),
                             ('CR in pins', h + b' lib/a\r\n', 2), ('two spaces in pins', h + b'  lib/a\n', 2), ('own file in pins', h + b' app\n', 2), ('.mlt in pins', h + b' lib/a.mlt\n', 2),
                             ('short hash', h[1:] + b' lib/a\n', 2), ('long hash', h + b'0 lib/a\n', 2), ('capital hash', h.upper() + b' lib/a\n', 2), ('bytes in pins', b'\xff\0' + h + b' lib/a\n', 2), ('.. in pins', h + b' lib/../a\n', 2)):
        yield name, {**right, 'pins': pins}, 'app', want
        yield name + ', made again', {**right, 'pins': pins}, 'pins:app', 0
    yield 'pins before the letters of a file', {**right, 'lib/a.mlt': b'\xff', 'pins': h + b' lib/a\n'}, 'app', 2
    yield 'a folder named pins', {**right, 'pins/x.mlt': b''}, 'app', 0


BASE = '''(use lib/a)
(note "ข้อความ \\5c \\22 \\0a \\e2\\80\\8b \\ff (x)")
(data Pair (Pair (left int)
  (right int)))
(fn main () int
  (ensures true)
  (+ a.K 1)))
(use lib/a)
(const TEXT "a(b)c")
(export main)
'''.encode()
BITS = [b'(', b')', b'"', b'\\', b'\n', b'\r', b'\r\n', b'\t', b' ', b'\0', b'\x7f', b'\x80', b'\xff', b'\xe0\xb8\x81', b'\xe2\x80\x8b', b'\xed\xa0\x80', b'\xf4\x90\x80\x80', b'\xc2\x85',
        b'\\41', b'\\e0\\b8\\81', b'\\c2\\ad', b'\\f0\\9f\\98\\80', b'\\ff', b'\\0A', b'x', b')\n(', b'(fn', b'\n(fn a b', b'\n(use lib/a)', b'\n(use lib/none)', b'\n(use a-b)', b'(use lib/a as x)',
        b'(use lib/a is x)', b'(use (lib/a))', b'(use "lib/a")', b'(use)', b'\n(file a)\n', b'\n (file a)', b'(file', b'\n(note "x")', b'\n(note', b'\nfoo', b'\n)', b'"" ', b'\n(let a', b'\n(data a )']


def broken(r):
    s = BASE
    for _ in range(r.choice((1, 1, 2, 3))):
        i = r.randrange(len(s) + 1)
        k = r.choice((0, 0, 1, 1, r.randrange(12)))
        s = s[:i] + r.choice(BITS + [b''] * 8) + s[i + k:]
    return s


def main():
    code, out, err = run(REF + ['--root', ROOT, 'tools/join'])
    assert not code, err
    with open(os.path.join(tmp, 'join.mlt'), 'wb') as f:
        f.write(out)
    for name, root, start, want in named():
        count(one(name, root, start, want=want))
    for name, files, start, want in made():
        count(one(name, folder(files), start, want=want))
    # pins:PATH gives what shasum gives
    lines = by_tool(ROOT, 'pins:examples/food/web', 'log')[1].decode().splitlines()
    sums = run(['shasum', '-a', '256'] + [os.path.join(ROOT, x.split()[1] + '.mlt') for x in lines])[1].decode().splitlines()
    count(('shasum', None if lines and [x.split()[0] for x in lines] == [x.split()[0] for x in sums] else 'other sums', 0))
    # links and rights: ref.py takes a link that stays under the root, the tool takes none (section 5)
    box = folder({'lib/a.mlt': b'(export K)\n(const K 1)\n', 'app.mlt': b'(use b)\n', 'c.mlt': b'(use d)\n', 'd.mlt': b''})
    os.symlink('lib/a.mlt', os.path.join(box, 'b.mlt'))
    got = by_tool(box, 'app', 'log')
    count(('a link inside', None if got[0] == 2 and not got[1] and got[2].startswith('app:1:6 unknown-file: ') else str(got), 2))
    os.chmod(os.path.join(box, 'd.mlt'), 0)
    count(one('a file without rights', box, 'c', want=2))
    os.symlink('nowhere', os.path.join(box, 'pins'))
    count(one('pins is a link', box, 'c', want=2))
    with ThreadPoolExecutor(2) as pool:
        r = random.Random(opts.seed)
        texts = [broken(r) for _ in range(opts.count)]

        def fuzz(k):
            root = folder({'app.mlt': texts[k], 'lib/a.mlt': b'(export K)\n(const K 1)'}, f'fuzz{k}')
            return one(f'random {k}, {texts[k]!r}', root, 'app', f'log{k}')
        for result in pool.map(fuzz, range(opts.count)):
            count(result)
    if opts.big:
        line = ('(note "' + 'กขค abc \\0a ' * 1000 + '")\n(const A%d 1)\n')
        big = ''.join(line % i for i in range(60)).encode()
        assert len(big) > 10 ** 6
        count(one(f'{len(big)} bytes', folder({'app.mlt': b'(use lib/a)\n' + big, 'lib/a.mlt': b''}), 'app', want=0))
    print(f'{ran - wrong}/{ran} agree, {refused} of them refused')
    shutil.rmtree(tmp)
    return 1 if wrong or not ran else 0


sys.exit(main())
