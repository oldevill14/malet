#!/usr/bin/env python3
"""Checks that the flat form of blocks means the same as the nested one, and that ref.py survives damaged programs.

Usage: form.py              flatten every valid case of ../core/conformance*: value, output or kind of stop must stay the same;
                            then blocks of 3,000 steps, and the programs of tests/std/ with std/ and themselves flattened
       form.py --with EXE   compile the same programs nested and flat: the executables must be equal but for the places of stops, except that one that is
                            granted something holds the line of its main; then blocks of 3,000 steps, compiled and run
       form.py --damage N   run N damaged programs through ref.py: any Python error is a failure
       form.py --flat FILE  print FILE flattened; used by hand to run ../compiler/compiler.mlt in both forms
Exit 1 when something disagrees."""
import struct, glob, os, random, re, shutil, subprocess, sys, tempfile, time

sys.dont_write_bytecode = True
HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HOME + '/core')
import ref

DONES = CHECKS = True   # a check with both its values inside becomes a step too, unless CHECKS is false
head, made = ref.head, {'let': 0, 'try': 0, 'done': 0, 'loop': 0, 'check': 0}


def block(xs, leave):
    """The parts of a block, as flat as section 6 allows. An if in a last place becomes a done, unless DONES is false.
    leave: done and try can stand here."""
    out = []
    while True:
        *before, x = xs
        out += [step(y, leave) for y in before]
        h = head(x)
        if h == 'if' and leave and DONES:
            made['done'] += 1
            out.append(['done', one(x[1]), one(x[2], leave)])
            xs = [['if', *x[3:]]] if len(x) > 4 else x[3:]
            continue
        elif h == 'check' and len(x) == 6 and leave and CHECKS:
            made[h] += 1
            out.append(step([*x[:4], x[5]], leave))
            xs = x[4:5]
            continue
        elif len(x) > 3 and (h == 'let' or h == 'try' and leave):
            made[h] += 1
            out.append([h, x[1], one(x[2])])
        else:
            return out + [one(x, leave)]
        xs = x[3:]


def step(x, leave):
    if x[0] == 'check':
        return [x[0], x[1], one(x[2]), one(x[3]), one(x[4], leave)]
    return [x[0], one(x[1]), one(x[2], leave)] if x[0] == 'done' else [x[0], x[1], one(x[2])]


def one(x, leave=False):
    """One expression, with every block in it flat."""
    h, n = head(x), len(x)
    if isinstance(x, str):
        return x
    if h in ('let', 'try') and n > 3:
        return [h, x[1], one(x[2])] + block(x[3:], leave)
    if h == 'if' and n >= 4:
        return [h] + [one(y, leave and (i % 2 == 0 or i == n - 1)) for i, y in enumerate(x[1:], 1)]
    if h == 'check' and n == 6:
        return [h, x[1], one(x[2]), one(x[3])] + [one(y, leave) for y in x[4:]]
    if h == 'match' and n > 2:
        return [h, one(x[1])] + [[arm[0]] + block(arm[1:], leave) for arm in x[2:]]
    if h == 'par' and n > 4:
        return [h, x[1], one(x[2]), one(x[3])] + block(x[4:], False)
    if h == 'loop' and n > 5:
        parts, final = ref.loop_parts(x)
        made['loop'] += len(parts) > 1
        return [h, x[1], one(x[2]), one(x[3]), [[a[0], one(a[1])] for a in x[4]]] + [step(y, True) for y in parts[:-1]] + \
            [[one(y) for y in parts[-1]]] + (block(final, True) if final else [])
    return [one(y) for y in x]


def flatten(src, read=ref.read):
    out = []
    for f in read(src):
        if head(f) == 'fn':
            i = next(i for i, c in enumerate(f) if i > 3 and head(c) not in ('requires', 'ensures'))
            f = f[:4] + [one(c) for c in f[4:i]] + block(f[i:], True)
        elif head(f) == 'test':
            f = f[:2] + [one(f[2])] + block(f[3:], True)
        elif head(f) == 'data':
            f = f[:2] + [[one(p) if head(p) == 'requires' else p for p in c] for c in f[2:]]
        out.append(ref.show(f) + '\n')
    return ''.join(out)


def kind(got):
    """What must stay the same: the outcome and its bytes, or the what: of each report. Positions differ."""
    return got[:1] + [x for x in got[1:] if isinstance(x, bytes) or x.startswith('what: ')]


def both(src, data):
    return [kind(ref.outcome(src, lambda: data))] + ([kind(ref.test_all(src))] if '(test ' in src else [])


def compare():
    bad = n = 0
    for folder in sorted(glob.glob(HOME + '/core/conformance*')):
        for name, want in ref.cases(folder):
            if want == 'reject':
                continue
            path = os.path.join(folder, name)
            src, data = ref.text(path), ref.contents(path[:-4] + '.in') if os.path.exists(path[:-4] + '.in') else b''
            flat, n = flatten(src), n + 1
            if flatten(flat) != flat or both(src, data) != both(flat, data):
                bad += 1
                print(f'FAIL {path}\n{flat}{both(src, data)}\n{both(flat, data)}')
    print(f'{n - bad}/{n} programs mean the same when flat; made flat:', ', '.join(f'{k} {v}' for k, v in made.items()))
    return bad


def long_blocks(exe=None, n=3000):
    """Blocks of n steps, in a body, in a loop, in a test, and with a res that is used only at the end; an if of n ways."""
    checks = ''.join(f'(check b{i} x (= (len b{i}) 0) "no")\n' for i in range(n))
    row = '(seq int ' + ' '.join(str(i * 7 - n) for i in range(n)) + ')'
    named = '(seq seq ' + ' '.join(f'"k{i}"' for i in range(n)) + ')'
    sums = '(seq int ' + ' '.join(f'(+ a {i})' for i in range(n)) + ')'
    lets = ''.join(f'(let a{i} (+ a{i - 1} 1))\n' for i in range(1, n))
    tries = ''.join(f'(try b{i} (Ok (+ b{i - 1} 1)))\n(done (< b{i} 0) (Ok 0))\n' for i in range(1, n // 2))
    main = '(fn main () int (ensures true) '
    want = {main + f'(let a0 0)\n{lets}a{n - 1})': ['value 2999'],
            main + f'(loop i 1 2 ((s 0)) (let a0 s)\n{lets}(next a{n - 1})))': ['value 5998'],
            main + f'(let r (Ok 7)) (let a0 0)\n{lets}(match r ((Ok v) (+ v a{n - 1})) ((Err _) 0)))': ['value 3006'],
            f'(fn f () (res int) (ensures true) (let b0 0)\n{tries}(Ok b{n // 2 - 1}))\n{main}(match (f) ((Ok v) v) ((Err _) -1)))': ['value 1499'],
            f'(test t () (let a0 0)\n{lets}(= a{n - 1} 0))\n{main}1)': ['value 1', 'fail 1 of 1 tests, 0 faults']}
    want |= {main + f'(let t {row}) (+ (at t {n - 1}) (at t 0)))': [f'value {5 * n - 7}'],
             f'(const T {named})\n{main}(+ (len T) (at (at T {n - 1}) 4)))': [f'value {n + 57}'],
             f'(fn f ((a int)) seq (ensures true) {sums})\n{main}(at (f 5) {n - 1}))': [f'value {n + 4}'],
             f'(fn main ((x raw)) seq (ensures true)\n{checks}b{n - 1})': ['' if exe else 'output']}
    ways = ' '.join(f'(= x {i}) "{"k" * (i % 9)}"' for i in range(n))   # one if of n ways, last and as an argument
    want |= {f'(fn f ((x int)) seq (ensures true) (if {ways} "none"))\n{main}(+ (len (f {n - 1})) (len (f {n}))))': [f'value {(n - 1) % 9 + 4}'],
             f'(fn f ((x int)) int (ensures true) (len (if {ways} "none")))\n{main}(+ (f {n - 1}) (f {n})))': [f'value {(n - 1) % 9 + 4}']}
    bad = 0
    for src, first in want.items():
        got = [x[0] for x in both(src, b'')] if not exe else [run(exe, src)]
        first = first[:1] if exe else first
        bad += got != first
        print(f'block of {n} steps: {got}' + ('' if got == first else f', expected {first}'))
    return bad


def compiled(exe, src):
    p = subprocess.run([exe], input=src.encode('utf-8', 'surrogateescape'), capture_output=True)
    return p.stdout if not p.returncode else p.stderr.decode()


def without_places(made):
    """An executable up to its signature, with 0 for the line and the column of each stop: they are not the same in the two forms."""
    if not isinstance(made, bytes):
        return made
    end = next(i for i in range(16384, len(made), 16384) if made[i:i + 4] == b'\xfa\xde\x0c\xc0')
    w = list(struct.unpack(f'<{end // 4}I', made[:end]))
    stop = int(re.search(r'\(fn STOP_CODE \(\) int \(ensures true\) (\d+)\)', ref.text(HOME + '/compiler/compiler.mlt'))[1])
    for i in range(100, len(w) - 3):   # the header has 100 words
        if w[i] == 37 << 26 | stop - (i - 100) & (1 << 26) - 1:   # bl stop, then its record
            w[i + 2:i + 4] = 0, 0
    return struct.pack(f'<{len(w)}I', *w)


def compare_compiled(exe):
    global CHECKS
    CHECKS = False   # the compiler puts ELSE of a step first, so the code of the two forms stands in another order
    bad = n = granted = 0
    paths = [os.path.join(d, name) for d in sorted(glob.glob(HOME + '/core/conformance*')) for name, want in ref.cases(d) if want != 'reject']
    for path in paths + [HOME + '/compiler/compiler.mlt', HOME + '/tools/format.mlt', HOME + '/tools/explain.mlt']:
        src = ref.text(path)
        a, b = without_places(compiled(exe, src)), without_places(compiled(exe, flatten(src)))
        if a == 'limit' == b:
            continue
        n += 1
        if a != b and len(a) == len(b) and re.search(r'\(fn\s+(main|start)\s+\(\s*\(\s*\w+\s+(?!raw)', src):
            granted += 1
        elif a != b or not isinstance(a, bytes):
            bad += 1
            print(f'FAIL {path}: {a[:20]} {b[:20]}')
    print(f'{n - bad}/{n} programs give the same executable when flat, {granted} of them but for the line of main')
    return bad


def run(exe, src):
    made = compiled(exe, src)
    if isinstance(made, str):
        return made
    with tempfile.TemporaryDirectory() as tmp:
        with open(tmp + '/p', 'wb') as f:
            f.write(made)
        os.chmod(tmp + '/p', 0o755)
        p = subprocess.run([tmp + '/p'], stdin=subprocess.DEVNULL, capture_output=True)
        return (p.stdout + p.stderr).decode().strip()


def std(flatten=flatten):
    """The random comparison of tests/std/run.py, with every module and test program flat."""
    with tempfile.TemporaryDirectory(dir=HOME) as tmp:
        shutil.copytree(HOME + '/core', tmp + '/core', ignore=lambda d, names: [x for x in names if not x.endswith('.py')])
        for d in ('std', 'tests/std'):
            os.makedirs(f'{tmp}/{d}')
            for f in glob.glob(f'{HOME}/{d}/*.mlt'):
                open(f'{tmp}/{d}/{os.path.basename(f)}', 'w', encoding='utf-8').write(flatten(ref.text(f)))
        shutil.copy(HOME + '/tests/std/run.py', tmp + '/tests/std/run.py')
        return subprocess.run([sys.executable, tmp + '/tests/std/run.py']).returncode


WORD_RE = re.compile(r'(?m)^\(file [^)\s]*\)\n|"[^"\n]*"|[()]|[^\s()"]+')   # a file line is one word, so that it stays on its line
WORDS = [*sorted(ref.RESERVED), '_', '0', '1', '-1', '9223372036854775807', '""', '"a"', 'x', 'main', 'a.b', '()', '(', ')', '(let x 1)', '(done true 1)', '(try x (Ok 1))', '(next 1)', '(Ok 1)']


def damaged(src, r):
    toks = ['\n' * (t[-1] == '\n') + t for t in WORD_RE.findall(src)] or ['(']
    for _ in range(r.randint(1, 3)):
        i, j = sorted((r.randrange(len(toks)), r.randrange(len(toks))))
        how = r.randrange(6)
        if how == 0:
            del toks[i]
        elif how == 1:
            toks[i] = r.choice(WORDS)
        elif how == 2:
            toks.insert(i, r.choice(WORDS))
        elif how == 3:
            toks[i], toks[j] = toks[j], toks[i]
        else:   # move, copy or remove a whole form, so that the brackets still balance
            k, end = r.choice([k for k, t in enumerate(toks) if t == '('] or [0]), 0
            depth = 0
            for end in range(k, len(toks)):
                depth += (toks[end] == '(') - (toks[end] == ')')
                if not depth:
                    break
            part = toks[k:end + 1]
            if how == 4 or r.random() < .5:
                del toks[k:end + 1]
            at = r.randrange(len(toks) + 1)
            if how == 5:
                toks[at:at] = part
        toks = toks or ['(']
    return ' '.join(toks)


def damage(n):
    r, bad, kinds, slow = random.Random(20261223), 0, {}, 0
    srcs = [ref.text(p) for p in sorted(glob.glob(HOME + '/core/conformance*/*.mlt'))]
    for _ in range(n):
        src = damaged(r.choice(srcs), r)
        if r.random() < .3:
            try:
                src = flatten(src)
            except Exception:   # not flat-able: too damaged for the flattener, which is no part of the language
                pass
        began = time.monotonic()
        try:
            for run in (ref.outcome, ref.test_all):
                ref.LATE[:] = [time.monotonic() + .05]
                got = run(src)
                kinds[got[0].split()[0]] = kinds.get(got[0].split()[0], 0) + 1
        except Exception as e:
            bad += 1
            if bad < 6:
                print(f'FAIL {type(e).__name__}: {e}\n{src}')
        slow = max(slow, time.monotonic() - began)
    del ref.LATE[:]
    print(f'{n - bad}/{n} damaged programs without a Python error; outcomes {kinds}; longest {slow:.2f} s')
    return bad


if __name__ == '__main__':
    if sys.argv[1:2] == ['--flat']:
        print(flatten(ref.text(sys.argv[2])), end='')
    elif sys.argv[1:2] == ['--with']:
        sys.exit(compare_compiled(sys.argv[2]) + long_blocks(sys.argv[2]) > 0)
    elif sys.argv[1:2] == ['--damage']:
        sys.exit(damage(int(sys.argv[2])) > 0)
    else:
        sys.exit(compare() + long_blocks() + std() > 0)
