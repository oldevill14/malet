#!/usr/bin/env python3
"""Tests of tools/explain.mlt. EXE is that program, compiled,
or the compiler that compiler/build.sh makes: then an executable counts as accepted, and so does the word limit.

Usage: explain.py EXE [ROUNDS [SEED]]
Every case of core/conformance* and ROUNDS programs with random damage: the exit code and the bytes must be
those of core/ref.py (for an accepted program: the word accepted). The valid programs are damaged as they are and
with their blocks flat; the damage reaches steps, brackets at the ends of lines and declarations, and names too.
"""
import glob, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [os.path.join(HERE, 'core'), os.path.join(HERE, 'tests')]
import ref
from form import flatten

sys.setrecursionlimit(20000)
EXE = os.path.abspath(sys.argv[1])
ROUNDS = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 1


def wanted(data):
    """What ref.py says of the program, without running it; None when it is too deep for ref.py."""
    ref.start()
    try:
        ref.check(ref.read(data.decode('utf-8', 'surrogateescape')))
        return 0, b'accepted\n'
    except ref.Reject as e:
        return 2, ('\n'.join(e.lines) + '\n').encode('utf-8', 'surrogateescape')
    except RecursionError:
        return None


def said(data):
    p = subprocess.run([EXE], input=data, capture_output=True)
    if p.stdout[:4] == b'\xcf\xfa\xed\xfe' and p.returncode == 0 or (p.returncode, p.stdout, p.stderr) == (2, b'', b'limit'):
        return 0, b'accepted\n'
    return p.returncode, p.stdout + p.stderr


def compare(name, programs, show=6):
    """Prints how many agree; gives the number of wrong answers."""
    good, bad, deep = 0, [], 0
    with ThreadPoolExecutor(1) as pool:
        for data, got in zip(programs, pool.map(said, programs)):
            want = wanted(data)
            if want is None:
                deep += 1
                continue
            if got == want:
                good += 1
            else:
                bad.append((data, want, got))
    print(f'{name}: {good}/{len(programs)} agree, {len(bad)} wrong' + f', {deep} too deep for ref.py' * (deep > 0), flush=True)
    seen = set()
    for data, want, got in bad:
        a, b = want[1].split(b'\n'), got[1].split(b'\n')
        k = (tuple(a[1:2]), re.sub(rb'[0-9]+', b'', b''.join(b[1:2])))
        if k in seen or len(seen) == show:
            continue
        seen.add(k)
        with open(f'/tmp/explain-{SEED}-{len(seen)}.mlt', 'wb') as f:
            f.write(data)
        print(f'  /tmp/explain-{SEED}-{len(seen)}.mlt exit {got[0]}')
        for x, y in zip(a + [b''] * 9, (b + [b''] * 9)[:max(len(a), len(b))]):
            if x != y:
                print('   want', x.decode('utf-8', 'replace')[:260], '\n   got ', y.decode('utf-8', 'replace')[:260])
    return len(bad)


TOKEN = re.compile(rb'\s+|[()]|"[^"]*"|[^\s()"]+')
TYPES = [b'int', b'bool', b'seq', b'raw', b'actor', b'files', b'store', b'(opt int)', b'(seq seq)', b'(res int)', b'(map int seq)', b'Fault', b'(seq int)',
         b'clock', b'random', b'net', b'post', b'gate', b'term', b'(opt actor)', b'(res actor)', b'(res raw)', b'(seq actor)', b'(seq Entry)', b'Event', b'Entry']
NUMBERS = [b'0', b'-1', b'007', b'+5', b'0x1F', b'9223372036854775808', b'-9223372036854775808', b'0xffffffffffffffff', b'1a']
VALUES = [b'0', b'true', b'""', b'(Some 1)', b'(None int)', b'(Ok 1)', b'(Err int (Fault (code 1) (what "")))', b'(Fault (code 1) (what ""))', b'(empty (seq seq))',
          b'(empty (map int int))', b'(Tick (now 1))', b'(let v (Ok 1) 2)', b'(try v (Ok 1) v)', b'(loop v 0 1 ((w 0)) (next w) 1)', b'(match (Some 1) ((Some v) v) ((None) 0))',
          b'(fake raw "a")', b'(fake actor "a")', b'(None actor)', b'(par p 0 2 p)']
WRAPS = [b'(par p 0 1 %s)', b'(par p 0 %s p)', b'(narrow %s "a/")', b'(narrow %s "https://a.example/")', b'(fake raw %s)', b'(fake actor %s)', b'(stopped %s)', b'(acted %s)',
         b'(failed %s)', b'(Some %s)', b'(do %s now)', b'(do %s read "a")', b'(do %s append 1 2 3)', b'(get %s name)', b'(let p %s 1)', b'(let p 1 %s)', b'(compare %s %s)', b'(if true %s %s)']
TEXTS = [b'""', b'"a', b'"\\0a"', b'"\\41"', b'"\\c3\\a9"', b'"\t"', b'"x"y', '"\u0e01\u200b"'.encode(), b'"\xff"', b'"\\zz"']


def damaged(source, words, r):
    toks = TOKEN.findall(source)
    for _ in range(1 if r.random() < .8 else 2):
        real = [i for i, t in enumerate(toks) if t.strip()]
        if not real:
            break
        i, k = r.choice(real), r.randrange(17)
        if k == 0: toks[i] = b' '
        elif k == 1: toks[i] += b' ' + toks[i]
        elif k == 2:
            j = r.choice(real)
            toks[i], toks[j] = toks[j], toks[i]
        elif k == 3: toks[i] = r.choice(words)
        elif k == 4: toks[i] = r.choice([b'(', b')'])
        elif k == 5: toks[i] = r.choice(TYPES)
        elif k == 6: toks[i] = r.choice(NUMBERS + TEXTS)
        elif k > 10:   # inside one form: another name of the program, or one part put in place of, beside or without another
            names = [t for t in toks if t.strip() and t[:1] not in b'()"']
            if k == 11:
                toks[i] = r.choice(names or words)
                continue
            opens = [j for j in real if toks[j] == b'(']
            if not opens:
                continue
            a = b = r.choice(opens)
            kids, d = [], 0
            while b + 1 < len(toks):
                b += 1
                if d == 0 and toks[b].strip() and toks[b] != b')':
                    kids.append(b)
                d += (toks[b] == b'(') - (toks[b] == b')')
                if d < 0:
                    break
            if not kids or d >= 0:
                continue
            ends = [b''.join(toks[x:y]) for x, y in zip(kids, kids[1:] + [b])]
            j, m = r.randrange(len(ends)), r.randrange(len(ends))
            if k == 12: ends[j], ends[m] = ends[m] + b' ', ends[j] + b' '
            elif k == 13: ends[j:j + 1] = [] if r.random() < .5 else [ends[j] + b' ', ends[j]]
            elif k == 14: ends[j] = r.choice(VALUES) + b' '
            else: ends[j] = r.choice(WRAPS).replace(b'%s', ends[j]) + b' '
            toks[kids[0]:b] = ends
        else:   # a whole form: drop it, double it, or put it in another place
            opens = [j for j in real if toks[j] == b'(']
            if not opens:
                continue
            def form():
                a, d = r.choice(opens), 0
                for b in range(a, len(toks)):
                    d += (toks[b] == b'(') - (toks[b] == b')')
                    if not d:
                        break
                return a, b + 1
            a, b = form()
            if k == 7:
                toks[a:b] = [] if r.random() < .5 else toks[a:b] + [b' '] + toks[a:b]
            else:
                c, d = form()
                toks[a:b] = toks[c:d]
    return b''.join(toks)


NAMES = [b'next', b'let', b'done', b'try', b'int', b'at', b'raw', b'map', b'fn', b'Some', b'loop', b'clock', b'get', b'file', b'fake', b'result', b'requires', b'true', b'_', b'main', b'Event']


def reshaped(source, r):
    """Damage to what blocks are made of: the ) at the end of a line or a declaration, one name everywhere, or the steps of one form."""
    k = r.randrange(8)
    if k < 3:
        ends = [m.start() for m in re.finditer(rb'\n\(' if k else rb'\n', source)] + [len(source.rstrip())]
        i = r.choice(ends)
        if r.random() < .5:
            return source[:i] + r.choice([b')', b')', b'))', b')))', b'(', b' x', b' (x)']) + source[i:]
        return re.sub(rb'\){1,%d}$' % r.randint(1, 3), b'', source[:i]) + source[i:]
    if k == 3:
        old = r.choice(re.findall(rb'\((?:let|try|loop|par|check) ([^\s()"]+)|\(\(?([a-z]\w*) [\w(]', source) or [(b'x', b'')])
        return re.sub(rb'(?<![^\s()])%s(?![^\s()])' % re.escape(old[0] or old[1]), r.choice(NAMES), source)
    toks = TOKEN.findall(source)
    at = r.choice([i for i in range(1, len(toks)) if toks[i - 1] == b'(' and toks[i] in (b'let', b'done', b'try', b'next')] or [0]) - 1
    if at < 0:
        return source
    a, d = at, 0   # the parts from this step to the end of the form around it
    parts, part = [], []
    for t in toks[a:]:
        d += (t == b'(') - (t == b')')
        if d < 0:
            break
        part.append(t)
        if d == 0 and t.strip():
            parts.append(b''.join(part) + b' ')
            part = []
    size = len(b''.join(toks[:a])), len(b''.join(parts)) - len(parts)
    before, after = source[:size[0]], source[sum(size):]
    j = r.randrange(len(parts))
    one = parts[0].strip()
    if k == 4: parts[:1] = [] if r.random() < .5 else [parts[0], parts[0]]
    elif k == 5: parts[0], parts[j] = parts[j], parts[0]
    elif k == 6: parts.append(parts.pop(0))
    else:
        parts[0] = r.choice([re.sub(rb'^\(\w+', b'(' + r.choice([b'let', b'done', b'try', b'next', b'if', b'ensures']), one), one[:-1], one + b')', one[1:-1], b'(' + one + b')',
                             one[:-1] + b' ' + b' '.join(parts[1:]) + b')', b'(let zz (Ok 1)) ' + one, b'(try zz (Ok 1)) ' + one, b'(done true 1) ' + one, b'(done false (Ok 1)) ' + one, b'1 ' + one]) + b' '
    return before + b''.join(parts) + after


CAPS = ['files', 'clock', 'random', 'net', 'post', 'store', 'gate', 'term']
PIECES = ['https://', 'a.example', '/', '/', 'v1/', 'a/', '.', '..', ':', ':80/', '%2e', '%2F', '%5C', '%41', '?', '#', 'A', '[::1]', '-', ' ', '\\5c', '\\00', '\u0e01', '\\ff', 'x+y://', '_', '//']
LINES = [('files', '(do %s read "a")', '(res raw)'), ('files', '(do %s list "a")', '(res (seq seq))'), ('files', '(do %s create w "a" "b")', '(res int)'),
         ('files', '(do %s replace w "a" "b")', '(res int)'), ('clock', '(do %s now)', 'int'), ('random', '(do %s bytes 3)', 'seq'), ('net', '(do %s fetch w "a" "b" 5)', '(res raw)'),
         ('post', '(do %s reply 1 "a")', 'bool'), ('post', '(do %s ask w 1 "a" "b" 5)', 'int'), ('store', '(do %s append w "a" "b")', '(res int)'), ('store', '(do %s save w "a")', '(res int)'),
         ('store', '(do %s erase w 1)', '(res int)'), ('store', '(do %s read 1 2)', '(res (seq Entry))'), ('store', '(do %s size)', 'int'), ('store', '(do %s saved)', 'int'), ('gate', '(do %s actor "a")', 'actor'),
         ('term', '(do %s line w)', '(res raw)'), ('term', '(do %s say w "a")', '(res int)')]


def acting(r):
    """A small program about capabilities: the start of a service, a main, one action, a narrow, or a test."""
    def params(most, odd=.1):
        return ' '.join(f'({r.choice("abcdw") if r.random() < odd else "pqrstuv"[i]} {r.choice(CAPS) if r.random() > odd else r.choice(TYPES).decode()})' for i in range(r.randrange(most + 1)))
    kind = r.randrange(5)
    if kind == 0:
        state = r.choice(['int', 'int', 'S', 'S', '(res int)', '(opt actor)', 'seq', 'raw'])
        start, turn = r.choice([state, state, f'(res {state})', 'int']), r.choice([state] * 5 + ['int'])
        value = {'int': '1', 'S': '(S (n 1))', '(res int)': '(Ok 1)', '(opt actor)': '(None actor)', 'seq': '""', '(res S)': '(Ok (S (n 1)))', '(res seq)': '(Ok "")',
                 '(res (res int))': '(Ok (Ok 1))', '(res (opt actor))': '(Ok (None actor))', 'raw': 'z', '(res raw)': '(Ok z)'}
        parts = []
        if r.random() < .95: parts.append(f'(fn start ({params(3, .05)}) {start} (ensures true) {value[start]})\n')
        event = r.choice(['Event'] * 9 + ['int'])
        parts.append(f'(fn turn ((z {state}) (e {event}) {params(3, .05)}) {turn} (ensures true) {value[turn]})\n')
        if r.random() < .1: parts.append('(fn main () int (ensures true) 0)\n')
        if r.random() < .3: parts.append('(test x ((c (fake clock 1))) (= 1 (start)))\n')
        r.shuffle(parts)
        out = '(data S (S (n int)))\n' + ''.join(parts)
    elif kind == 1:
        out = f'(fn main ({params(4)}) {r.choice(["(res int)"] * 4 + ["int", "seq", "(res bool)"])} (ensures true) (Ok 1))\n'
    elif kind == 2:
        word, form, t = r.choice(LINES)
        cap = word if r.random() < .9 else r.choice(CAPS)
        if r.random() < .1: t = r.choice(LINES)[2]
        out = f'(fn f ((c {cap}) (w {"actor" if r.random() < .95 else "seq"})) {t} (ensures true) {form % "c"})\n(fn main () int (ensures true) 0)\n'
        if r.random() < .5: out = damaged(out.encode(), [b'c', b'w', b'1', b'"a"', b'read', b'append', b'actor', b'line', b'say'], r).decode('utf-8', 'surrogateescape')
    elif kind == 3:
        def text(): return '"' + ''.join(r.choice(PIECES) for _ in range(r.randrange(6))) + '"'
        cap = r.choice(['net', 'net', 'files', 'files', 'clock'])
        good = ['"https://a.example/"', '"http://[::1]:80/a/"', '"a/b/"', 'K']
        one = f'(narrow c {r.choice(good + [text()] * 4)})'
        if r.random() < .5: one = f'(narrow {one} {r.choice(["K"] + [text()] * 3)})'
        out = f'(const K {r.choice(good[:3] + [text(), "1"])})\n(fn g ((c {cap})) int (ensures true) 1)\n(fn f ((c {cap}) (w actor)) int (ensures true) (g {one}))\n(fn main () int (ensures true) 0)\n'
    else:
        needs = {'files': ' (empty (map seq seq))', 'net': ' (empty (map seq seq))', 'clock': ' 1', 'random': ' 1', 'term': ' "a"'}
        fakes = ' '.join(f'({"abcdefg"[i]} (fake {w}{needs.get(w, "") if r.random() < .93 else r.choice(["", " 1", " true"])}))' for i, w in enumerate(r.sample(CAPS, r.randrange(4))))
        body = r.choice(['(failed a)', '(= (len (acted a)) 0)', '(stopped (do a now))', '(= 0 (do a now))', '(= 0 (compare (get (fake actor "x") name) "x"))',
                         '(check z (fake raw "a") true true false)', '(match (do a read "x") ((Ok _) true) ((Err _) false))', '1', 'a'])
        out = f'(test t ({fakes}) {body})\n(fn main () int (ensures true) 0)\n'
    return (damaged(out.encode('utf-8', 'surrogateescape'), [b'files', b'net', b'fake', b'a', b'1'], r) if r.random() < .3 else out.encode('utf-8', 'surrogateescape'))


# places that damage seldom makes: names that are free in a place for a capability, a test and a capability in another file
HEAD = '(fn g () int (ensures true) 1)\n(test u () true)\n(fn h ((c clock)) int (ensures true) 1)\n(fn f ((c clock) (w actor)) int (ensures true) %s)\n(fn main () int (ensures true) 0)\n'
EDGES = [HEAD % e for e in (
    '(h (let g 1 g))', '(do (let u 1 u) now)', '(let u 1 (let u 2 u))', '(do c now:n|random.bytes)',
    '(len (par p 0 1 (h (narrow c "a"))))', '(len (par p 0 1 (len (get w nam))))', '(len (par p 0 1 (len (get w name))))', '(let v (par p 0 1 1) (do c now))')] + [
    '(file a)\n(export f)\n(test t () true)\n(fn f ((d files)) (res raw) (ensures true) (do d read "a"))\n(file b)\n(use a)\n' + e for e in (
    '(fn main ((d files)) (res int) (ensures true) (match (a.f (narrow d "x/")) ((Ok _) (Ok 1)) ((Err e) (Err int e))))\n', '(fn t () int (ensures true) (a.f 1))\n', '(test t () true)\n')]


MAIN = '(fn main () int (ensures true) %s)\n'
EDGES += [')' + MAIN % 1, '\n)\n' + MAIN % 1, MAIN % 1 + ')))\n)', MAIN % 1 + ') x', '(file a))\n(file b)\n' + MAIN % 1, '(file a)\n(const K 1)))\n(file b)\n' + MAIN % 1, '(file a)\n)(const K 1)\n(file b)\n' + MAIN % 1,
          '(file a)\n(const K (\n(file b)\n' + MAIN % 1 + '))', '(x))\n' + MAIN % 1, '(const K 1) (x))\n' + MAIN % 1, '(use a))\n(const K 1) y)\n' + MAIN % 1, '', ')', '(', 'x', '(const', '(const K 1))) (const', '(fn (', '()', '())'] + [MAIN % e for e in (
    '(loop i 0 1 ((next 0)) (let let next) (next let) (+ next let))', '(loop i 0 1 ((a 0)) (let b 1) (let c b (done true c (next a))) c)', '(loop i 0 1 ((a 0)) (let b 1 (let c b) (next a) 3) 4)',
    '(loop i 0 1 ((a 0)) (let b 1 (let c b) (if true a a)) (next a))', '(loop i 0 1 ((a 0)) (if true a a) (next a) i)', '(loop i 0 1 ((a 0)) (next a) (loop j 0 1 ((c 0)) (next c) (+ i j)))',
    '(loop i 0 1 ((a 0)) (let result 1) (next a) result)', '(let r (Ok 1)) (try v (Ok 1)) 1', '(let r (Ok 1)) (done true 1) false', '(let r (Ok 1)) (+ 1 true)', '(let _ 1) _', '(let a 1 (try b (Ok 1)) (Ok b))',
    '(+ 1 (let a 1 (done true 1) 2))', '(+ 1 (try a (Ok 1) (done true (Ok 1)) (Ok 2)))', '(done true 1 2)', '(done true)', '(let a)', '(next 1)', '(loop i 0 1 ((a 0)) (done true 1 2 3) (next a))', '(loop i 0 1 ((a 0)) (let a 1) (let c 1))',
    '(loop i 0 1 ((a 0)) (next a) a)', '(match (None int) ((None) 1) ((Some v) v))', '(match (None int) ((None) 1) ((None) 1))', '(and true)', '(let loop 1) (len (par p 0 1 (let q p) (done true 1) q))', '(par p 0 1)',
    '(match (Some 1) ((Some v) (done true 1) (done true false) 2) ((None) 1))', '(match (Some 1) ((Some v) (try a (Ok 1)) (done true 1) (Ok 2)) ((None) (Ok 1)))', '(match (Some 1) ((Some v) (done true 1) (try a (Ok 1)) (Ok 2)) ((None) 1))',
    '(loop i 0 1 ((a 0)) (next a) (done true (Ok 1)) (try b (Ok a)) (done true false) (Ok b))', '(let a 1) (requires true) a')] + [
    '(fn main ((r raw)) seq (ensures true) ' + e for e in ('(let a 1) (done true (refuse "")) "")\n', '(check b r true (refuse b) (loop i 0 1 ((a "")) (done true (refuse a)) (next a))))\n')] + [
    '(fn f () (res seq) (ensures true) (try a (Ok 1)) (refuse ""))\n' + MAIN % 1, '(data D (D (next int) (fn int) (f int) (f int)))\n' + MAIN % 1, '(data D (D (next int) (fn int)))\n' + MAIN % '(get (D (fn 1) (next 2)) next)', '(data D (D (a int) (b int)))\n' + MAIN % '(get (with (D (b 1) (a 2)) (b 1) (a true)) a)']


def contents(path):
    with open(path, 'rb') as f:
        return f.read()


def main():
    wrong = 0
    rejected = accepted = 0
    good = []
    for folder in sorted(glob.glob(os.path.join(HERE, 'core', 'conformance*'))):
        names = [(n, w) for n, w in ref.cases(folder)]
        wrong += compare(os.path.basename(folder), [contents(os.path.join(folder, n)) for n, _ in names])
        good += [contents(os.path.join(folder, n)) for n, w in names if w != 'reject']
    wrong += compare('edges', [e.encode() for e in EDGES])
    manual = open(os.path.join(HERE, 'docs', '05-manual.md'), 'rb').read()
    good += [b + b'\n' for b in re.findall(rb'```mlt\n(.*?)\n```', manual, re.S)] * 3
    for path in glob.glob(os.path.join(HERE, 'std', '*.mlt')) + glob.glob(os.path.join(HERE, 'tests', '**', '*.mlt'), recursive=True):
        root = HERE
        try:
            good.append(ref.bundle(root, os.path.relpath(path, root)[:-4]).encode())
        except Exception:
            good.append(contents(path))
    good = [g for g in good if len(g) < 40000]
    good += [flatten(g.decode('utf-8', 'surrogateescape')).encode('utf-8', 'surrogateescape') for g in good if wanted(g) == (0, b'accepted\n')]
    words = sorted({t for g in good for t in TOKEN.findall(g) if t.strip() and len(t) < 30})
    r = random.Random(SEED)
    rest = ROUNDS
    while rest > 0:
        n = min(rest, 5000)
        wrong += compare(f'damaged, seed {SEED}, {ROUNDS - rest + n} of {ROUNDS}', [acting(r) if r.random() < .2 else reshaped(r.choice(good), r) if r.random() < .5 else damaged(r.choice(good), words, r) for _ in range(n)])
        rest -= n
    sys.exit(1 if wrong else 0)


main()
