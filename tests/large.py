#!/usr/bin/env python3
"""Programs with much code, and sources that are large and wrong. EXE is the compiler, compiled.

Usage: large.py EXE
Programs of 0.9 to 5 MB of code, many functions with constants: the value, and stops in the first function, the last
one, main, and in the bytes that go out or are refused; the same with a main that has capabilities and as a service.
Then a constant of 1.2 MB, a function too long for its branches, which is a limit, and hostile sources: reject or limit.
"""
import os, random, re, subprocess, sys, tempfile, time, urllib.error, urllib.request

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.abspath(sys.argv[1])
TMP = tempfile.mkdtemp()
STEPS = 40
wrong = 0


def check(name, got, want):
    global wrong
    if got != want:
        wrong += 1
        print(f'WRONG {name}\n  want {str(want)[:300]}\n  got  {str(got)[:300]}')


def function(k):
    """fK of a: a stop when a is 7."""
    lines = [f'(fn f{k} ((a int)) int (ensures true)', f'  (let s "constant number {k} of f")', f'  (let x0 (at s (+ a 9)))']
    lines += [f'  (let x{i + 1} (% (+ (* x{i} {k + i + 3}) {(k + 1) * 10 ** 10 + i}) 1000003))' for i in range(STEPS)]
    return '\n'.join(lines + [f'  (/ x{STEPS} (- a 7)){")" if k == 0 else ""}'] + ([f'  )'] if k else [])) + '\n'


def value(k, a):
    x = ord(f'constant number {k} of f'[a + 9])
    for i in range(STEPS):
        x = (x * (k + i + 3) + (k + 1) * 10 ** 10 + i) % 1000003
    return x // (a - 7) if a > 7 else -(x // (7 - a))


def program(n, tail):
    return ''.join(function(k) for k in range(n)) + total(n) + tail


def total(n):
    return '(fn all ((a int)) int (ensures true)\n' + '\n'.join(f'  (let t{k} (+ {f"t{k - 1}" if k else 0} (f{k} a)))' for k in range(n)) + f'\n  t{n - 1})\n'


def compiled(name, source):
    p = subprocess.run([EXE], input=source.encode(), capture_output=True)
    if p.returncode:
        return p.returncode, p.stdout + p.stderr
    path = os.path.join(TMP, name)
    with open(path, 'wb') as f:
        f.write(p.stdout)
    os.chmod(path, 0o755)
    return path, len(p.stdout)


def where(source, text, owner):
    i = source.index(text)
    return f'{source.count(chr(10), 0, i) + 1}:{i - source.rfind(chr(10), 0, i)} {owner}'


def stopped(source, what, text, owner):
    return f'stop\nwhat: {what}\nwhere: {where(source, text, owner)}\n'.encode()


PURE = '''(fn pick ((m int) (last int)) int (ensures true)
  (if (= m 0) (all 1) (if (= m 1) (f0 7) (if (= m 2) (LAST 7) (/ 5 (- m 5))))))
(fn main ((in raw)) seq (ensures true)
  (check s in true)
  (let m (- (at s 0) 48))
  (if (= m 3) (push "ab" 300)
  (if (= m 4) (refuse (push "cd" 301))
  (if (= (pick m 0) WANT) "right" "wrong"))))
'''.replace('(check s in true)\n', '(check s in true "")\n')
ACTS = '''(fn main ((me term) (by actor)) (res int) (ensures true)
  (try typed (do me line by))
  (let m (check s typed (> (len s) 0) (- (at s 0) 48) 9))
  (let v (if (= m 0) (all 1) (if (= m 1) (f0 7) (LAST 7))))
  (do me say by (if (= v WANT) "right" "wrong")))
'''
SERVES = '''(fn start () int (ensures true) 0)
(fn turn ((n int) (ev Event) (out post)) int (ensures true)
  (match ev
    ((Request id body)
      (let m (check s body (> (len s) 5) (- (at s 5) 48) 9))
      (let v (if (= m 0) (all 1) (if (= m 1) (f0 7) (LAST 7))))
      (let sent (do out reply id (if (= v WANT) "200 text\\0aright" "200 text\\0awrong")))
      (+ n 1))
    ((Answer _ _) n) ((Tick _) n)))
'''


def filled(tail, n):
    return tail.replace('LAST', f'f{n - 1}').replace('WANT', str(sum(value(k, 1) for k in range(n))))


def run(path, data, *more):
    p = subprocess.run([path, *more], input=data, capture_output=True, timeout=60)
    return p.returncode, p.stdout, p.stderr


def pure(n):
    source = program(n, filled(PURE, n))
    began = time.time()
    path, size = compiled(f'pure{n}', source)
    took = time.time() - began
    if not isinstance(path, str):
        return check(f'{n} functions', size, 'a program')
    check(f'{n} signature', subprocess.run(['codesign', '--verify', path], capture_output=True).returncode, 0)
    check(f'{n} value', run(path, b'0'), (0, b'right', b''))
    last = '(/ x%d (- a 7))' % STEPS
    check(f'{n} first', run(path, b'1'), (1, b'', stopped(source, 'divide-by-zero', last, 'f0 body')))
    tail = source.index(f'(fn f{n - 1} ')
    lines = source.count('\n', 0, tail) + STEPS + 4
    check(f'{n} last', run(path, b'2'), (1, b'', f'stop\nwhat: divide-by-zero\nwhere: {lines}:3 f{n - 1} body\n'.encode()))
    check(f'{n} pick', run(path, b'5'), (1, b'', stopped(source, 'divide-by-zero', '(/ 5 (- m 5))', 'pick body')))
    check(f'{n} empty', run(path, b''), (1, b'', stopped(source, 'index-outside', '(at s 0)', 'main body')))
    code, out, err = run(path, b'3')
    check(f'{n} not a byte', (code, out, err.split(b'\n')[:2], b' main body' in err), (1, b'', [b'stop', b'what: not-a-byte'], True))
    code, out, err = run(path, b'4')
    check(f'{n} refused, not a byte', (code, out, err.split(b'\n')[:2], b' main body' in err), (1, b'', [b'stop', b'what: not-a-byte'], True))
    print(f'{n} functions: {size} bytes, compiled in {took:.2f} s', flush=True)


def acts(n):
    path, size = compiled(f'acts{n}', program(n, filled(ACTS, n)))
    if not isinstance(path, str):
        return check(f'acts {n}', size, 'a program')
    grants = ['--grant', 'me=term', '--grant', 'by=ann']
    code, out, err = run(path, b'0\n', *grants)
    check(f'acts {n} value', (code, b'right' in out, err), (0, True, b''))
    for m, f in ((b'1\n', 'f0'), (b'2\n', f'f{n - 1}')):
        code, out, err = run(path, m, *grants)
        check(f'acts {n} stop in {f}', (code, re.sub(rb'[0-9]+:[0-9]+', b'L', err)), (1, f'stop\nwhat: divide-by-zero\nwhere: L {f} body\n'.encode()))
    print(f'{n} functions, main with capabilities: {size} bytes', flush=True)


def serves(n):
    path, size = compiled(f'serves{n}', program(n, filled(SERVES, n)))
    if not isinstance(path, str):
        return check(f'serves {n}', size, 'a program')
    p = subprocess.Popen([path, '--grant', 'out=0'], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        port = p.stdout.readline().decode().rsplit(':', 1)[1].strip()

        def ask(m):
            try:
                return urllib.request.urlopen(f'http://127.0.0.1:{port}/{m}', timeout=20).read()
            except urllib.error.HTTPError as e:
                return e.code
        check(f'serves {n}', [ask(m) for m in (0, 1, 2, 0)], [b'right', 500, 500, b'right'])
    finally:
        p.terminate()
    err = p.communicate()[1]
    check(f'serves {n} stops', re.findall(rb'what: (\S+)\nwhere: \S+ (\S+) body', err), [(b'divide-by-zero', b'f0'), (b'divide-by-zero', f'f{n - 1}'.encode())])
    print(f'{n} functions, a service: {size} bytes', flush=True)


def main():
    each = (compiled('two', program(200, filled(PURE, 200)))[1] - compiled('one', program(100, filled(PURE, 100)))[1]) / 100
    for size in (0.9, 1.0, 1.02, 1.04, 1.06, 1.1, 2.5, 5):
        pure(round(size * 1e6 / each))
    for size in (0.9, 1.1, 2.5):
        acts(round(size * 1e6 / each))
        serves(round(size * 1e6 / each))

    text = ('0123456789' * 30001)[:300007]
    source = f'(fn main ((in raw)) seq (ensures true)\n  (check s in true "")\n  (let t "{text}")\n  (let c (at t (+ 300000 (len s))))\n  (if (= c 55) (push "" 256) (push "" c)))\n'
    path, _ = compiled('constant', source)
    check('large constant', run(path, b'abcd'), (0, b'4', b''))
    code, out, err = run(path, b'1234567')
    check('large constant, index', err, stopped(source, 'index-outside', '(at t ', 'main body'))
    source = source.replace('55', '51')
    path, _ = compiled('constant', source)
    code, out, err = run(path, b'abc')
    check('large constant, not a byte', (code, out, err.split(b'\n')[:2]), (1, b'', [b'stop', b'what: not-a-byte']))

    steps = '\n'.join(f'(let x{i + 1} (% (+ (* x{i} 7) {10 ** 12 + i}) 1000003))' for i in range(40000))
    check('one long function', compiled('long', f'(fn main () int (ensures true) (let x0 1)\n{steps}\nx40000)'), (2, b'limit'))

    r = random.Random(1)
    with open(os.path.join(HERE, 'compiler', 'compiler.mlt'), 'rb') as f:
        real = f.read()
    body = b'(fn main () int (ensures true) %s)'
    hostile = {'open': b'(' * 200000, 'closed': b')' * 200000, 'text without end': b'"' + b'a' * 10 ** 6, 'zeros': bytes(10 ** 5), 'nothing': b'', 'blanks': b' ' * 10 ** 6,
               'deep': body % (b'(+ 1 ' * 100000 + b'x' + b')' * 100000), 'deep and open': body % (b'(+ 1 ' * 100000), 'deep if': body % (b'(if true ' * 50000 + b'x' + b' 1)' * 50000),
               'deep let': body % (b''.join(b'(let v%d 1 ' % i for i in range(20000)) + b'x' + b')' * 20000), 'long name': body % (b'x' * 10 ** 6), 'long number': body % (b'9' * 10 ** 6),
               'many names': b' '.join(b'n%d' % i for i in range(200000)), 'deep type': b'(fn f ((a ' + b'(seq ' * 50000 + b'int' + b')' * 50000 + b')) int (ensures true) x)',
               'noise': r.randbytes(10 ** 5), 'large and wrong': real.replace(b'(refuse "reject")', b'(refuse nothing)'), 'marks': 'ก'.encode() * 10 ** 5}
    for i in range(12):
        at = r.randrange(len(real))
        hostile[f'cut at {at}'] = real[:at]
        hostile[f'without {at}'] = real[:at] + real[at + r.randrange(1, 200):]
        hostile[f'byte at {at}'] = real[:at] + r.randbytes(1) + real[at + 1:]
    asked = 0
    for name, source in hostile.items():
        p = subprocess.run([EXE], input=source, capture_output=True)
        if p.returncode == 0 and re.match(rb'(without|byte)', name.encode()):
            continue   # the damage hit a remark or a blank
        asked += 1
        check(f'hostile: {name}', (p.returncode, p.stdout, p.stderr[:6].strip() in (b'reject', b'limit')), (2, b'', True))
    print(f'{asked} hostile sources, {wrong} wrong answers in all')
    sys.exit(1 if wrong else 0)


main()
