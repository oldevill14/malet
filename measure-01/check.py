#!/usr/bin/env python3
"""Temporary checker for measurement 01 (form A vs form B). NOT in the seed lineage.

Usage: check.py DIR ka|kb      run the ten tasks found in DIR
       check.py --selftest     check the checker itself

shortcut: types are checked while a program runs, not before it runs; nothing is proved.
Replace with the real checker once the language has one.
"""
import math, os, re, signal, sys

LIM = 2 ** 63
ARITH, CMP, EQ = {'+', '-', '*', '/', '%'}, {'<', '<=', '>', '>='}, {'=', '!='}
NAME = re.compile(r'[A-Za-z_]\w*')
RESERVED = {'fn', 'requires', 'ensures', 'let', 'loop', 'from', 'to', 'with', 'next', 'end', 'return',
            'if', 'then', 'else', 'and', 'or', 'not', 'true', 'false', 'result', 'int', 'bool'}


class Err(Exception):
    """A fault in the checked program (not in this checker)."""


def name_ok(t):
    if not isinstance(t, str) or not NAME.fullmatch(t) or t in RESERVED:
        raise Err(f'bad name: {t}')
    return t


# ---------- running ----------

def bind(env, name, val):
    if name in env:
        raise Err(f'name defined twice: {name}')
    e = dict(env)
    e[name] = val
    return e


def want(v, ty, what):
    if ty not in ('int', 'bool'):
        raise Err(f'unknown type: {ty}')
    if type(v) is not (int if ty == 'int' else bool):
        raise Err(f'{what} is not {ty}')


def ev(e, env, fns):
    t = e[0]
    if t in ('int', 'bool'):
        return e[1]
    if t == 'var':
        if e[1] not in env:
            raise Err(f'unknown name: {e[1]}')
        return env[e[1]]
    if t == 'op':
        op, args = e[1], e[2]
        if op in ('and', 'or'):
            a = ev(args[0], env, fns)
            want(a, 'bool', op)
            if a == (op == 'or'):
                return a
            b = ev(args[1], env, fns)
            want(b, 'bool', op)
            return b
        if op == 'not':
            a = ev(args[0], env, fns)
            want(a, 'bool', op)
            return not a
        a, b = ev(args[0], env, fns), ev(args[1], env, fns)
        if op in EQ:
            if type(a) is not type(b) or type(a) not in (int, bool):
                raise Err(f'{op} needs two ints or two bools')
            return (a == b) == (op == '=')
        want(a, 'int', op)
        want(b, 'int', op)
        if op in CMP:
            return {'<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b}[op]
        if op in '/%':
            if b == 0:
                raise Err('divide by zero')
            q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
            r = q if op == '/' else a - b * q
        else:
            r = a + b if op == '+' else a - b if op == '-' else a * b
        if not -LIM <= r < LIM:
            raise Err('overflow')
        return r
    if t == 'if':
        c = ev(e[1], env, fns)
        want(c, 'bool', 'if condition')
        return ev(e[2] if c else e[3], env, fns)
    if t == 'let':
        return ev(e[3], bind(env, e[1], ev(e[2], env, fns)), fns)
    if t == 'call':
        return call(fns, e[1], [ev(a, env, fns) for a in e[2]])
    if t == 'next':
        vals = tuple(ev(a, env, fns) for a in e[1])
        for v in vals:
            if type(v) not in (int, bool):
                raise Err('bad value in next')
        return vals
    if t == 'loop':
        _, var, lo, hi, accs, step, rest = e
        lo, hi = ev(lo, env, fns), ev(hi, env, fns)
        want(lo, 'int', 'loop start')
        want(hi, 'int', 'loop end')
        if hi - lo >= 20_000_000:
            raise Err('loop has more than 20 million rounds (limit of this checker)')
        vals = [ev(init, env, fns) for _, init in accs]
        for v in vals:
            if type(v) not in (int, bool):
                raise Err('bad accumulator start value')
        for i in range(lo, hi + 1):
            en = bind(env, var, i)
            for (n, _), v in zip(accs, vals):
                en = bind(en, n, v)
            r = ev(step, en, fns)
            if type(r) is not tuple or len(r) != len(vals):
                raise Err('next must give one value per accumulator')
            if [type(v) for v in r] != [type(v) for v in vals]:
                raise Err('accumulator changed type')
            vals = list(r)
        if rest is None:  # form A: the loop is worth its first accumulator
            return vals[0]
        en = env  # form B: accumulators stay visible after the loop
        for (n, _), v in zip(accs, vals):
            en = bind(en, n, v)
        return ev(rest, en, fns)
    raise AssertionError(f'checker bug: node {t}')


def call(fns, name, args):
    if name not in fns:
        raise Err(f'unknown function: {name}')
    f = fns[name]
    if len(args) != len(f['params']):
        raise Err(f'{name}: wrong number of arguments')
    env = {}
    for (p, ty), v in zip(f['params'], args):
        want(v, ty, f'{name}: argument {p}')
        env = bind(env, p, v)
    for r in f['requires']:
        if ev(r, env, f['fns']) is not True:
            raise Err(f'{name}: requires not true')
    res = ev(f['body'], env, f['fns'])
    want(res, f['ret'], f'{name}: returned value')
    en = bind(env, 'result', res)
    for r in f['ensures']:
        if ev(r, en, f['fns']) is not True:
            raise Err(f'{name}: ensures not true')
    return res


def build(defs):
    fns = {}
    if not defs:
        raise Err('no function in file')
    for d in defs:
        if d['name'] in fns:
            raise Err(f'function defined twice: {d["name"]}')
        if not d['ensures']:
            raise Err(f'{d["name"]}: no ensures')
        d['fns'] = dict(fns)  # only earlier functions are callable
        fns[d['name']] = d
    return fns


# ---------- form A ----------

def parse_a(src):
    toks = re.findall(r'[()]|[^\s()]+', src)
    pos = 0

    def read():
        nonlocal pos
        if pos >= len(toks):
            raise Err('unexpected end of file')
        t = toks[pos]
        pos += 1
        if t == ')':
            raise Err('unexpected )')
        if t != '(':
            return t
        out = []
        while True:
            if pos >= len(toks):
                raise Err('missing )')
            if toks[pos] == ')':
                pos += 1
                return out
            out.append(read())

    forms = []
    while pos < len(toks):
        forms.append(read())
    return [fn_a(f) for f in forms]


def fn_a(f):
    if not isinstance(f, list) or len(f) < 5 or f[0] != 'fn' or not isinstance(f[2], list):
        raise Err('expected (fn NAME (PARAMS) TYPE ... BODY)')
    params = []
    for p in f[2]:
        if not isinstance(p, list) or len(p) != 2:
            raise Err('parameter must be (NAME TYPE)')
        params.append((name_ok(p[0]), p[1]))
    req, ens = [], []
    for c in f[4:-1]:
        if not isinstance(c, list) or len(c) != 2 or c[0] not in ('requires', 'ensures'):
            raise Err('expected (requires EXPR) or (ensures EXPR) before the body')
        (req if c[0] == 'requires' else ens).append(ex_a(c[1], True))
    return dict(name=name_ok(f[1]), params=params, ret=f[3], requires=req, ensures=ens, body=ex_a(f[-1]))


def step_a(x):
    if isinstance(x, list) and x and x[0] == 'let' and len(x) == 4:
        return ('let', name_ok(x[1]), ex_a(x[2]), step_a(x[3]))
    if isinstance(x, list) and x and x[0] == 'next':
        return ('next', [ex_a(a) for a in x[1:]])
    raise Err('loop step must be (next ...), possibly inside let')


def ex_a(x, in_cond=False):
    if isinstance(x, str):
        if re.fullmatch(r'-?\d+', x):
            return ('int', int(x))
        if x in ('true', 'false'):
            return ('bool', x == 'true')
        if x == 'result' and in_cond:
            return ('var', x)
        return ('var', name_ok(x))
    if not x or not isinstance(x[0], str):
        raise Err('expected (word ...)')
    h, n = x[0], len(x) - 1
    sub = lambda y: ex_a(y, in_cond)

    def arity(k):
        if n != k:
            raise Err(f'{h} takes {k} parts, got {n}')

    if h in ARITH | CMP | EQ | {'and', 'or'}:
        arity(2)
        return ('op', h, [sub(x[1]), sub(x[2])])
    if h == 'not':
        arity(1)
        return ('op', h, [sub(x[1])])
    if h == 'if':
        arity(3)
        return ('if', sub(x[1]), sub(x[2]), sub(x[3]))
    if h == 'let':
        arity(3)
        return ('let', name_ok(x[1]), sub(x[2]), sub(x[3]))
    if h == 'loop':
        arity(5)
        if not isinstance(x[4], list) or not x[4]:
            raise Err('loop needs ((ACC INIT) ...)')
        accs = []
        for a in x[4]:
            if not isinstance(a, list) or len(a) != 2:
                raise Err('accumulator must be (NAME INIT)')
            accs.append((name_ok(a[0]), sub(a[1])))
        return ('loop', name_ok(x[1]), sub(x[2]), sub(x[3]), accs, step_a(x[5]), None)
    if h == 'next':
        raise Err('next outside a loop step')
    return ('call', name_ok(h), [sub(a) for a in x[1:]])


# ---------- form B ----------

TOK_B = re.compile(r'\d+|[A-Za-z_]\w*|->|==|!=|<=|>=|[-+*/%()<>=,:]')
CMP_B = {'==', '!=', '<', '<=', '>', '>='}


class P:
    """Reads one line of form B."""

    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, wanted=None):
        t = self.peek()
        if t is None or (wanted and t != wanted):
            raise Err(f'expected {wanted or "more"}, got {t or "end of line"}')
        self.i += 1
        return t

    def name(self):
        return name_ok(self.take())

    def end(self):
        if self.peek() is not None:
            raise Err(f'unexpected {self.peek()}')

    def expr(self):
        if self.peek() == 'if':
            self.take()
            c = self.expr()
            self.take('then')
            a = self.expr()
            self.take('else')
            return ('if', c, a, self.expr())
        return self.chain(('or',), lambda: self.chain(('and',), self.notx))

    def chain(self, ops, lower):
        left = lower()
        while self.peek() in ops:
            op = self.take()
            left = ('op', op, [left, lower()])
        return left

    def notx(self):
        if self.peek() == 'not':
            self.take()
            return ('op', 'not', [self.notx()])
        add = lambda: self.chain(('+', '-'), lambda: self.chain(('*', '/', '%'), self.unary))
        left = add()
        if self.peek() in CMP_B:
            op = self.take()
            left = ('op', '=' if op == '==' else op, [left, add()])
            if self.peek() in CMP_B:
                raise Err('comparisons cannot be chained')
        return left

    def unary(self):
        if self.peek() == '-':
            self.take()
            x = self.unary()
            return ('int', -x[1]) if x[0] == 'int' else ('op', '-', [('int', 0), x])
        t = self.take()
        if t.isdigit():
            return ('int', int(t))
        if t in ('true', 'false'):
            return ('bool', t == 'true')
        if t == '(':
            e = self.expr()
            self.take(')')
            return e
        if t == 'result' and self.cond:
            return ('var', t)
        name_ok(t)
        if self.peek() != '(':
            return ('var', t)
        self.take()
        args = []
        while self.peek() != ')':
            if args:
                self.take(',')
            args.append(self.expr())
        self.take()
        return ('call', t, args)

    cond = False


def parse_b(src):
    lines = []
    for raw in src.splitlines():
        if TOK_B.sub('', raw).strip():
            raise Err(f'cannot read line: {raw.strip()}')
        if raw.strip():
            lines.append(TOK_B.findall(raw))
    i = 0

    def nxt():
        nonlocal i
        if i >= len(lines):
            raise Err('unexpected end of file')
        i += 1
        return P(lines[i - 1])

    def close():
        p = nxt()
        p.take('end')
        p.end()

    def block(term):
        p = nxt()
        k = p.take()
        if k == 'let':
            n = p.name()
            p.take('=')
            e = p.expr()
            p.end()
            return ('let', n, e, block(term))
        if k == 'loop':
            var = p.name()
            p.take('from')
            lo = p.expr()
            p.take('to')
            hi = p.expr()
            p.take('with')
            accs = []
            while True:
                n = p.name()
                p.take('=')
                accs.append((n, p.expr()))
                if p.peek() != ',':
                    break
                p.take()
            p.end()
            step = block('next')
            close()
            return ('loop', var, lo, hi, accs, step, block(term))
        if k == term:
            es = [p.expr()]
            while term == 'next' and p.peek() == ',':
                p.take()
                es.append(p.expr())
            p.end()
            return ('next', es) if term == 'next' else es[0]
        raise Err(f'unexpected line starting with {k} (wanted let, loop or {term})')

    defs = []
    while i < len(lines):
        p = nxt()
        p.take('fn')
        name = p.name()
        p.take('(')
        params = []
        while p.peek() != ')':
            if params:
                p.take(',')
            n = p.name()
            p.take(':')
            params.append((n, p.take()))
        p.take()
        p.take('->')
        ret = p.take()
        p.end()
        req, ens = [], []
        while i < len(lines) and lines[i][0] in ('requires', 'ensures'):
            p = nxt()
            k = p.take()
            p.cond = True
            (req if k == 'requires' else ens).append(p.expr())
            p.end()
        body = block('return')
        close()
        defs.append(dict(name=name, params=params, ret=ret, requires=req, ensures=ens, body=body))
    return defs


# ---------- the ten tasks ----------

def _fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def _prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def _collatz(n):
    s = 0
    while n != 1:
        n, s = (n // 2 if n % 2 == 0 else 3 * n + 1), s + 1
    return s


def _sumdiv(n):
    return sum(d for d in range(1, n) if n % d == 0)


one = lambda *xs: [(x,) for x in xs]
TASKS = {
    't01': [('max3', [(1, 2, 3), (3, 2, 1), (2, 3, 1), (5, 5, 5), (-1, -2, -3), (0, 7, 7), (7, 7, 0)], max)],
    't02': [('sum_even', one(0, 1, 2, 10, 11, 1000, 1000000), lambda n: sum(range(2, n + 1, 2)))],
    't03': [('factorial', one(0, 1, 5, 20), math.factorial)],
    't04': [('fib', one(0, 1, 2, 10, 50, 90), _fib)],
    't05': [('gcd', [(1, 1), (12, 18), (17, 5), (5, 17), (1000000, 1), (1000000, 999999), (270, 192), (7, 7),
                     (500000, 1000000)], math.gcd)],
    't06': [('is_prime', one(0, 1, 2, 3, 4, 9, 17, 25, 97, 7919, 99991, 99999, 100000), _prime)],
    't07': [('pow_mod', [(2, 10, 1000), (0, 0, 2), (0, 5, 7), (3, 0, 5), (1, 1000, 2), (999999999, 1000, 1000000000),
                         (123456789, 999, 999999937)], pow)],
    't08': [('digit_sum', one(0, 9, 10, 12345, 999999999999999999, 10 ** 18), lambda n: sum(map(int, str(n))))],
    't09': [('collatz_steps', one(1, 2, 3, 6, 7, 27, 97, 871, 1000), _collatz)],
    't10': [('sum_divisors', one(1, 2, 6, 12, 28, 9999, 10000), _sumdiv),
            ('is_perfect', one(1, 6, 28, 496, 8128, 12, 10000), lambda n: _sumdiv(n) == n)],
}


def check_text(src, parse, tests):
    fns = build(parse(src))
    for fname, argsets, ref in tests:
        for args in argsets:
            got, exp = call(fns, fname, list(args)), ref(*args)
            if type(got) is not type(exp) or got != exp:
                raise Err(f'{fname}{args} gave {got}, expected {exp}')


def timeout(*_):
    raise Err('took more than 120 seconds')


def main(folder, ext):
    parse = {'ka': parse_a, 'kb': parse_b}[ext]
    signal.signal(signal.SIGALRM, timeout)
    passed = chars = 0
    for task, tests in TASKS.items():
        path = os.path.join(folder, f'{task}.{ext}')
        if not os.path.exists(path):
            print(f'{task} FAIL missing file')
            continue
        src = open(path, encoding='utf-8').read()
        chars += len(src)
        signal.alarm(120)
        try:
            check_text(src, parse, tests)
            passed += 1
            print(f'{task} PASS {len(src)} chars')
        except Err as e:
            print(f'{task} FAIL {e}')
        except RecursionError:
            print(f'{task} FAIL nested too deep')
        except Exception as e:  # a bug here, not in the checked program: look at it by hand
            print(f'{task} CHECKER-CRASH {type(e).__name__}: {e}')
        signal.alarm(0)
    print(f'TOTAL {passed}/10 passed, {chars} chars')


def selftest():
    def val(src, parse, fname='f', args=()):
        return call(build(parse(src)), fname, list(args))

    def bad(src, parse):
        try:
            val(src, parse)
        except Err:
            return
        raise AssertionError(f'should be rejected: {src}')

    b = lambda body, ens='ensures true': f'fn f() -> int\n{ens}\n{body}\nend'
    assert val(b('return 1 + 2 * 3'), parse_b) == 7
    assert val(b('return if 1 + 2 * 3 == 7 and not 1 > 2 then 1 else 0'), parse_b) == 1
    assert val(b('return -7 / 2 * 10 + -7 % 2'), parse_b) == -31
    assert val(b('let a = 1\nloop i from 1 to 3 with x = 0, y = 1\nlet t = x + y\nnext y, t\nend\nreturn x + y + a',
                 'ensures result == 6'), parse_b) == 6
    assert val('(fn f () int (ensures (= result -31)) (+ (* (/ -7 2) 10) (% -7 2)))', parse_a) == -31
    assert val('(fn f () int (ensures true) (loop i 1 3 ((x 0) (y 1)) (let t (+ x y) (next y t))))', parse_a) == 2
    bad(b('return 9223372036854775807 + 1'), parse_b)
    bad(b('return 1 / 0'), parse_b)
    bad(b('return 1', ''), parse_b)
    bad(b('return 1', 'ensures result == 2'), parse_b)
    bad(b('return 1 < 2 < 3'), parse_b)
    bad(b('return 1 + true'), parse_b)
    bad(b('let a = 1\nlet a = 2\nreturn a'), parse_b)
    bad(b('return f()'), parse_b)
    bad('(fn f () int (ensures true) (let a 1 (let a 2 a)))', parse_a)
    bad('(fn f () int (ensures true) (loop i 1 3 ((x 0)) (if true (next 1) (next 2))))', parse_a)
    bad('(fn f () int (ensures true) (+ 1 2 3))', parse_a)
    bad('(fn f () int (ensures true) (+ 1 2)', parse_a)
    bad('(fn f () int (+ 1 2))', parse_a)
    print('selftest ok')


if __name__ == '__main__':
    if sys.argv[1:] == ['--selftest']:
        selftest()
    elif len(sys.argv) == 3:
        main(sys.argv[1], sys.argv[2])
    else:
        sys.exit(__doc__)
