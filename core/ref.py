#!/usr/bin/env python3
"""Reference runner for the core language, form A, following ../06-core-spec.md (draft 1).

Temporary: written in Python and NOT in the seed lineage. It exists so the conformance
suite has something to be checked against until a compiler in the language itself exists.

Usage: ref.py FILE.mlt          print `value N`, `value true|false`, `reject: why` or `stop: why`
       ref.py --suite DIR      run every case listed in DIR/expect.txt

shortcut: deep nesting is limited by Python's recursion limit, fine for the suite;
replace when programs get long.
"""
import os, re, sys

MIN, MAX = -2 ** 63, 2 ** 63 - 1
RESERVED = set('fn requires ensures let loop next if and or not true false result int bool'.split())
INT_RE = re.compile(r'0|-?[1-9][0-9]*')
NAME_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
OPS = {**{o: ('int', 'int') for o in '+-*/%'}, **{o: ('int', 'bool') for o in ('<', '<=', '>', '>=')},
       'and': ('bool', 'bool'), 'or': ('bool', 'bool')}


class Reject(Exception):
    """Spec parts 2-6: the program is refused before anything runs."""


class Stop(Exception):
    """Spec part 8: the program stops while running."""


# ---------- part 2: characters and words ----------

def read(src):
    for ch in src:
        if not (' ' <= ch <= '~' or ch in '\t\n\r'):
            raise Reject('character outside plain ASCII')
    toks = re.findall(r'[()]|[^ \t\n\r()]+', src)
    pos = 0

    def one():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == ')':
            raise Reject('unexpected )')
        if t != '(':
            return t
        out = []
        while True:
            if pos >= len(toks):
                raise Reject('missing )')
            if toks[pos] == ')':
                pos += 1
                return out
            out.append(one())

    forms = []
    while pos < len(toks):
        forms.append(one())
    return forms


# ---------- parts 3-6: names, types, shapes ----------

def fresh(n, seen, taken):
    if not isinstance(n, str) or not NAME_RE.fullmatch(n) or n in RESERVED:
        raise Reject(f'bad name: {n}')
    if n in seen or n in taken:
        raise Reject(f'name already in use: {n}')
    return n


def typ(t):
    if t not in ('int', 'bool'):
        raise Reject(f'unknown type: {t}')
    return t


def ck(x, seen, fns, taken):
    """Check one expression. Returns (node to run, type)."""
    if isinstance(x, str):
        if INT_RE.fullmatch(x):
            if not MIN <= int(x) <= MAX:
                raise Reject(f'number out of range: {x}')
            return ('lit', int(x)), 'int'
        if x in ('true', 'false'):
            return ('lit', x == 'true'), 'bool'
        if x in seen:
            return ('var', x), seen[x]
        raise Reject(f'unknown name or bad number: {x}')
    if not x or not isinstance(x[0], str):
        raise Reject('expected (word ...)')
    h, a = x[0], x[1:]

    def need(k):
        if len(a) != k:
            raise Reject(f'{h} takes {k} parts, got {len(a)}')

    def sub(y, wanted=None):
        node, t = ck(y, seen, fns, taken)
        if wanted and t != wanted:
            raise Reject(f'{h}: expected {wanted}, got {t}')
        return node, t

    if h in OPS:
        need(2)
        tin, tout = OPS[h]
        return ('op', h, sub(a[0], tin)[0], sub(a[1], tin)[0]), tout
    if h in ('=', '!='):
        need(2)
        left, t = sub(a[0])
        return ('op', h, left, sub(a[1], t)[0]), 'bool'
    if h == 'not':
        need(1)
        return ('not', sub(a[0], 'bool')[0]), 'bool'
    if h == 'if':
        need(3)
        c = sub(a[0], 'bool')[0]
        left, t = sub(a[1])
        return ('if', c, left, sub(a[2], t)[0]), t
    if h == 'let':
        need(3)
        n = fresh(a[0], seen, taken)
        v, tv = sub(a[1])
        body, tb = ck(a[2], {**seen, n: tv}, fns, taken)
        return ('let', n, v, body), tb
    if h == 'loop':
        need(5)
        var = fresh(a[0], seen, taken)
        lo, hi = sub(a[1], 'int')[0], sub(a[2], 'int')[0]
        if not isinstance(a[3], list) or not a[3]:
            raise Reject('loop needs at least one (ACC INIT)')
        inner, accs, types = {**seen, var: 'int'}, [], []
        for p in a[3]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('accumulator must be (NAME INIT)')
            n = fresh(p[0], inner, taken)
            init, t = sub(p[1])  # INIT sees only names outside the loop
            inner[n] = t
            accs.append((n, init))
            types.append(t)
        return ('loop', var, lo, hi, accs, step(a[4], inner, fns, taken, types)), types[0]
    if h in RESERVED:
        raise Reject(f'{h} cannot be used here')
    if h not in fns:
        raise Reject(f'unknown function: {h}')
    need(len(fns[h]['ptypes']))
    return ('call', h, [sub(y, t)[0] for y, t in zip(a, fns[h]['ptypes'])]), fns[h]['ret']


def step(x, seen, fns, taken, types):
    if isinstance(x, list) and x and x[0] == 'let':
        if len(x) != 4:
            raise Reject('let takes 3 parts')
        n = fresh(x[1], seen, taken)
        v, tv = ck(x[2], seen, fns, taken)
        return ('let', n, v, step(x[3], {**seen, n: tv}, fns, taken, types))
    if isinstance(x, list) and x and x[0] == 'next':
        if len(x) - 1 != len(types):
            raise Reject('next must give one value per accumulator')
        out = []
        for y, t in zip(x[1:], types):
            node, ty = ck(y, seen, fns, taken)
            if ty != t:
                raise Reject(f'next: expected {t}, got {ty}')
            out.append(node)
        return ('next', out)
    raise Reject('loop step must be (next ...), possibly inside let')


def check(forms):
    """Check a whole program. Returns the table of functions."""
    fns = {}
    if not forms:
        raise Reject('empty program')
    for f in forms:
        if not isinstance(f, list) or len(f) < 6 or f[0] != 'fn' or not isinstance(f[2], list):
            raise Reject('expected (fn NAME (PARAMS) TYPE (ensures EXPR) BODY)')
        name = fresh(f[1], {}, set(fns))
        taken = set(fns) | {name}
        seen = {}
        for p in f[2]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('parameter must be (NAME TYPE)')
            seen[fresh(p[0], seen, taken)] = typ(p[1])
        ret = typ(f[3])
        req, ens = [], []
        for c in f[4:-1]:
            if not isinstance(c, list) or len(c) != 2 or c[0] not in ('requires', 'ensures'):
                raise Reject('expected (requires EXPR) or (ensures EXPR) before the body')
            if c[0] == 'requires' and ens:
                raise Reject('requires must come before ensures')
            node, t = ck(c[1], seen if c[0] == 'requires' else {**seen, 'result': ret}, fns, taken)
            if t != 'bool':
                raise Reject(f'{c[0]} must be bool')
            (req if c[0] == 'requires' else ens).append(node)
        if not ens:
            raise Reject(f'{name}: no ensures')
        body, t = ck(f[-1], seen, fns, taken)
        if t != ret:
            raise Reject(f'{name}: body is {t}, declared {ret}')
        fns[name] = dict(params=list(seen), ptypes=list(seen.values()), ret=ret, req=req, ens=ens, body=body)
    return fns


# ---------- parts 7-8: running ----------

def ev(e, env, fns):
    k = e[0]
    if k == 'lit':
        return e[1]
    if k == 'var':
        return env[e[1]]
    if k == 'op':
        op, a = e[1], ev(e[2], env, fns)
        if op == 'and':
            return a and ev(e[3], env, fns)
        if op == 'or':
            return a or ev(e[3], env, fns)
        b = ev(e[3], env, fns)
        if op == '=':
            return a == b
        if op == '!=':
            return a != b
        if op in ('<', '<=', '>', '>='):
            return {'<': a < b, '<=': a <= b, '>': a > b, '>=': a >= b}[op]
        if op in '/%':
            if b == 0:
                raise Stop('divide by zero')
            q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
            r = q if op == '/' else a - b * q
        else:
            r = a + b if op == '+' else a - b if op == '-' else a * b
        if not MIN <= r <= MAX:
            raise Stop('overflow')
        return r
    if k == 'not':
        return not ev(e[1], env, fns)
    if k == 'if':
        return ev(e[2] if ev(e[1], env, fns) else e[3], env, fns)
    if k == 'let':
        return ev(e[3], {**env, e[1]: ev(e[2], env, fns)}, fns)
    if k == 'call':
        return call(fns, e[1], [ev(y, env, fns) for y in e[2]])
    if k == 'next':
        return [ev(y, env, fns) for y in e[1]]
    if k == 'loop':
        _, var, lo, hi, accs, st = e
        lo, hi = ev(lo, env, fns), ev(hi, env, fns)
        vals = [ev(init, env, fns) for _, init in accs]
        names = [n for n, _ in accs]
        for i in range(lo, hi + 1):
            vals = ev(st, {**env, var: i, **dict(zip(names, vals))}, fns)
        return vals[0]
    raise AssertionError(f'runner bug: node {k}')


def call(fns, name, args):
    f = fns[name]
    env = dict(zip(f['params'], args))
    for r in f['req']:
        if not ev(r, env, fns):
            raise Stop(f'{name}: requires not true')
    res = ev(f['body'], env, fns)
    env['result'] = res
    for r in f['ens']:
        if not ev(r, env, fns):
            raise Stop(f'{name}: ensures not true')
    return res


def outcome(src):
    """Returns (result as written in expect.txt, reason)."""
    try:
        fns = check(read(src))
        if 'main' not in fns or fns['main']['params']:
            raise Reject('no (fn main () ...)')
        v = call(fns, 'main', [])
        return 'value ' + (str(v).lower() if type(v) is bool else str(v)), ''
    except Reject as e:
        return 'reject', str(e)
    except Stop as e:
        return 'stop', str(e)


def suite(folder):
    listed, bad = set(), 0
    for line in open(os.path.join(folder, 'expect.txt'), encoding='ascii'):
        if not line.strip():
            continue
        name, want = line.strip().split(' ', 1)
        listed.add(name)
        got, why = outcome(open(os.path.join(folder, name), encoding='latin-1', newline='').read())
        if got != want:
            bad += 1
            print(f'FAIL {name}: expected {want}, got {got} {why}')
    for name in sorted(set(n for n in os.listdir(folder) if n.endswith('.mlt')) - listed):
        bad += 1
        print(f'FAIL {name}: not listed in expect.txt')
    print(f'{len(listed) - bad if bad <= len(listed) else 0}/{len(listed)} cases agree' + ('' if not bad else f', {bad} problems'))
    return 1 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--suite':
        sys.exit(suite(sys.argv[2]))
    if len(sys.argv) == 2:
        got, why = outcome(open(sys.argv[1], encoding='latin-1', newline='').read())
        print(got + (f': {why}' if why else ''))
    else:
        sys.exit(__doc__)
