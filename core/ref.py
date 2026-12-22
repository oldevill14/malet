#!/usr/bin/env python3
"""Reference runner for the Malet core, following docs/03-core-spec.md (sections 1-11).

Temporary: written in Python and NOT in the seed lineage. It exists so the conformance
suite has something to be checked against until a compiler in the language itself exists.

Usage: ref.py FILE.mlt          print the outcome: `value N`, `value true|false`, or `reject` / `stop`
                                followed by the report of section 11 (what/where/why/want/fix)
       ref.py --short FILE.mlt  print only the first line
       ref.py --suite DIR       check every case in DIR/expect.txt (first line) and, when
                                DIR/expect-report.txt exists, the report of every reject and stop
       ref.py --reports DIR     print the reports of all cases in the form of expect-report.txt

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
NAME_RULE = 'a name of letters, digits and _, not starting with a digit, not a reserved word'
CTX = {'fn': '', 'part': '', 'all': set()}   # where the checker is; names of all functions in the file
STACK = []                                   # running calls: (function, place of the call)


class T(str):
    pos = (1, 1)


class L(list):
    pos = (1, 1)


class Node(tuple):
    """A checked expression: the tuple the runner walks, plus its place and source text."""


def node(x, *parts):
    n = Node(parts)
    n.pos, n.src = x.pos, show(x)
    return n


def show(x):
    return str(x) if isinstance(x, str) else '(' + ' '.join(show(y) for y in x) + ')'


def at(pos):
    return '%d:%d' % pos


class Reject(Exception):
    def __init__(self, what, x, why, want, fix=None):
        pos = x if isinstance(x, tuple) else x.pos
        where = at(pos) + (f" {CTX['fn']} {CTX['part']}".rstrip() if CTX['fn'] else '')
        self.lines = ['reject', 'what: ' + what, 'where: ' + where, 'why: ' + why, 'want: ' + want,
                      'fix: ' + (fix or 'the text at ' + at(pos))]


class Stop(Exception):
    def __init__(self, what, n, env, why, want, fix):
        fn, part = STACK[-1][0], STACK[-1][2]
        calls = ''.join(f', called from {at(p)} {STACK[i - 1][0]}' for i, (_, p, _) in
                        reversed(list(enumerate(STACK))) if i > 0)
        names = sorted(set(re.findall(r'[A-Za-z_][A-Za-z0-9_]*', n.src)) & set(env))
        vals = ', '.join(f'{k} = {fmt(env[k])}' for k in names)
        self.lines = ['stop', 'what: ' + what, f'where: {at(n.pos)} {fn} {part}{calls}',
                      'why: ' + ('; '.join(x for x in (why, vals) if x) or 'the condition is false; it uses no names'), 'want: ' + want, 'fix: ' + fix]


def fmt(v):
    return str(v).lower() if type(v) is bool else str(v)


# ---------- reading ----------

def read(src):
    for i, ch in enumerate(src):
        if not (' ' <= ch <= '~' or ch in '\t\n\r'):
            raise Reject('bad-character', place(src, i), 'byte value %d' % ord(ch),
                         'only ASCII 32..126, tab, line feed, carriage return')
    toks = []
    for m in re.finditer(r'[()]|[^ \t\n\r()]+', src):
        t = T(m.group())
        t.pos = place(src, m.start())
        toks.append(t)
    pos = 0

    def one():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == ')':
            raise Reject('unbalanced-brackets', t, ') with no ( before it', 'one ) for every (')
        if t != '(':
            return t
        out = L()
        out.pos = t.pos
        while True:
            if pos >= len(toks):
                raise Reject('unbalanced-brackets', t, 'the ( here is never closed', 'one ) for every (')
            if toks[pos] == ')':
                pos += 1
                return out
            out.append(one())

    forms = []
    while pos < len(toks):
        forms.append(one())
    return forms


def place(src, i):
    """(line, column) of character i, both from 1. A line ends at LF, CR LF, or CR alone."""
    ends = [m.end() for m in re.finditer(r'\r\n|\r|\n', src[:i])]
    return len(ends) + 1, i - (ends[-1] if ends else 0) + 1


# ---------- checking ----------

def fresh(n, seen, taken):
    if not isinstance(n, str):
        raise Reject('bad-name', n, 'a bracket form where a name must be', NAME_RULE)
    if not NAME_RE.fullmatch(n) or n in RESERVED:
        raise Reject('bad-name', n, n + (' is a reserved word' if n in RESERVED else ' is not a name'), NAME_RULE,
                     f'rename {n} at {at(n.pos)} and every use of it')
    if n in seen or n in taken:
        kind = 'the name of this function or an earlier one' if n in taken else 'already visible here'
        raise Reject('name-in-use', n, f'{n} is {kind}', 'a name that no visible value and no earlier function has',
                     f'rename {n} at {at(n.pos)} and every use of it')
    return n


def typ(t):
    if t not in ('int', 'bool'):
        raise Reject('bad-form', t, show(t), 'the type int or bool')
    return str(t)


def ck(x, seen, fns, taken):
    """Check one expression. Returns (node to run, type)."""
    if isinstance(x, str):
        if INT_RE.fullmatch(x):
            if not MIN <= int(x) <= MAX:
                raise Reject('bad-number', x, x, f'a whole number from {MIN} to {MAX}')
            return node(x, 'lit', int(x)), 'int'
        if x in ('true', 'false'):
            return node(x, 'lit', x == 'true'), 'bool'
        if x in seen:
            return node(x, 'var', str(x)), seen[x]
        if re.fullmatch(r'[-+]?[0-9].*', x):
            raise Reject('bad-number', x, x, '0, or digits not starting with 0, with an optional - in front')
        why = f'{x} is not visible here'
        if x == 'result':
            why = 'result is known only inside ensures'
        elif x in CTX['all']:
            why = f'{x} is a function, not a value'
        raise Reject('unknown-name', x, why, 'a parameter of this function, or a let/loop name whose form encloses this place')
    if not x or not isinstance(x[0], str):
        raise Reject('bad-form', x, show(x)[:40], '(WORD part ...)')
    h, a = x[0], x[1:]

    def need(k):
        if len(a) != k:
            raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', f'{k} parts after {h}')

    def sub(y, wanted=None, note=''):
        n, t = ck(y, seen, fns, taken)
        if wanted and t != wanted:
            raise Reject('wrong-type', y, f'{show(y)[:40]} is {t}', f'{wanted}{note or " for " + h}')
        return n, t

    if h in OPS:
        need(2)
        tin, tout = OPS[h]
        return node(x, 'op', str(h), sub(a[0], tin)[0], sub(a[1], tin)[0]), tout
    if h in ('=', '!='):
        need(2)
        left, t = sub(a[0])
        return node(x, 'op', str(h), left, sub(a[1], t, f', the same type as the left side of {h}')[0]), 'bool'
    if h == 'not':
        need(1)
        return node(x, 'not', sub(a[0], 'bool')[0]), 'bool'
    if h == 'if':
        need(3)
        c = sub(a[0], 'bool', ' for the condition of if')[0]
        left, t = sub(a[1])
        return node(x, 'if', c, left, sub(a[2], t, ', the same type as the other branch of if')[0]), t
    if h == 'let':
        need(3)
        n = fresh(a[0], seen, taken)
        v, tv = sub(a[1])
        body, tb = ck(a[2], {**seen, n: tv}, fns, taken)
        return node(x, 'let', str(n), v, body), tb
    if h == 'loop':
        need(5)
        var = fresh(a[0], seen, taken)
        lo, hi = sub(a[1], 'int', ' for the first value of loop')[0], sub(a[2], 'int', ' for the last value of loop')[0]
        if not isinstance(a[3], list) or not a[3]:
            raise Reject('bad-form', a[3], show(a[3])[:40], '((ACC INIT) ...) with at least one accumulator')
        inner, accs, types = {**seen, var: 'int'}, [], []
        for p in a[3]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(ACC INIT)')
            n = fresh(p[0], inner, taken)
            if isinstance(p[1], str) and p[1] in inner and p[1] not in seen:
                raise Reject('unknown-name', p[1], f'{p[1]} belongs to this loop; an INIT is worked out before the loop starts',
                             'only names visible outside the loop')
            init, t = sub(p[1])  # INIT sees only names outside the loop
            inner[n] = t
            accs.append((str(n), init, t))
            types.append(t)
        return node(x, 'loop', str(var), lo, hi, accs, step(a[4], inner, fns, taken, accs)), types[0]
    if h in RESERVED:
        raise Reject('bad-form', x, f'{h} cannot start an expression', 'an operator, if, let, loop, or a function call')
    if h not in fns:
        why = f'{h} is not a function declared before this one'
        if h in CTX['all']:
            why = f'{h} is this function or is declared later; only earlier functions can be called'
        elif h in seen:
            why = f'{h} is a value, not a function'
        raise Reject('unknown-function', h, why, 'a function declared earlier in the file')
    if len(a) != len(fns[h]['ptypes']):
        raise Reject('wrong-count', x, f'{h} is called with {len(a)} values', f"{len(fns[h]['ptypes'])} values, one per parameter of {h}")
    args = [sub(y, t, f" for parameter {p} of {h}")[0] for y, t, p in zip(a, fns[h]['ptypes'], fns[h]['params'])]
    return node(x, 'call', str(h), args), fns[h]['ret']


def step(x, seen, fns, taken, accs):
    if isinstance(x, list) and x and x[0] == 'let':
        if len(x) != 4:
            raise Reject('wrong-count', x, f'let has {len(x) - 1} parts after it', '3 parts after let')
        n = fresh(x[1], seen, taken)
        v, tv = ck(x[2], seen, fns, taken)
        return node(x, 'let', str(n), v, step(x[3], {**seen, n: tv}, fns, taken, accs))
    if isinstance(x, list) and x and x[0] == 'next':
        if len(x) - 1 != len(accs):
            raise Reject('wrong-count', x, f'next has {len(x) - 1} values', f'{len(accs)} values, one per accumulator, in order')
        out = []
        for y, (name, _, t) in zip(x[1:], accs):
            n, ty = ck(y, seen, fns, taken)
            if ty != t:
                raise Reject('wrong-type', y, f'{show(y)[:40]} is {ty}', f'{t} for accumulator {name}')
            out.append(n)
        return node(x, 'next', out)
    raise Reject('bad-form', x if not isinstance(x, tuple) else (1, 1), show(x)[:40],
                 'the loop step: (next E ...), possibly inside (let NAME E STEP)')


def check(forms):
    """Check a whole program. Returns the table of functions."""
    fns = {}
    if not forms:
        raise Reject('no-main', (1, 1), 'the file has no function', '(fn main () TYPE (ensures E) BODY)')
    CTX['all'] = {str(f[1]) for f in forms if isinstance(f, list) and len(f) > 1 and isinstance(f[1], str)}
    for f in forms:
        CTX['fn'] = CTX['part'] = ''
        if not isinstance(f, list) or len(f) < 5 or f[0] != 'fn' or not isinstance(f[2], list):
            raise Reject('bad-form', f, show(f)[:40], '(fn NAME ((PARAM TYPE) ...) TYPE (requires E)... (ensures E)... BODY)')
        name = fresh(f[1], {}, set(fns))
        CTX['fn'], CTX['part'] = str(name), 'parameters'
        taken = set(fns) | {name}
        seen = {}
        for p in f[2]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(PARAM TYPE)')
            seen[fresh(p[0], seen, taken)] = typ(p[1])
        CTX['part'] = 'result type'
        ret = typ(f[3])
        req, ens = [], []
        for c in f[4:-1]:
            CTX['part'] = 'conditions'
            if not isinstance(c, list) or len(c) != 2 or c[0] not in ('requires', 'ensures'):
                raise Reject('bad-form', c, show(c)[:40], '(requires E) or (ensures E) before the body; the body is one expression, the last part of fn')
            if c[0] == 'requires' and ens:
                CTX['part'] = f'requires {len(req) + 1}'
                raise Reject('requires-after-ensures', c, 'a requires after an ensures', 'every requires before the first ensures',
                             f'move the requires at {at(c.pos)} before the first ensures')
            CTX['part'] = f"{c[0]} {len(req if c[0] == 'requires' else ens) + 1}"
            n, t = ck(c[1], seen if c[0] == 'requires' else {**seen, 'result': ret}, fns, taken)
            if t != 'bool':
                raise Reject('wrong-type', c[1], f'{show(c[1])[:40]} is {t}', f'bool for {c[0]}')
            (req if c[0] == 'requires' else ens).append(n)
        if isinstance(f[-1], list) and f[-1] and f[-1][0] in ('requires', 'ensures'):
            CTX['part'] = ''
            raise Reject('bad-form', f[-1], f'{name} has no body: its last part is {show(f[-1])[:40]}', 'one expression as the body, after every ensures',
                         f'add the body after {at(f[-1].pos)}')
        if not ens:
            CTX['part'] = ''
            raise Reject('no-ensures', f, f'{name} has no ensures', 'at least one (ensures E) before the body',
                         'add (ensures E) before the body; (ensures true) if nothing can be promised')
        CTX['part'] = 'body'
        body, t = ck(f[-1], seen, fns, taken)
        if t != ret:
            raise Reject('wrong-type', f[-1], f'the body is {t}', f'{ret}, the declared result type of {name}')
        fns[str(name)] = dict(params=list(seen), ptypes=list(seen.values()), ret=ret, req=req, ens=ens, body=body, pos=f.pos)
    CTX['fn'] = CTX['part'] = ''
    if 'main' not in fns:
        raise Reject('no-main', (1, 1), 'no function is named main', '(fn main () TYPE (ensures E) BODY)', 'add a main function')
    if fns['main']['params']:
        raise Reject('no-main', fns['main']['pos'], 'main has parameters', 'main with no parameters: (fn main () ...)')
    return fns


# ---------- running ----------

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
        fix = f'the expression at {at(e.pos)}' + (f', or a requires of {STACK[-1][0]} that keeps such values out' if fns[STACK[-1][0]]['params'] else '')
        if op in '/%':
            if b == 0:
                raise Stop('divide-by-zero', e, env, f'({op} {a} 0)', 'a divisor that is not 0', fix)
            q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
            r = q if op == '/' else a - b * q
        else:
            r = a + b if op == '+' else a - b if op == '-' else a * b
        if not MIN <= r <= MAX:
            raise Stop('overflow', e, env, f'({op} {a} {b}) = {r}', f'a result from {MIN} to {MAX}', fix)
        return r
    if k == 'not':
        return not ev(e[1], env, fns)
    if k == 'if':
        return ev(e[2] if ev(e[1], env, fns) else e[3], env, fns)
    if k == 'let':
        return ev(e[3], {**env, e[1]: ev(e[2], env, fns)}, fns)
    if k == 'call':
        return call(fns, e[1], [ev(y, env, fns) for y in e[2]], e.pos)
    if k == 'next':
        return [ev(y, env, fns) for y in e[1]]
    if k == 'loop':
        _, var, lo, hi, accs, st = e
        lo, hi = ev(lo, env, fns), ev(hi, env, fns)
        vals = [ev(init, env, fns) for _, init, _ in accs]
        names = [n for n, _, _ in accs]
        for i in range(lo, hi + 1):
            vals = ev(st, {**env, var: i, **dict(zip(names, vals))}, fns)
        return vals[0]
    raise AssertionError(f'runner bug: node {k}')


def call(fns, name, args, pos):
    f = fns[name]
    env = dict(zip(f['params'], args))
    STACK.append([name, pos, 'body'])
    for i, r in enumerate(f['req']):
        STACK[-1][2] = f'requires {i + 1}'
        if not ev(r, env, fns):
            caller = f'the call at {at(pos)}, or ' if len(STACK) > 1 else ''
            raise Stop('requires-false', r, env, '', r.src, f'{caller}requires {i + 1} of {name}')
    STACK[-1][2] = 'body'
    res = ev(f['body'], env, fns)
    env['result'] = res
    for i, r in enumerate(f['ens']):
        STACK[-1][2] = f'ensures {i + 1}'
        if not ev(r, env, fns):
            raise Stop('ensures-false', r, env, '', r.src, f'the body of {name} at {at(f["body"].pos)}, or ensures {i + 1} of {name}')
    STACK.pop()
    return res


def outcome(src):
    """Returns the lines to print; the first is the outcome as written in expect.txt."""
    del STACK[:]
    CTX.update(fn='', part='', all=set())
    try:
        fns = check(read(src))
        return ['value ' + fmt(call(fns, 'main', [], (0, 0)))]
    except (Reject, Stop) as e:
        return e.lines
    except RecursionError:
        return ['runner-limit: nesting too deep for this Python runner; not a verdict on the program']


def text(path):
    return open(path, encoding='latin-1', newline='').read()


def cases(folder):
    for line in open(os.path.join(folder, 'expect.txt'), encoding='ascii'):
        if line.strip():
            yield line.strip().split(' ', 1)


def reports(folder):
    """The text of expect-report.txt: for each reject or stop, the file name, then its five report lines."""
    out = []
    for name, _ in cases(folder):
        got = outcome(text(os.path.join(folder, name)))
        if len(got) > 1:
            out.append('\n'.join([name] + got[1:]) + '\n')
    return '\n'.join(out)


def suite(folder):
    listed, bad = set(), 0
    for name, want in cases(folder):
        listed.add(name)
        got = outcome(text(os.path.join(folder, name)))
        if got[0] != want:
            bad += 1
            print(f'FAIL {name}: expected {want}, got {got[0]}')
    for name in sorted(set(n for n in os.listdir(folder) if n.endswith('.mlt')) - listed):
        bad += 1
        print(f'FAIL {name}: not listed in expect.txt')
    print(f'{len(listed) - bad if bad <= len(listed) else 0}/{len(listed)} cases agree' + ('' if not bad else f', {bad} problems'))
    rep = os.path.join(folder, 'expect-report.txt')
    if os.path.exists(rep):
        want, got = open(rep, encoding='ascii').read().split('\n\n'), reports(folder).split('\n\n')
        diff = [w.split('\n')[0] for w, g in zip(want, got) if w.strip() != g.strip()]
        if len(want) != len(got):
            diff.append(f'{len(want)} reports expected, {len(got)} made')
        bad += len(diff)
        for d in diff:
            print(f'FAIL report {d}')
        print(f'{len(got) - len(diff)}/{len(want)} reports agree')
    return 1 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--suite':
        sys.exit(suite(sys.argv[2]))
    if len(sys.argv) == 3 and sys.argv[1] == '--reports':
        print(reports(sys.argv[2]), end='')
    elif len(sys.argv) == 3 and sys.argv[1] == '--short':
        print(outcome(text(sys.argv[2]))[0])
    elif len(sys.argv) == 2:
        print('\n'.join(outcome(text(sys.argv[1]))))
    else:
        sys.exit(__doc__)
