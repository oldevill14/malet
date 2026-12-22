#!/usr/bin/env python3
"""Reference runner for the Malet core, following docs/03-core-spec.md (sections 1-11).

Temporary: written in Python and NOT in the seed lineage. It exists so the conformance
suite has something to be checked against until a compiler in the language itself exists.

Usage: ref.py FILE.mlt          print the outcome: `value N`, `value true|false`, or `reject` / `stop`
                                followed by the report of section 11 (what/where/why/want/fix).
                                When main takes raw: standard input goes in, the output bytes go to
                                standard output, stop and refuse go to the error channel, and the exit
                                code is 0 output, 1 stop, 2 refuse, 3 limit (section 1)
       ref.py --in DATA FILE.mlt  the same, with the file DATA as the program's input
       ref.py --short FILE.mlt  print only the first line
       ref.py --suite DIR       check every case in DIR/expect.txt (first line) and, when
                                DIR/expect-report.txt exists, the report of every reject and stop
       ref.py --reports DIR     print the reports of all cases in the form of expect-report.txt

shortcut: deep nesting is limited by Python's recursion limit, fine for the suite;
replace when programs get long.
shortcut: a run may store ROOM elements in all, an arbitrary number for this runner and not the
minimum of the specification; replace when that minimum has been measured.
"""
from array import array
import os, re, sys

MIN, MAX = -2 ** 63, 2 ** 63 - 1
ROOM = 2 ** 27
RESERVED = set('fn requires ensures let loop next if and or not true false result int bool '
               'seq raw len at push done check refuse band bor bxor shl shr'.split())
INT_RE = re.compile(r'0|-?[1-9][0-9]*')
NAME_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
OPS = {**{o: ('int', 'int') for o in ('+', '-', '*', '/', '%', 'band', 'bor', 'bxor', 'shl', 'shr')},
       **{o: ('int', 'bool') for o in ('<', '<=', '>', '>=')},
       'and': ('bool', 'bool'), 'or': ('bool', 'bool')}
SEQ_OPS = {'len': (('seq',), 'int'), 'at': (('seq', 'int'), 'int'), 'push': (('seq', 'int'), 'seq')}
TYPES = ('int', 'bool', 'seq', 'raw')
WORD_RE = re.compile(r'[()"]|[^ \t\n\r()"][^ \t\n\r()]*')   # a " here opens a text, see text_end
NAME_RULE = 'a name of letters, digits and _, not starting with a digit, not a reserved word'
MAIN_FORMS = '(fn main () TYPE (ensures E) BODY) with TYPE int or bool, or (fn main ((NAME raw)) seq (ensures E) BODY)'
CTX = {'fn': '', 'part': '', 'all': set(), 'io': False}   # where the checker is; names of all functions in the file; main takes raw
USED = [0]                                   # elements stored by this run
STACK = []                                   # running calls: (function, place of the call)


class T(str):
    pos = (1, 1)


class L(list):
    pos = (1, 1)


class Seq:
    """A value of type seq: the first n elements of box. Boxes are shared and only ever grow at the end."""
    def __init__(self, box, n):
        self.box, self.n = box, n

    def push(self, v):
        box = self.box
        if len(box) != self.n:   # an older value was pushed to before: copy
            use(self.n)
            box = box[:self.n]
        use(1)
        box.append(v)
        return Seq(box, self.n + 1)

    def items(self):
        return self.box[:self.n]


class Raw(Seq):
    """A value of type raw: a Seq that check has not opened yet."""


class Refuse(Exception):
    pass


class Limit(Exception):
    def __init__(self, what, n=None):
        self.lines = ['limit', 'what: ' + what] + (['where: ' + running(n)] if n else [])


def use(k):
    USED[0] += k
    if USED[0] > ROOM:
        raise MemoryError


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


def running(n):
    """The where: of a running program: place, function, part, and the calls that led there."""
    calls = ''.join(f', called from {at(p)} {STACK[i - 1][0]}' for i, (_, p, _) in
                    reversed(list(enumerate(STACK))) if i > 0)
    return f'{at(n.pos)} {STACK[-1][0]} {STACK[-1][2]}{calls}'


class Stop(Exception):
    def __init__(self, what, n, env, why, want, fix):
        names = sorted(set(re.findall(r'[A-Za-z_][A-Za-z0-9_]*', re.sub('"[^"]*"', '', n.src))) & set(env))
        vals = ', '.join(f'{k} = {fmt(env[k])}' for k in names)
        self.lines = ['stop', 'what: ' + what, f'where: {running(n)}',
                      'why: ' + ('; '.join(x for x in (why, vals) if x) or 'the condition is false; it uses no names'), 'want: ' + want, 'fix: ' + fix]


def fmt(v):
    if isinstance(v, Seq):
        some = ' '.join(map(str, v.box[:min(v.n, 8)]))
        return f'raw len {v.n}' if isinstance(v, Raw) else f'len {v.n}' + (': ' + some if some else '') + (' ...' if v.n > 8 else '')
    return str(v).lower() if type(v) is bool else str(v)


# ---------- reading ----------

def text_end(src, start):
    """The index after the text that opens at start."""
    def bad(i, why):
        raise Reject('bad-text', place(src, i), f'the text opened at {at(place(src, start))} {why}',
                     r'" then characters 32..126 except " and \, or \hh (two of 0-9 a-f) for any other byte, then " and a space, bracket or line end')
    i = start + 1
    while True:
        if i >= len(src):
            bad(start, 'is never closed')
        if src[i] == '"':
            break
        if src[i] in '\t\n\r':
            bad(i, f'contains byte {ord(src[i])} itself')
        if src[i] == '\\':
            m = re.compile(r'\\([0-9a-f]{2})').match(src, i)
            if not m:
                bad(i, 'contains ' + re.compile(r'\\[!-~]{0,2}').match(src, i).group())
            b = int(m[1], 16)
            if 32 <= b <= 126 and b not in b'"\\':
                bad(i, f'contains {m[0]}, but byte {b} is written as itself')
            i += 2
        i += 1
    if src[i + 1:i + 2] not in ('', *' \t\n\r()'):
        bad(i + 1, f'is followed directly by {src[i + 1]}')
    return i + 1


def read(src):
    for i, ch in enumerate(src):
        if not (' ' <= ch <= '~' or ch in '\t\n\r'):
            raise Reject('bad-character', place(src, i), 'byte value %d' % ord(ch),
                         'only ASCII 32..126, tab, line feed, carriage return')
    toks, end = [], 0
    while m := WORD_RE.search(src, end):
        end = text_end(src, m.start()) if m.group() == '"' else m.end()
        t = T(src[m.start():end])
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
    if t not in TYPES:
        raise Reject('bad-form', t, show(t), 'the type int, bool, seq or raw')
    return str(t)


def ck(x, seen, fns, taken, tail=False):
    """Check one expression. Returns (node to run, type). tail: refuse is allowed here."""
    if isinstance(x, str):
        if x[0] == '"':
            box = array('q', [int(m[1], 16) if m[1] else ord(m[0]) for m in re.finditer(r'\\(..)|.', x[1:-1])])
            return node(x, 'lit', Seq(box, len(box))), 'seq'
        if INT_RE.fullmatch(x):
            if len(x) > 20 or not MIN <= int(x) <= MAX:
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
    if not x or not isinstance(x[0], str) or x[0][0] == '"':
        raise Reject('bad-form', x, show(x)[:40], '(WORD part ...)')
    h, a = x[0], x[1:]

    def need(k):
        if len(a) != k:
            raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', f'{k} parts after {h}')

    def sub(y, wanted=None, note='', tail=False):
        n, t = ck(y, seen, fns, taken, tail)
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
        if t not in ('int', 'bool'):
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}', f'int or bool for {h}')
        return node(x, 'op', str(h), left, sub(a[1], t, f', the same type as the left side of {h}')[0]), 'bool'
    if h in SEQ_OPS:
        tin, tout = SEQ_OPS[h]
        need(len(tin))
        return node(x, str(h), *[sub(y, t)[0] for y, t in zip(a, tin)]), tout
    if h == 'not':
        need(1)
        return node(x, 'not', sub(a[0], 'bool')[0]), 'bool'
    if h == 'if':
        need(3)
        c = sub(a[0], 'bool', ' for the condition of if')[0]
        left, t = sub(a[1], tail=tail)
        return node(x, 'if', c, left, sub(a[2], t, ', the same type as the other branch of if', tail)[0]), t
    if h == 'let':
        need(3)
        n = fresh(a[0], seen, taken)
        v, tv = sub(a[1])
        body, tb = ck(a[2], {**seen, n: tv}, fns, taken, tail)
        return node(x, 'let', str(n), v, body), tb
    if h == 'check':
        need(5)
        n = fresh(a[0], seen, taken)
        v = sub(a[1], 'raw')[0]
        opened = {**seen, n: 'seq'}
        c, tc = ck(a[2], opened, fns, taken)
        if tc != 'bool':
            raise Reject('wrong-type', a[2], f'{show(a[2])[:40]} is {tc}', 'bool for the condition of check')
        good, t = ck(a[3], opened, fns, taken, tail)
        return node(x, 'check', str(n), v, c, good, sub(a[4], t, ', the same type as the other branch of check', tail)[0]), t
    if h == 'refuse':
        if not tail:
            raise Reject('bad-form', x, 'refuse is not in the last place of the body of a main that takes raw',
                         'refuse as the body of (fn main ((NAME raw)) seq ...), or last in it through if, let or check')
        need(1)
        return node(x, 'refuse', sub(a[0], 'seq')[0]), 'seq'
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
        raise Reject('bad-form', x, f'{h} cannot start an expression', 'an operator, if, let, loop, check, len, at, push, or a function call')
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
    if isinstance(x, list) and x and x[0] == 'done':
        if len(x) != 4:
            raise Reject('wrong-count', x, f'done has {len(x) - 1} parts after it', '3 parts after done')
        out = []
        for y, t, note in ((x[1], 'bool', 'done'), (x[2], accs[0][2], f'done, the type of the first accumulator {accs[0][0]}')):
            n, ty = ck(y, seen, fns, taken)
            if ty != t:
                raise Reject('wrong-type', y, f'{show(y)[:40]} is {ty}', f'{t} for {note}')
            out.append(n)
        return node(x, 'done', *out, step(x[3], seen, fns, taken, accs))
    raise Reject('bad-form', x if not isinstance(x, tuple) else (1, 1), show(x)[:40],
                 'the loop step: (next E ...), possibly inside (let NAME E STEP) or (done C E STEP)')


def check(forms):
    """Check a whole program. Returns the table of functions."""
    fns = {}
    if not forms:
        raise Reject('no-main', (1, 1), 'the file has no function', MAIN_FORMS)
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
        body, t = ck(f[-1], seen, fns, taken, name == 'main' and list(seen.values()) == ['raw'] and ret == 'seq')
        if t != ret:
            raise Reject('wrong-type', f[-1], f'the body is {t}', f'{ret}, the declared result type of {name}')
        fns[str(name)] = dict(params=list(seen), ptypes=list(seen.values()), ret=ret, req=req, ens=ens, body=body, pos=f.pos)
    CTX['fn'] = CTX['part'] = ''
    if 'main' not in fns:
        raise Reject('no-main', (1, 1), 'no function is named main', MAIN_FORMS, 'add a main function')
    main = fns['main']
    CTX['io'] = main['ptypes'] == ['raw'] and main['ret'] == 'seq'
    if not CTX['io'] and (main['params'] or main['ret'] not in ('int', 'bool')):
        why = f"main has parameters {' '.join(main['ptypes'])} and returns {main['ret']}" if main['params'] else f"main has no parameters and returns {main['ret']}"
        raise Reject('no-main', main['pos'], why, MAIN_FORMS)
    return fns


# ---------- running ----------

MASK = 2 ** 64 - 1
BITS = {'band': lambda a, b: a & b, 'bor': lambda a, b: a | b, 'bxor': lambda a, b: a ^ b,
        'shl': lambda a, b: a << b, 'shr': lambda a, b: a >> b}


def fix_at(e, fns):
    fn = STACK[-1][0]
    return f'the expression at {at(e.pos)}' + (f', or a requires of {fn} that keeps such values out' if fns[fn]['params'] else '')


def to_bytes(q, n, env, name, fix):
    """The bytes that leave the program, or a stop at the first element that is not a byte."""
    for i, v in enumerate(q.items()):
        if not 0 <= v <= 255:
            raise Stop('not-a-byte', n, env, f'element {i} of the {name} is {v}', 'every element from 0 to 255', fix)
    return bytes(iter(q.items()))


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
        if op in ('shl', 'shr') and not 0 <= b <= 63:
            raise Stop('shift-outside', e, env, f'({op} {a} {b})', 'a shift from 0 to 63', fix_at(e, fns))
        if op in BITS:
            return (BITS[op](a & MASK, b & MASK) + MIN & MASK) + MIN   # back to a signed number
        fix = fix_at(e, fns)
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
    if k == 'at':
        q, i = ev(e[1], env, fns), ev(e[2], env, fns)
        if not 0 <= i < q.n:
            raise Stop('index-outside', e, env, f'index {i}, len {q.n}', 'an index from 0 to len - 1', fix_at(e, fns))
        return q.box[i]
    if k == 'push':
        q, v = ev(e[1], env, fns), ev(e[2], env, fns)
        try:
            return q.push(v)
        except MemoryError:
            raise Limit('out-of-storage', e)
    if k == 'len':
        return ev(e[1], env, fns).n
    if k == 'check':
        q = ev(e[2], env, fns)
        opened = {**env, e[1]: Seq(q.box, q.n)}
        return ev(e[4], opened, fns) if ev(e[3], opened, fns) else ev(e[5], env, fns)
    if k == 'refuse':
        raise Refuse(to_bytes(ev(e[1], env, fns), e, env, 'refuse message', f'the refuse at {at(e.pos)}'))
    if k == 'done':
        return (ev(e[2], env, fns),) if ev(e[1], env, fns) else ev(e[3], env, fns)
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
            if type(vals) is tuple:   # done
                break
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
    if name == 'main' and CTX['io']:
        STACK[-1][2] = 'body'
        res = to_bytes(res, f['body'], env, 'result', f'the body of main at {at(f["body"].pos)}')
    STACK.pop()
    return res


def outcome(src, give=lambda: b''):
    """Returns the lines to print; the first is the outcome as written in expect.txt.
    After `output` and `refuse` comes one bytes object. give() returns the program's input; it is
    called only when main takes raw."""
    del STACK[:]
    CTX.update(fn='', part='', all=set(), io=False)
    USED[0] = 0
    try:
        fns = check(read(src))
        if not CTX['io']:
            return ['value ' + fmt(call(fns, 'main', [], (0, 0)))]
        try:
            data = give()
        except OSError:
            raise Limit('input-unreadable')
        use(len(data))
        return ['output', call(fns, 'main', [Raw(array('q', list(data)), len(data))], (0, 0))]
    except Refuse as e:
        return ['refuse', e.args[0]]
    except (Reject, Stop, Limit) as e:
        return e.lines
    except RecursionError:
        return ['limit', 'what: program-too-large']
    except MemoryError:
        return ['limit', 'what: out-of-storage']


def text(path):
    return open(path, encoding='latin-1', newline='').read()


def contents(path):
    with open(path, 'rb', closefd=path != 0) as f:
        return f.read()


def put(fd, data):
    data = memoryview(data)
    while data:
        data = data[os.write(fd, data):]


def run_file(path, data):
    """Run one file as section 1 says. Returns the exit code."""
    got = outcome(text(path), lambda: contents(data))
    if got[0] == 'output':
        try:
            put(1, got[1])
            return 0
        except OSError:
            got = ['limit', 'what: output-incomplete']
    if got[0] in ('refuse', 'limit') or got[0] == 'stop' and CTX['io']:
        try:
            put(2, got[1] if got[0] == 'refuse' else ('\n'.join(got) + '\n').encode('ascii'))
        except OSError:
            pass   # the exit code still tells
        return {'stop': 1, 'refuse': 2, 'limit': 3}[got[0]]
    print('\n'.join(got))
    return 2 if got[0] == 'reject' else 0


def cases(folder):
    for line in open(os.path.join(folder, 'expect.txt'), encoding='ascii'):
        if line.strip():
            yield line.strip().split(' ', 1)


def run_case(folder, name):
    data = os.path.join(folder, name[:-4] + '.in')
    return outcome(text(os.path.join(folder, name)), lambda: contents(data) if os.path.exists(data) else b'')


def reports(folder):
    """The text of expect-report.txt: for each reject or stop, the file name, then its five report lines."""
    out = []
    for name, _ in cases(folder):
        got = run_case(folder, name)
        if got[0] in ('reject', 'stop'):
            out.append('\n'.join([name] + got[1:]) + '\n')
    return '\n'.join(out)


def suite(folder):
    listed, bad = set(), 0
    for name, want in cases(folder):
        listed.add(name)
        got = run_case(folder, name)
        if got[0] != want:
            bad += 1
            print(f'FAIL {name}: expected {want}, got {got[0]}')
        elif want in ('output', 'refuse'):
            out = os.path.join(folder, name[:-4] + '.out')
            if not os.path.exists(out) or contents(out) != got[1]:
                bad += 1
                print(f'FAIL {name}: the bytes are not those of {os.path.basename(out)}: {got[1][:40]}')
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
        print(outcome(text(sys.argv[2]), lambda: contents(0))[0])
    elif len(sys.argv) == 4 and sys.argv[1] == '--in':
        sys.exit(run_file(sys.argv[3], sys.argv[2]))
    elif len(sys.argv) == 2:
        sys.exit(run_file(sys.argv[1], 0))
    else:
        sys.exit(__doc__)
