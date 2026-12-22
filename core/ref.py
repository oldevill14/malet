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
from bisect import bisect_left, bisect_right
from itertools import accumulate
import os, re, sys

MIN, MAX = -2 ** 63, 2 ** 63 - 1
ROOM = 2 ** 27
RESERVED = set('fn requires ensures let loop next if and or not true false result int bool '
               'seq raw len at push done check refuse band bor bxor shl shr '
               'data get with match empty Some None Ok Err map opt res set mget mput mdel mkey compare muldiv const try'.split())
INT_RE = re.compile(r'0|-?[1-9][0-9]*|0x(0|[1-9a-f][0-9a-f]*)')
NAME_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
OPS = {**{o: ('int', 'int') for o in ('+', '-', '*', '/', '%', 'band', 'bor', 'bxor', 'shl', 'shr')},
       **{o: ('int', 'bool') for o in ('<', '<=', '>', '>=')},
       'and': ('bool', 'bool'), 'or': ('bool', 'bool')}
FORMS = {w.split()[0][1:].rstrip(')'): w for w in (   # the words of rows, maps, data and muldiv, with the form of each
    '(len E)', '(at E I)', '(push E V)', '(set E I V)', '(get E FIELD)', '(with E (FIELD V) ...)',
    '(match E ((CASE BIND ...) E) ...)', '(empty TYPE)', '(Some E)', '(None TYPE)', '(Ok E)', '(Err TYPE FAULT)', '(try NAME E BODY)',
    '(mget M K)', '(mput M K V)', '(mdel M K)', '(mkey M I)', '(compare A B)', '(muldiv A B C ROUND)')}
ROUNDS = ('down', 'up', 'half_up', 'half_even')
TYPES = ('int', 'bool', 'seq', 'raw')
NEW = set(FORMS) - {'len', 'at', 'push'}
SHAPES = {'seq': 1, 'map': 2, 'opt': 1, 'res': 1}   # words that make a type from other types
PARTS = {'seq': ('seq', ['int'])}            # what the text of a made type stands for: (word, part types)
HIGH_RE = re.compile(r'(?:\\[89a-f][0-9a-f]){2,4}')      # escapes that could spell one character
HIDDEN_RE = re.compile('[\x80-\x9f\xad\u061c\u180e\u200b-\u200f\u2028-\u202e\u2060-\u206f\ufeff\ufff9-\ufffb\U000e0000-\U000e007f]')   # section 2
WORD_RE = re.compile(r'[()"]|[^ \t\n\r()"][^ \t\n\r()]*')   # a " here opens a text, see text_end
NAME_RULE = 'a name of letters, digits and _, not starting with a digit, not a reserved word'
MAIN_FORMS = '(fn main () TYPE (ensures E) BODY) with TYPE int or bool, or (fn main ((NAME raw)) seq (ensures E) BODY)'
FN_FORM = '(fn NAME ((PARAM TYPE) ...) TYPE (requires E)... (ensures E)... BODY)'
TOP = ('fn', 'data', 'const')                # words that start a top-level form
CONST_FORM = '(const NAME LITERAL)'
CASE_FORM = '(CASE (FIELD TYPE) ... (requires E) ...)'
TYPE_FORM = 'int, bool, seq, raw, a data type declared earlier, (seq TYPE), (map TYPE TYPE), (opt TYPE) or (res TYPE)'
CTX = {}                                     # where the checker is and what it knows, see start
USED = [0]                                   # elements stored by this run
STACK = []                                   # running calls: (function, place of the call)


class T(str):
    pos = (1, 1)


class L(list):
    pos = (1, 1)


class Box:
    """Storage shared by the values made from each other by push and set. data holds the newest value;
    was[i] = (versions, elements) says that element i was elements[j] up to version versions[j].
    shortcut: was is kept as long as the box, so endless sets grow without bound; replace when values are freed."""
    __slots__ = ('data', 'ver', 'was')

    def __init__(self, data):
        self.data, self.ver, self.was = data, 0, {}


class Seq:
    """A value of type seq or (seq T): the first n elements of box as they were at version ver.
    The data of a box is an array for seq and a list for (seq T)."""
    def __init__(self, box, n, ver=0):
        self.box, self.n, self.ver = box, n, ver

    def at(self, i):
        box = self.box
        if self.ver != box.ver and i in box.was:
            vers, old = box.was[i]
            j = bisect_left(vers, self.ver)
            if j < len(old):
                return old[j]
        return box.data[i]

    def items(self):
        out = self.box.data[:self.n]
        if self.ver != self.box.ver:
            for i in self.box.was:
                if i < self.n:
                    out[i] = self.at(i)
        return out

    def newest(self):
        """The box to write in: this one if nothing newer was made from this value, else a copy."""
        if self.ver == self.box.ver and self.n == len(self.box.data):
            return self.box
        use(self.n)
        return Box(self.items())

    def push(self, v):
        box = self.newest()
        use(1)
        box.data.append(v)
        return Seq(box, self.n + 1, box.ver)

    def set(self, i, v):
        box = self.newest()
        use(1)
        vers, old = box.was.setdefault(i, ([], []))
        vers.append(box.ver)
        old.append(box.data[i])
        box.data[i] = v
        box.ver += 1
        return Seq(box, self.n, box.ver)


class Raw(Seq):
    """A value of type raw: a Seq that check has not opened yet."""


class Map:
    """A value of type (map K V): pairs in the order of compare, cut into chunks of at most CHUNK pairs.
    A chunk is three lists: the order keys, the keys, the values. Nothing here is changed once made."""
    CHUNK = 256

    def __init__(self, chunks=(), n=0, heads=()):
        self.chunks, self.n, self.heads, self.ends = list(chunks), n, list(heads), None

    def find(self, o):
        c = max(bisect_right(self.heads, o) - 1, 0)
        i = bisect_left(self.chunks[c][0], o) if self.chunks else 0
        return c, i, bool(self.chunks) and i < len(self.chunks[c][0]) and self.chunks[c][0][i] == o

    def changed(self, c, i, hit, new):
        """This map with the pair at i of chunk c (if hit) replaced by the pairs in new."""
        cols = [list(col) for col in self.chunks[c]] if self.chunks else [[], [], []]
        for j, col in enumerate(cols):
            col[i:i + hit] = [p[j] for p in new]
        k = len(cols[0])
        cuts = [(0, k)] if k <= self.CHUNK else [(0, k // 2), (k // 2, k)]
        put = [tuple(col[a:b] for col in cols) for a, b in cuts if b]
        return Map(self.chunks[:c] + put + self.chunks[c + 1:], self.n - hit + len(new),
                   self.heads[:c] + [p[0][0] for p in put] + self.heads[c + 1:])

    def get(self, k):
        c, i, hit = self.find(order(k))
        return Val(SOME, [self.chunks[c][2][i]]) if hit else Val(NONE, [])

    def put(self, k, v):
        use(1)
        o = order(k)
        return self.changed(*self.find(o), [(o, k, v)])

    def delete(self, k):
        c, i, hit = self.find(order(k))
        return self.changed(c, i, hit, []) if hit else self

    def pair(self, i):
        if self.ends is None:
            self.ends = list(accumulate(len(c[0]) for c in self.chunks))
        c = bisect_right(self.ends, i)
        _, ks, vs = self.chunks[c]
        i -= self.ends[c] - len(ks)
        return ks[i], vs[i]


class Case:
    """One case of a data type, or of opt and res (whose one field has the name None)."""
    def __init__(self, name, i, fields=(), ptypes=()):
        self.name, self.i, self.fields, self.ptypes, self.req = name, i, list(fields), list(ptypes), []


class Val:
    """A value of a data type, opt or res."""
    __slots__ = ('case', 'vals')

    def __init__(self, case, vals):
        self.case, self.vals = case, vals


SOME, NONE, OK, ERR = Case('Some', 0, [None]), Case('None', 1), Case('Ok', 0, [None]), Case('Err', 1, [None])


def order(v):
    """A Python value whose < and == are the order of compare."""
    if isinstance(v, Val):
        return (v.case.i, *map(order, v.vals))
    if isinstance(v, Seq):
        return v.items() if isinstance(v.box.data, array) else list(map(order, v.items()))
    if isinstance(v, Map):
        return [(o, order(x)) for os_, _, vs in v.chunks for o, x in zip(os_, vs)]
    return v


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


def used(n, kind='var'):
    """What a checked expression uses: the names of its values, or for kind const its (name, value) pairs."""
    if isinstance(n, Node) and n[0] == kind:
        return {n[1]}
    return set().union(*(used(y, kind) for y in n)) if isinstance(n, (tuple, list)) else set()


class Stop(Exception):
    def __init__(self, what, n, env, why, want, fix):
        shown = {k: env[k] for k in used(n) & set(env)} | dict(used(n, 'const'))
        vals = ', '.join(f'{k} = {fmt(shown[k])}' for k in sorted(shown))
        self.lines = ['stop', 'what: ' + what, f'where: {running(n)}',
                      'why: ' + ('; '.join(x for x in (why, vals) if x) or 'the condition is false; it uses no names'), 'want: ' + want, 'fix: ' + fix]


def fmt(v, levels=2, inside=False):
    """A value as why: shows it. levels: how many more rows, maps and cases to open."""
    if isinstance(v, Val):
        parts = [fmt(x, levels - 1, True) for x in v.vals] if levels else ['...'] * bool(v.vals)
        if levels:
            parts = [p if f is None else f'({f} {p})' for f, p in zip(v.case.fields, parts)]
        return '(' + ' '.join([v.case.name] + parts) + ')'
    if isinstance(v, (Seq, Map)):
        some = []
        if isinstance(v, Map):
            some = ['(' + ' '.join(fmt(x, levels - 1, True) for x in v.pair(i)) + ')' for i in range(min(v.n, 8))] if levels else []
        elif not isinstance(v, Raw) and (levels or isinstance(v.box.data, array)):
            some = [fmt(v.at(i), levels - 1, True) for i in range(min(v.n, 8))]
        out = ('raw ' if isinstance(v, Raw) else '') + f'len {v.n}' + (': ' + ' '.join(some) if some else '') + (' ...' if some and v.n > 8 else '')
        return f'({out})' if inside else out
    return str(v).lower() if type(v) is bool else str(v)


# ---------- reading ----------

def text_end(src, start):
    """The index after the text that opens at start."""
    def bad(i, why, fix=None):
        raise Reject('bad-text', place(src, i), f'the text opened at {at(place(src, start))} {why}',
                     r'" then characters 32..126 except " and \, visible characters above 127, or \hh (two of 0-9 a-f) for any other byte, then " and a space, bracket or line end', fix)
    i = start + 1
    while True:
        if i >= len(src):
            bad(start, 'is never closed')
        if src[i] == '"':
            break
        if src[i] in '\t\n\r':
            bad(i, f'contains byte {ord(src[i])} itself')
        if HIDDEN_RE.match(src[i]):
            form = ''.join(f'\\{b:02x}' for b in src[i].encode('utf-8'))
            bad(i, f'contains the hidden character U+{ord(src[i]):04X} itself', f'write {form} at {at(place(src, i))}')
        if src[i] == '\\':
            m = re.compile(r'\\([0-9a-f]{2})').match(src, i)
            if not m:
                bad(i, 'contains ' + re.compile(r'\\[!-~]{0,2}').match(src, i).group())
            b = int(m[1], 16)
            if 32 <= b <= 126 and b not in b'"\\':
                bad(i, f'contains {m[0]}, but byte {b} is written as itself')
            m = HIGH_RE.match(src, i)
            for k in (2, 3, 4) if m else ():
                try:
                    ch = bytes.fromhex(m[0].replace('\\', ''))[:k].decode('utf-8')
                except UnicodeDecodeError:
                    continue
                if HIDDEN_RE.match(ch):   # the one kind of character that must be written this way
                    break
                bad(i, f'contains {m[0][:3 * k]}, but these bytes are the character {ch}, which is written as itself')
            i += 2
        i += 1
    if src[i + 1:i + 2] not in ('', *' \t\n\r()'):
        after = src[i + 1]
        bad(i + 1, 'is followed directly by ' + (f'U+{ord(after):04X}' if HIDDEN_RE.match(after) else after))
    return i + 1


def unbalanced(toks):
    """The report for a file whose brackets do not balance. A ( in column 1 before a word of TOP is taken as
    the start of a top-level form, so the form that is open there is the one that is not closed."""
    want, depth, first, end = 'one ) for every (', 0, 0, 'the end of the file'
    for i, t in enumerate(toks):
        if t == '(':
            if depth and t.pos[1] == 1 and toks[i + 1:i + 2] and toks[i + 1] in TOP:
                end = at(t.pos)
                break
            first = first if depth else i
            depth += 1
        elif t == ')':
            if not depth:
                return Reject('unbalanced-brackets', t, ') with no ( before it', want)
            depth -= 1
    name = ' '.join(t for t in toks[first + 1:first + 3] if NAME_RE.fullmatch(t)) if toks[first + 1:first + 2] and toks[first + 1] in TOP else 'the form'
    return Reject('unbalanced-brackets', toks[first], f'the ( here is not closed before {end}', want,
                  f"add {depth} ) to {name} at {at(toks[first].pos)}, somewhere before {end}")


def read(src):
    def bad(i):
        raise Reject('bad-character', place(src, i), 'byte value %d' % src[i].encode('utf-8', 'surrogateescape')[0],
                     'only ASCII 32..126, tab, line feed, carriage return, and inside a text also UTF-8 characters above 127')
    if m := re.search('[^ -~\t\n\r\x80-\ud7ff\ue000-\U0010ffff]', src):   # a byte that is not UTF-8 is a surrogate here
        bad(m.start())
    toks, end = [], 0
    while m := WORD_RE.search(src, end):
        end = text_end(src, m.start()) if m.group() == '"' else m.end()
        t = T(src[m.start():end])
        if t[0] != '"' and (high := re.search('[^ -~]', t)):
            bad(m.start() + high.start())
        t.pos = place(src, m.start())
        toks.append(t)
    pos = 0

    def one():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == ')':
            raise unbalanced(toks)
        if t != '(':
            return t
        out = L()
        out.pos = t.pos
        while True:
            if pos >= len(toks):
                raise unbalanced(toks)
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
    if n in seen or n in taken or n in CTX['consts']:
        kind, but = 'the name of this function or an earlier one' if n in taken else 'already visible here', 'function'
        if n in taken and (n in CTX['types'] or n in CTX['cases'] or CTX['data'] and n not in CTX['fns']):
            kind, but = 'the name of a type or a case', 'function, type or case'
        if n in CTX['consts']:
            kind, but = 'the name of a constant', 'function, type, case or constant'
        raise Reject('name-in-use', n, f'{n} is {kind}', f'a name that no visible value and no earlier {but} has',
                     f'rename {n} at {at(n.pos)} and every use of it')
    return n


def write(form, x):
    """The fix: line for when only one form is right."""
    return f'write {form} at {at(x.pos)}'


def typ(t):
    """Check a type. Returns its text, which is the same for the same type."""
    if isinstance(t, str):
        if t in TYPES or t in CTX['types']:
            return str(t)
        if not NAME_RE.fullmatch(t) or t in RESERVED:
            raise Reject('bad-form', t, show(t), TYPE_FORM)
        why = f'{t} is not a type declared before this place'
        if t == CTX['data']:
            why = f'{t} is the type being declared; a type cannot hold itself'
        elif t in CTX['cases']:
            why = f"{t} is a case of the type {CTX['cases'][t][1]}, not a type"
        elif t in CTX['later']:
            why = f'{t} is declared later; only earlier types can be used'
        raise Reject('unknown-type', t, why, TYPE_FORM)
    if not t or not isinstance(t[0], str) or t[0] not in SHAPES:
        raise Reject('bad-form', t, show(t)[:40], TYPE_FORM)
    h, k = str(t[0]), SHAPES[t[0]]
    if len(t) - 1 != k:
        raise Reject('wrong-count', t, f'{h} has {len(t) - 1} types after it', '(map TYPE TYPE)' if k == 2 else f'({h} TYPE)')
    args = [typ(y) for y in t[1:]]
    if h == 'seq' and args[0] == 'int':
        raise Reject('bad-form', t, '(seq int)', 'seq, the one way to write a row of int; the empty one is ""', write('seq', t))
    if h == 'map' and has_raw(args[0]):
        raise Reject('wrong-type', t[1], f'the key type {args[0]} has raw inside', 'a key type with no raw inside, so that keys can be compared')
    text = f"({h} {' '.join(args)})"
    PARTS[text] = h, args
    return text


def parts(t):
    return PARTS.get(t, ('', []))


def has_raw(t):
    return t in CTX['raw'] or any(map(has_raw, parts(t)[1]))


def cases_of(t):
    """The cases of a type in their order, each with the types of its fields; empty if match cannot take t."""
    h, args = parts(t)
    if h == 'opt':
        return [(SOME, args), (NONE, [])]
    if h == 'res':
        return [(OK, args), (ERR, ['Fault'])]
    return [(c, c.ptypes) for c in CTX['types'].get(t, ())]


def made(case):
    return '(' + ' '.join([case.name] + [f'({f} E)' for f in case.fields]) + ')'


def ck(x, seen, fns, taken, tail=False):
    """Check one expression. Returns (node to run, type). tail: refuse is allowed here."""
    if isinstance(x, str):
        if x[0] == '"':
            box = array('q', list(b''.join(bytes([int(m[1], 16)]) if m[1] else m[0].encode('utf-8') for m in re.finditer(r'\\(..)|.', x[1:-1]))))
            return node(x, 'lit', Seq(Box(box), len(box))), 'seq'
        if INT_RE.fullmatch(x):
            if len(x) > 20 or not MIN <= int(x, 0) <= MAX:
                raise Reject('bad-number', x, x, f'a whole number from {MIN} to {MAX}' + f', which is {MAX:#x}' * x.startswith('0x'))
            return node(x, 'lit', int(x, 0)), 'int'
        if x in ('true', 'false'):
            return node(x, 'lit', x == 'true'), 'bool'
        if x in seen:
            return node(x, 'var', str(x)), seen[x]
        if x in CTX['consts']:
            value, t = CTX['consts'][x]
            return node(x, 'const', (str(x), value)), t
        if re.fullmatch(r'[-+]?0[xX].*', x):
            raise Reject('bad-number', x, x, '0x0, or 0x and digits 0-9 a-f not starting with 0, with no sign in front')
        if re.fullmatch(r'[-+]?[0-9].*', x):
            raise Reject('bad-number', x, x, '0, or digits not starting with 0, with an optional - in front')
        why = f'{x} is not visible here'
        if x == 'result':
            why = 'result is known only inside ensures'
        elif x in CTX['all']:
            why = f'{x} is a function, not a value'
        elif x in CTX['later_consts']:
            why = f'{x} is a constant declared later; only earlier constants can be used'
        elif x in CTX['cases'] or x == 'None':
            form = made(CTX['cases'][x][0]) if x in CTX['cases'] else FORMS[x]
            raise Reject('unknown-name', x, f'{x} is a case, not a value by itself', form, write(form, x))
        raise Reject('unknown-name', x, why, ('a field of this case' if CTX['data'] else 'a parameter of this function') +
                     ', a constant declared earlier, or a name from a let, loop, check, try or match that encloses this place')
    if not x or not isinstance(x[0], str) or x[0][0] == '"':
        raise Reject('bad-form', x, show(x)[:40], '(WORD part ...)')
    h, a = x[0], x[1:]

    def need(k):
        if len(a) != k:
            raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', f'{k} parts after {h}' + (f': {FORMS[h]}' if h in NEW else ''))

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
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}', f'int or bool for {h}; other types without raw are compared as ({h} (compare A B) 0)')
        return node(x, 'op', str(h), left, sub(a[1], t, f', the same type as the left side of {h}')[0]), 'bool'
    if h in FORMS:
        return ck_data(x, str(h), a, need, sub, lambda y, names, tail=tail: ck(y, {**seen, **names}, fns, taken, tail),
                       lambda n, names: fresh(n, {**seen, **names}, taken))
    if h in CTX['cases']:
        case, t = CTX['cases'][h]
        fields_ok(x, a, case, True)
        return node(x, 'make', case, [sub(p[1], pt, f' for field {f} of {h}')[0] for p, f, pt in zip(a, case.fields, case.ptypes)]), t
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
                         'refuse as the body of (fn main ((NAME raw)) seq ...), or last in it through if, let, check or match')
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
        raise Reject('bad-form', x, f'{h} cannot start an expression', 'an operator, if, let, loop, check, ' + ', '.join(FORMS) + ', a case, or a function call')
    if h not in fns:
        if h in CTX['types']:
            forms = ' or '.join(made(c) for c in CTX['types'][h])
            raise Reject('unknown-function', h, f'{h} is a type; its values are made by its cases', forms)
        why = f'{h} is not a function or case declared before this place' if h in CTX['later'] else f'{h} is not a function declared before this one'
        if h in CTX['all']:
            why = f'{h} is this function or is declared later; only earlier functions can be called'
        elif h in seen or h in CTX['consts']:
            why = f'{h} is a value, not a function'
        raise Reject('unknown-function', h, why, 'a function or case declared earlier in the file')
    if len(a) != len(fns[h]['ptypes']):
        raise Reject('wrong-count', x, f'{h} is called with {len(a)} values', f"{len(fns[h]['ptypes'])} values, one per parameter of {h}")
    args = [sub(y, t, f" for parameter {p} of {h}")[0] for y, t, p in zip(a, fns[h]['ptypes'], fns[h]['params'])]
    return node(x, 'call', str(h), args), fns[h]['ret']


def fields_ok(x, given, case, every):
    """Check the names and order of (FIELD E) parts: every field for a new value, some of them for with."""
    names, seen = case.fields, []
    known = [f for f in names if any(isinstance(p, list) and p and p[0] == f for p in given)]
    form = made(case) if every else '(with E ' + ' '.join(f'({f} E)' for f in known) + ')'
    want = f'every field of {case.name} once, in the declared order' if every else \
        f'fields of {case.name}, each at most once, in the declared order: ' + ', '.join(names)

    def bad(what, y, why, one=True):   # one: only one form is right, so fix: says it
        raise Reject(what, y, why, want, write(form, x) if one else None)
    for p in given:
        if not isinstance(p, list) or len(p) != 2 or not isinstance(p[0], str):
            bad('bad-form', p, f'{show(p)[:40]} is not (FIELD E)', every)
        f = p[0]
        if f not in names:
            bad('bad-field', p, f'{f} is not a field of {case.name}', every)
        if f in seen:
            bad('bad-field', p, f'{f} is written twice')
        if every and f != names[len(seen)]:
            bad('bad-field', p, f'{f} is written where {names[len(seen)]} must be')
        if seen and names.index(f) < names.index(seen[-1]):
            bad('bad-field', p, f'{f} is written after {seen[-1]}')
        seen.append(f)
    if every and len(seen) < len(names):
        bad('bad-field', x, f'{names[len(seen)]} is missing')


def ck_data(x, h, a, need, sub, inner, name):
    """Check a form that starts with one of FORMS. inner(e, names) checks e with more names visible
    (its third part False: refuse is not allowed in e);
    name(n, names) checks that n can be a new name."""
    if h not in ('with', 'match'):
        need(FORMS[h].count(' '))
    elif len(a) < (2 if h == 'with' else 1):
        raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', FORMS[h])

    def of(y, words, want):
        """Check y, whose type must be made with one of words. Returns (node, type, its part types)."""
        n, t = sub(y)
        if parts(t)[0] not in words:
            raise Reject('wrong-type', y, f'{show(y)[:40]} is {t}', f'{want} for {h}')
        return n, t, parts(t)[1]

    if h in ('len', 'at'):
        n, t, inside = of(a[0], ('seq', 'map'), 'seq, (seq T) or (map K V)')
        return (node(x, h, n), 'int') if h == 'len' else (node(x, h, n, sub(a[1], 'int')[0]), inside[-1])
    if h in ('push', 'set'):
        n, t, inside = of(a[0], ('seq',), 'seq or (seq T)')
        return node(x, h, n, *[sub(y, w)[0] for y, w in zip(a[1:], (['int'] if h == 'set' else []) + inside)]), t
    if h in ('mget', 'mput', 'mdel', 'mkey'):
        n, t, (k, v) = of(a[0], ('map',), '(map K V)')
        rest = [sub(a[1], 'int')[0]] if h == 'mkey' else [sub(y, w, f' for the {p} of {h}')[0] for y, w, p in zip(a[1:], (k, v), ('key', 'value'))]
        return node(x, h, n, *rest), made_type('opt', v) if h == 'mget' else k if h == 'mkey' else t
    if h == 'empty':
        if a[0] in ('seq', ['seq', 'int']):
            raise Reject('bad-form', x, show(x), 'a text of no characters, the one way to write the empty row of int', write('""', x))
        t = typ(a[0])
        if parts(t)[0] not in ('seq', 'map'):
            raise Reject('wrong-type', a[0], f'{t} has no empty value', '(empty (seq TYPE)) or (empty (map TYPE TYPE))')
        return node(x, 'empty', parts(t)[0]), t
    if h == 'None':
        return node(x, 'make', NONE, []), made_type('opt', typ(a[0]))
    if h in ('Some', 'Ok'):
        n, t = sub(a[0])
        return node(x, 'make', SOME if h == 'Some' else OK, [n]), made_type('opt' if h == 'Some' else 'res', t)
    if h == 'Err':
        t = typ(a[0])
        return node(x, 'make', ERR, [sub(a[1], 'Fault')[0]]), made_type('res', t)
    if h == 'try':
        n = name(a[0], {})
        e, _, (t,) = of(a[1], ('res',), '(res T)')
        body, tb = inner(a[2], {n: t}, False)
        if parts(tb)[0] != 'res':
            raise Reject('wrong-type', a[2], f'{show(a[2])[:40]} is {tb}', '(res T) for the body of try')
        return node(x, h, str(n), e, body), tb
    if h == 'compare':
        left, t = sub(a[0])
        if has_raw(t):
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}' + (', which has raw inside' if t != 'raw' else ''), 'a type with no raw inside for compare')
        return node(x, h, left, sub(a[1], t, ', the same type as the left side of compare')[0]), 'int'
    if h == 'muldiv':
        nums = [sub(y, 'int')[0] for y in a[:3]]
        if a[3] not in ROUNDS:
            raise Reject('bad-form', a[3], show(a[3])[:40], 'down, up, half_up or half_even as the last part of muldiv')
        return node(x, h, *nums, str(a[3])), 'int'

    n, t = sub(a[0])
    cases = cases_of(t)
    if h in ('get', 'with'):
        if len(cases) != 1:
            many = f', a type with {len(cases)} cases' if cases else ''
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}{many}', f'a data type with one case for {h}' + ('; match opens the others' if cases else ''))
        case, types = cases[0]
        if h == 'get':
            if a[1] not in case.fields:
                raise Reject('bad-field', a[1], f'{show(a[1])[:40]} is not a field of {case.name}',
                             'one of the fields of ' + case.name + ': ' + ', '.join(case.fields) if case.fields else f'{case.name} has no fields')
            i = case.fields.index(a[1])
            return node(x, h, n, i), types[i]
        fields_ok(x, a[1:], case, False)
        new = [(case.fields.index(p[0]), sub(p[1], types[case.fields.index(p[0])], f' for field {p[0]} of {case.name}')[0]) for p in a[1:]]
        changed = {str(p[0]) for p in a[1:]}
        return node(x, h, n, new, [i for i, c in enumerate(case.req) if used(c) & changed]), t

    if not cases:
        raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}', 'a data type, (opt T) or (res T) for match')
    form = '(match E ' + ' '.join('((' + ' '.join([c.name] + ['_'] * len(c.fields)) + ') E)' for c, _ in cases) + ')'
    want, names = f'every case of {t} once, in the declared order, and no other', [c.name for c, _ in cases]

    def bad(what, y, why):
        raise Reject(what, y, why, want, write(form, x))
    for i, arm in enumerate(a[1:]):
        if not isinstance(arm, list) or len(arm) != 2 or not isinstance(arm[0], list) or not arm[0] or not isinstance(arm[0][0], str):
            bad('bad-form', arm, f'{show(arm)[:40]} is not ((CASE BIND ...) E)')
        c = arm[0][0]
        if c not in names:
            bad('missing-case', arm, f'{c} is not a case of {t}')
        if c in names[:i]:
            bad('missing-case', arm, f'{c} is written twice')
        if c != names[i]:
            bad('missing-case', arm, f'{c} is written where {names[i]} must be')
    if len(a) - 1 < len(cases):
        bad('missing-case', x, f'{names[len(a) - 1]} is missing')
    arms, tout = [], None
    for arm, (c, types) in zip(a[1:], cases):
        binds, new = arm[0][1:], {}
        if len(binds) != len(types):
            raise Reject('wrong-count', arm[0], f'{c.name} has {len(binds)} names after it', f'{len(types)} names, one per field of {c.name}; _ for a value that is not used')
        for b, bt in zip(binds, types):
            if b != '_':
                new[name(b, new)] = bt
        body, tb = inner(arm[1], new)
        if tout and tb != tout:
            raise Reject('wrong-type', arm[1], f'{show(arm[1])[:40]} is {tb}', f'{tout}, the same type as the first case of match')
        tout = tb
        arms.append(([str(b) for b in binds], body))
    return node(x, h, n, arms), tout


def made_type(word, t):
    PARTS[f'({word} {t})'] = word, [t]
    return f'({word} {t})'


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


def start():
    """Forget the last program. Fault is declared before every program."""
    fault = Case('Fault', 0, ['code', 'what'], ['int', 'seq'])
    CTX.update(fn='', part='', io=False,       # the function or type being checked, its part; main takes raw
               all=set(), later=set(),        # names of all functions, and of all types and cases, in the file
               raw={'raw'},                    # raw and the declared types with raw inside
               data='',                        # the type being declared
               consts={}, later_consts=set(),  # constants declared so far: name -> (value, type); names of all in the file
               types={'Fault': [fault]}, cases={'Fault': (fault, 'Fault')})   # declared so far


start()   # so that read can be used by itself


def check_data(f, taken):
    """Check one data form and add its type and cases to what is known."""
    if len(f) < 3:
        raise Reject('bad-form', f, show(f)[:40], f'(data NAME CASE ...) with at least one case {CASE_FORM}')
    name = fresh(f[1], {}, taken)
    CTX['fn'] = CTX['data'] = str(name)
    cases = []
    for c in f[2:]:
        CTX['part'] = ''
        if not isinstance(c, list) or not c:
            raise Reject('bad-form', c, show(c)[:40], CASE_FORM)
        own = fresh(c[0], {}, taken | {d.name for d in cases} | ({name} if len(f) > 3 else set()))
        CTX['part'] = f'case {own}'
        case, seen = Case(str(own), len(cases)), {}
        cases.append(case)
        known = taken | {name} | {d.name for d in cases}
        for p in c[1:]:
            CTX['part'] = f'case {own}'
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(FIELD TYPE) or (requires E) in a case')
            if p[0] != 'requires':
                if case.req:
                    raise Reject('bad-form', p, 'a field after a requires', 'every field before the first requires',
                                 f'move {show(p)[:40]} at {at(p.pos)} before the first requires')
                n = str(fresh(p[0], seen, ()))
                seen[n] = typ(p[1])
                case.fields, case.ptypes = list(seen), list(seen.values())
                continue
            CTX['part'] = f'case {own} requires {len(case.req) + 1}'
            n, t = ck(p[1], seen, CTX['fns'], known)
            if t != 'bool':
                raise Reject('wrong-type', p[1], f'{show(p[1])[:40]} is {t}', 'bool for requires')
            case.req.append(n)
    CTX['types'][str(name)] = cases
    if any(has_raw(t) for c in cases for t in c.ptypes):
        CTX['raw'].add(str(name))
    CTX['cases'].update({c.name: (c, str(name)) for c in cases})
    CTX['data'] = ''


def check_const(f, taken):
    """Check one const form and add it to what is known."""
    if len(f) != 3:
        raise Reject('bad-form', f, show(f)[:40], CONST_FORM)
    name = fresh(f[1], {}, taken)
    CTX['fn'] = str(name)
    if not isinstance(f[2], str) or f[2] not in ('true', 'false') and not re.match('["0-9]|[-+][0-9]', f[2]):
        raise Reject('bad-form', f[2], f'{show(f[2])[:40]} is not a literal', 'a number, true, false or a text as the value of a constant')
    n, t = ck(f[2], {}, {}, taken)
    CTX['consts'][str(name)] = n[1], t


def check(forms):
    """Check a whole program. Returns the table of functions."""
    fns = CTX['fns'] = {}
    if not forms:
        raise Reject('no-main', (1, 1), 'the file has no function', MAIN_FORMS)
    named = [f for f in forms if isinstance(f, list) and len(f) > 1]
    CTX['all'] = {str(f[1]) for f in named if f[0] not in ('data', 'const') and isinstance(f[1], str)}
    CTX['later_consts'] = {str(f[1]) for f in named if f[0] == 'const' and isinstance(f[1], str)}
    CTX['later'] = {str(n) for f in named if f[0] == 'data' for n in [f[1]] + [c[0] for c in f[2:] if isinstance(c, list) and c] if isinstance(n, str)}
    for f in forms:
        CTX['fn'] = CTX['part'] = ''
        names = set(fns) | set(CTX['types']) | set(CTX['cases'])
        if isinstance(f, list) and f and f[0] == 'data':
            check_data(f, names)
            continue
        if isinstance(f, list) and f and f[0] == 'const':
            check_const(f, names)
            continue
        if not isinstance(f, list) or len(f) < 5 or f[0] != 'fn' or not isinstance(f[2], list):
            other = '' if isinstance(f, list) and f and f[0] == 'fn' else f', (data NAME CASE ...) or {CONST_FORM}'
            raise Reject('bad-form', f, show(f)[:40], FN_FORM + other)
        name = fresh(f[1], {}, names)
        CTX['fn'], CTX['part'] = str(name), 'parameters'
        taken = names | {name}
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
    return f'the expression at {at(e.pos)}' + (f', or a requires of {fn} that keeps such values out' if fn in fns and fns[fn]['params'] else '')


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
    if k == 'const':
        return e[1][1]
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
        return q.pair(i)[1] if isinstance(q, Map) else q.at(i)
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
        opened = {**env, e[1]: Seq(q.box, q.n, q.ver)}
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
    return ev_data(k, e, env, fns)


def ev_data(k, e, env, fns):
    """The forms on rows of any type, maps and data that ev does not know."""
    if k == 'make':
        return valid(Val(e[1], [ev(y, env, fns) for y in e[2]]), range(len(e[1].req)), e.pos, fns)
    if k == 'get':
        return ev(e[1], env, fns).vals[e[2]]
    if k == 'match':
        v = ev(e[1], env, fns)
        binds, body = e[2][v.case.i]
        return ev(body, {**env, **{b: x for b, x in zip(binds, v.vals) if b != '_'}}, fns)
    if k == 'try':
        v = ev(e[2], env, fns)
        return v if v.case is ERR else ev(e[3], {**env, e[1]: v.vals[0]}, fns)
    if k == 'with':
        old = ev(e[1], env, fns)
        vals = list(old.vals)
        for i, y in e[2]:
            vals[i] = ev(y, env, fns)
        return valid(Val(old.case, vals), e[3], e.pos, fns)
    if k == 'empty':
        return Seq(Box([]), 0) if e[1] == 'seq' else Map()
    if k == 'muldiv':
        a, b, c = [ev(y, env, fns) for y in e[1:4]]
        said, fix = f'(muldiv {a} {b} {c} {e[4]})', fix_at(e, fns)
        if c == 0:
            raise Stop('divide-by-zero', e, env, said, 'a divisor that is not 0', fix)
        q, r = divmod(abs(a * b), abs(c))
        twice = 2 * r - abs(c)   # above 0: nearer to q + 1; 0: a tie
        q += {'down': False, 'up': r > 0, 'half_up': twice >= 0, 'half_even': twice > 0 or twice == 0 and q % 2 == 1}[e[4]]
        q = q if (a * b < 0) == (c < 0) else -q
        if not MIN <= q <= MAX:
            raise Stop('overflow', e, env, f'{said} = {q}', f'a result from {MIN} to {MAX}', fix)
        return q
    v, *rest = [ev(y, env, fns) for y in e[1:]]
    if k == 'compare':
        a, b = order(v), order(rest[0])
        return (a > b) - (a < b)
    if k == 'mget':
        return v.get(rest[0])
    if k == 'mdel':
        return v.delete(rest[0])
    if k in ('set', 'mkey') and not 0 <= rest[0] < v.n:
        raise Stop('index-outside', e, env, f'index {rest[0]}, len {v.n}', 'an index from 0 to len - 1', fix_at(e, fns))
    if k == 'mkey':
        return v.pair(rest[0])[0]
    if k in ('set', 'mput'):
        try:
            return v.set(*rest) if k == 'set' else v.put(*rest)
        except MemoryError:
            raise Limit('out-of-storage', e)
    raise AssertionError(f'runner bug: node {k}')


def valid(v, which, pos, fns):
    """The new value v, after the requires numbered in which hold for it."""
    case = v.case
    if which:
        env = dict(zip(case.fields, v.vals))
        STACK.append([case.name, pos, ''])
        for i in which:
            STACK[-1][2] = f'requires {i + 1}'
            r = case.req[i]
            if not ev(r, env, fns):
                raise Stop('data-invalid', r, env, '', r.src, f'the value made at {at(pos)}, or requires {i + 1} of {case.name}')
        STACK.pop()
    return v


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
    start()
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
        return ['output', call(fns, 'main', [Raw(Box(array('q', list(data))), len(data))], (0, 0))]
    except Refuse as e:
        return ['refuse', e.args[0]]
    except (Reject, Stop, Limit) as e:
        return e.lines
    except RecursionError:
        return ['limit', 'what: program-too-large']
    except MemoryError:
        return ['limit', 'what: out-of-storage']


def text(path):
    return open(path, encoding='utf-8', errors='surrogateescape', newline='').read()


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
            put(2, got[1] if got[0] == 'refuse' else ('\n'.join(got) + '\n').encode('utf-8'))
        except OSError:
            pass   # the exit code still tells
        return {'stop': 1, 'refuse': 2, 'limit': 3}[got[0]]
    put(1, ('\n'.join(got) + '\n').encode('utf-8'))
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
        want, got = open(rep, encoding='utf-8').read().split('\n\n'), reports(folder).split('\n\n')
        diff = [w.split('\n')[0] for w, g in zip(want, got) if w.strip() != g.strip()]
        if len(want) != len(got):
            diff.append(f'{len(want)} reports expected, {len(got)} made')
        bad += len(diff)
        for d in diff:
            print(f'FAIL report {d}')
        print(f'{len(got) - len(diff)}/{len(want)} reports agree')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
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
