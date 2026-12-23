#!/usr/bin/env python3
"""Reference runner for the Malet core, following docs/03-core-spec.md (sections 1-12).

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
       ref.py --test FILE.mlt   run every test form of the program (section 12): `pass N tests, K faults` and exit
                                code 0, or `fail M of N tests, K faults`, the reports, and exit code 1
       ref.py --grant NAME=VALUE ... [--log FILE] [--tick MS] [--wait MS] [--most BYTES] FILE.mlt
                                run a program that acts on the real outside, or a service, with the capabilities
                                it is granted here and no others (section 12.8); see real.py
       ref.py --root DIR PATH   join DIR/PATH.mlt and every file it uses into one program on standard
                                output (section 5); when that fails, the report goes to the error
                                channel and the exit code is 2. The file DIR/pins is checked. With
                                pins:PATH for PATH, print the lines of pins for those files instead

shortcut: deep nesting is limited by Python's recursion limit, fine for the suite;
replace when programs get long.
shortcut: a run may store ROOM elements in all, an arbitrary number for this runner and not the
minimum of the specification; replace when that minimum has been measured.
"""
from array import array
from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import accumulate
import hashlib, os, re, sys, time

MIN, MAX = -2 ** 63, 2 ** 63 - 1
ROOM = 2 ** 27
RESERVED = set('fn requires ensures let loop next if and or not true false result int bool '
               'seq raw len at push done check refuse band bor bxor shl shr '
               'data get with match empty Some None Ok Err map opt res set mget mput mdel mkey compare muldiv const try use export file '
               'actor files clock random net post store gate term do narrow test fake acted stopped failed par'.split())
NOT_LOCAL = {'true', 'false', 'result', 'requires', 'ensures'}   # the reserved words that no local and no field can have as its name
STEPS = {'let': '(let NAME E)', 'done': '(done C E)', 'try': '(try NAME E)', 'check': '(check NAME RAW COND ELSE)'}   # the steps of a block, section 6
WHOLE = {'let': '(let NAME E REST)', 'done': '(if C E REST)', 'try': '(try NAME E REST)', 'check': '(check NAME RAW COND REST ELSE)'}   # each step as one expression
A_STEP = '(let NAME E), (done C E), (try NAME E) or (check NAME RAW COND ELSE)'
INT_RE = re.compile(r'0|-?[1-9][0-9]*|0x(0|[1-9a-f][0-9a-f]*)')
NAME_RE = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
OPS = {**{o: ('int', 'int') for o in ('+', '-', '*', '/', '%', 'band', 'bor', 'bxor', 'shl', 'shr')},
       **{o: ('int', 'bool') for o in ('<', '<=', '>', '>=')}}
FORMS = {w.split()[0][1:].rstrip(')'): w for w in (   # the words of rows, maps, data, muldiv, par and seq, with the form of each
    '(len E)', '(at E I)', '(push E V)', '(set E I V)', '(get E FIELD)', '(with E (FIELD V) ...)',
    '(match E ((CASE BIND ...) E) ...)', '(empty TYPE)', '(Some E)', '(None TYPE)', '(Ok E)', '(Err TYPE FAULT)', '(try NAME E BODY)',
    '(mget M K)', '(mput M K V)', '(mdel M K)', '(mkey M I)', '(compare A B)', '(muldiv A B C ROUND)', '(par NAME A B E)', '(seq TYPE E ...)')}
ROUNDS = ('down', 'up', 'half_up', 'half_even')
TYPES = ('int', 'bool', 'seq', 'raw', 'actor')
NEW = set(FORMS) - {'len', 'at', 'push'}
SHAPES = {'seq': 1, 'map': 2, 'opt': 1, 'res': 1}   # words that make a type from other types
PARTS = {'seq': ('seq', ['int'])}            # what the text of a made type stands for: (word, part types)
HIGH_RE = re.compile(r'(?:\\[89a-f][0-9a-f]){2,4}')      # escapes that could spell one character
HIDDEN_RE = re.compile('[\x80-\x9f\xad\u061c\u180e\u200b-\u200f\u2028-\u202e\u2060-\u206f\ufeff\ufff9-\ufffb\U000e0000-\U000e007f]')   # section 2
WORD_RE = re.compile(r'[()"]|[^ \t\n\r()"][^ \t\n\r()]*')   # a " here opens a text, see text_end
NAME_RULE = 'a name of letters, digits and _, not starting with a digit, not a reserved word'
LOCAL_RULE = 'a name of letters, digits and _, not starting with a digit, and not true, false, result, requires or ensures'
MAIN_FORMS = '(fn main () TYPE (ensures E) BODY) with TYPE int or bool, or (fn main ((NAME raw)) seq (ensures E) BODY), or (fn main ((NAME CAPABILITY) ...) (res int) (ensures E) BODY), or start and turn'
START_FORM = '(fn start ((NAME CAPABILITY) ...) S (ensures E) BODY), or (res S) in place of S; no post, no term and no actor'
TURN_FORM = '(fn turn ((NAME S) (NAME Event) (NAME CAPABILITY) ...) S (ensures E) BODY); no files, no net, no term and no actor'
TEST_FORM = '(test NAME ((NAME (fake CAPABILITY E ...)) ...) E)'
FN_FORM = '(fn NAME ((PARAM TYPE) ...) TYPE (requires E)... (ensures E)... BODY)'
TOP = ('fn', 'data', 'const', 'use', 'export', 'file', 'note', 'test')   # words that start a top-level form
FILE_RE = re.compile(r'(?:\A|(?<=[\r\n]))\(file ([!#-\x27*-~]+)\)(?=[\r\n]|\Z)')   # the line that starts a file
PATH_RE = re.compile(NAME_RE.pattern + '(/' + NAME_RE.pattern + ')*')
SEP = '\x01'                                 # PATH SEP NAME is a name in the whole program; no source text has this character
KEY_RE = re.compile('([A-Za-z0-9_/]+)' + SEP + '([A-Za-z0-9_]+)')
CONST_FORM = '(const NAME LITERAL)'
CASE_FORM = '(CASE (FIELD TYPE) ... (requires E) ...)'
TYPE_FORM = 'int, bool, seq, raw, a data type declared earlier, (seq TYPE), (map TYPE TYPE), (opt TYPE) or (res TYPE)'
ACTIONS = {   # the actions of each capability (section 12): VERB -> (parts after it, result). A result (res T) can fail.
    'files': {'read': ('PATH', '(res raw)'), 'list': ('PATH', '(res (seq seq))'),
              'create': ('ACTOR PATH BYTES', '(res int)'), 'replace': ('ACTOR PATH BYTES', '(res int)')},
    'clock': {'now': ('', 'int')},
    'random': {'bytes': ('COUNT', 'seq')},
    'net': {'fetch': ('ACTOR DEST BYTES WAIT', '(res raw)')},
    'post': {'reply': ('ID BYTES', 'bool'), 'ask': ('ACTOR TAG DEST BYTES WAIT', 'int')},
    'store': {'append': ('ACTOR TOPIC BYTES', '(res int)'), 'save': ('ACTOR BYTES', '(res int)'), 'erase': ('ACTOR NO', '(res int)'),
              'read': ('FROM COUNT', '(res (seq Entry))'), 'size': ('', 'int'), 'saved': ('', 'int')},
    'gate': {'actor': ('NAME', 'actor')},
    'term': {'line': ('ACTOR', '(res raw)'), 'say': ('ACTOR BYTES', '(res int)')}}
PART_TYPES = {'ACTOR': 'actor', **dict.fromkeys(('PATH', 'BYTES', 'DEST', 'TOPIC', 'NAME'), 'seq')}   # the others are int
FAKE_PART = {'files': '(map seq seq)', 'net': '(map seq seq)', 'clock': 'int', 'random': 'int', 'term': 'seq', 'actor': 'seq', 'raw': 'seq'}
FAULTS = {1: 'not found', 2: 'already there', 3: 'not allowed', 4: 'timed out', 5: 'no room', 6: 'cut off'}
LINE = 2 ** 20                               # the longest line of term, without its line feed
RUN = {}                                     # the test being run: fallible actions so far, the one that must fail, its place, its world
CTX = {}                                     # where the checker is and what it knows, see start
USED = [0]                                   # elements stored by this run
LATE = []                                    # when the running round must have ended, if it must (time.monotonic)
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


ACTOR = Case('actor', 0, ['name'])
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


def on_time():
    if LATE and time.monotonic() > LATE[0]:
        raise Limit('out-of-time')


class Node(tuple):
    """A checked expression: the tuple the runner walks, plus its place and source text."""
    src = property(lambda n: show(n.x))


def node(x, *parts):
    n = Node(parts)
    n.pos, n.x = x.pos, x
    return n


def show(x):
    return str(x) if isinstance(x, str) else '(' + ' '.join(show(y) for y in x) + ')'


def at(pos):
    """LINE:COLUMN, or PATH:LINE:COLUMN in a program of several files."""
    return ':'.join(map(str, pos))


def top():
    """The start of the file being checked."""
    return (CTX['file'], 1, 1) if CTX['file'] else (1, 1)


def spelled(lines, view):
    """The lines of a report with the names of types and cases as the file view must write them."""
    names = {q: p for p, q in CTX['uses'].get(view, {}).items()}
    return [KEY_RE.sub(lambda m: m[2] if m[1] == view else f'{names.get(m[1], m[1] if '/' in m[1] else '/' + m[1])}.{m[2]}', x) for x in lines]


def bare(name):
    return name.rpartition(SEP)[2]


class Reject(Exception):
    def __init__(self, what, x, why, want, fix=None):
        pos = x if isinstance(x, tuple) else x.pos
        where = at(pos) + (f" {CTX['fn']} {CTX['part']}".rstrip() if CTX['fn'] else '')
        self.lines = spelled(['reject', 'what: ' + what, 'where: ' + where, 'why: ' + why, 'want: ' + want,
                              'fix: ' + (fix or 'the text at ' + at(pos))], CTX['file'])


def running(n):
    """The where: of a running program: place, function, part, and the calls that led there."""
    calls = ''.join(f', called from {at(p)} {bare(STACK[i - 1][0])}' for i, (_, p, _) in
                    reversed(list(enumerate(STACK))) if i > 0)
    return f'{at(n.pos)} {bare(STACK[-1][0])} {STACK[-1][2]}{calls}'


def used(n, kind='var'):
    """What a checked expression uses: the names of its values, or for kind const its (name, value) pairs."""
    out, todo = set(), [n]
    while todo:
        n = todo.pop()
        if isinstance(n, Node) and n[0] == kind:
            out.add(n[1])
        elif isinstance(n, (tuple, list)):
            todo.extend(n)
    return out


class Stop(Exception):
    def __init__(self, what, n, env, why, want, fix):
        self.own = len(STACK) == 1 or STACK[1][0] in CTX['cases']   # in a test: the test's own mistake, or a requires of data it makes
        shown = {k: env[k] for k in used(n) & set(env) if not isinstance(env[k], Cap)} | dict(used(n, 'const'))
        vals = ', '.join(f'{k} = {fmt(shown[k])}' for k in sorted(shown))
        self.lines = spelled(['stop', 'what: ' + what, f'where: {running(n)}',
                              'why: ' + ('; '.join(x for x in (why, vals) if x) or 'the condition is false; it uses no names'), 'want: ' + want, 'fix: ' + fix], n.pos[0])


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


def declares(toks, i):
    """The ( at i is in column 1 and starts a declaration. No other form has such a word and two parts or more after it."""
    after = toks[i + 1:i + 4]
    return toks[i].pos[-1] == 1 and len(after) == 3 and after[0] in ('fn', 'data', 'const', 'test') and after[1] not in '()' and after[2] != ')'


def unbalanced(toks):
    """The report for a file whose brackets do not balance, or None if it only has ) left over after complete top-level forms.
    A ( in column 1 before a word of TOP is taken as the start of a top-level form, so the form that is open there is the one
    that is not closed. A file must close its own forms."""
    want, depth, end = 'one ) for every (', 0, 'the end of the file'
    first = form = closed = outside = None   # the bracket form being read; the last form that starts with a word of TOP,
    extra = 0                                # where it was closed, what follows it that is no such form, and the ) left over

    def name(i):
        k = 2 if toks[i + 1:i + 2] and toks[i + 1] in ('use', 'export', 'note') else 3
        return ' '.join(t for t in toks[i + 1:i + k] if NAME_RE.fullmatch(t)) if toks[i + 1:i + 2] and toks[i + 1] in TOP else 'the form'

    def left():   # something stands outside the form that a ) closed too early
        if outside and extra:
            it = f'{name(form)} at {at(toks[form].pos)}'
            return Reject('unbalanced-brackets', outside, f'this stands outside {it}, which is already closed at {at(closed)}', want,
                          f'remove {extra} ) from {it}, somewhere before {at(outside.pos)}')
    for i, t in enumerate(toks):
        if t == '(':
            starts_form = toks[i + 1:i + 2] and toks[i + 1] in TOP
            if depth and t.pos[-1] == 1 and starts_form:
                end = at(t.pos) if toks[i + 1] != 'file' else end
                break
            if not depth:
                first = i
                if starts_form:
                    if left():
                        return left()
                    form, outside, extra = i, None, 0
                else:
                    outside = outside or t
            depth += 1
        elif t != ')':
            outside = outside or (None if depth else t)
        elif depth:
            depth -= 1
            closed = t.pos if not depth and first == form else closed
        elif form is None or toks[form].pos[1:] == (0, 1):
            return Reject('unbalanced-brackets', t, ') with no ( before it', want, f'remove the ) at {at(t.pos)}')
        else:
            extra += 1
    if left() or not depth:
        return left()
    return Reject('unbalanced-brackets', toks[first], f'{name(first)} is not closed before {end}: {depth} ) missing', want,
                  f"add {depth} ) to {name(first)} at {at(toks[first].pos)}, somewhere before {end}")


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
    depth, start, surplus, odd, inside = 0, True, False, False, False   # start: no form of this file yet
    for i, t in enumerate(toks):
        if t == '(':
            if depth:
                inside = inside or declares(toks, i)
            else:
                start = t.pos[-2:] == (0, 1)
                odd = odd or toks[i + 1:i + 2] == [] or toks[i + 1] not in TOP
            depth += 1
        elif t == ')' and depth:
            depth -= 1
        elif not depth:   # a ) left over is nothing after a complete form, a fault when something else stands outside the forms
            surplus, odd = surplus or t == ')', odd or start or t != ')'
    if (depth or inside or surplus and odd) and (wrong := unbalanced(toks)):
        raise wrong
    pos = 0

    def one():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != '(':
            return t
        out = L()
        out.pos = t.pos
        while True:
            if pos >= len(toks) or toks[pos] == '(' and toks[pos].pos[1:] == (0, 1):   # the end of the file, or the line of the next one
                raise unbalanced(toks)
            if toks[pos] == ')':
                pos += 1
                return out
            out.append(one())

    forms = []
    while pos < len(toks):
        if toks[pos] == ')':   # left over after a complete form
            pos += 1
        else:
            forms.append(one())
    return forms


def place(src, i):
    """(line, column) of character i, both from 1. A line ends at LF, CR LF, or CR alone.
    In a program of several files (path, line, column), where the (file PATH) line is line 0."""
    begins, paths = starts(src)
    j = bisect_right(begins, i) - 1
    start = begins[j] if j >= 0 else 0
    ends = [m.end() for m in re.finditer(r'\r\n|\r|\n', src[start:i])]
    pos = len(ends) + (j < 0), i - start - (ends[-1] if ends else 0) + 1
    return pos if j < 0 else (paths[j], *pos)


@lru_cache(1)
def starts(src):
    """Where each (file PATH) line begins, and its PATH."""
    found = list(FILE_RE.finditer(src))
    return [m.start() for m in found], [m[1] for m in found]


# ---------- checking ----------

def key(w):
    """The name in the whole program of what the word w names in the file being checked: w itself in a
    program without (file PATH), and for a word that cannot name a declared thing."""
    if w in RESERVED or w in BUILT_IN or not CTX['file']:
        return w
    if NAME_RE.fullmatch(w):
        return CTX['file'] + SEP + w
    p, _, n = w.partition('.')
    if not NAME_RE.fullmatch(p) or not NAME_RE.fullmatch(n):
        return w
    uses = CTX['uses'][CTX['file']]
    if p not in uses:
        raise Reject('unknown-file', w, f'no use line of this file gives {p}.', 'the last part of the PATH of a use line, or its as name, before the dot' + (f': {", ".join(uses)}' if uses else ''))
    CTX['used'].add(uses[p])
    if n not in CTX['exports'][uses[p]]:
        raise Reject('not-exported', w, f'{n} is not given by the export line of {uses[p]}', f'a name that {uses[p]} exports, or a case of a type that it exports')
    return uses[p] + SEP + n


def opened(t, x):
    """Opening the value x of type t needs a use line for the file that declares t."""
    path = t.partition(SEP)[0]
    if SEP in t and t[0] != '(' and path != CTX['file']:
        if path not in CTX['uses'][CTX['file']].values():
            raise Reject('unknown-file', x, f'{show(x)[:40]} is {t}, and this file has no use line for {path}',
                         f'a use line for the file that declares a type, to open its values', f'add (use {path}) at the start of {CTX["file"]}')
        CTX['used'].add(path)


def fresh(n, seen, taken=None):
    """Check that n can be a new name. taken: the names of all declarations so far, for a new declaration;
    without it n is a local name or a field, which is never read where those are."""
    rule, banned = (LOCAL_RULE, NOT_LOCAL) if taken is None else (NAME_RULE, RESERVED)
    if not isinstance(n, str):
        raise Reject('bad-name', n, 'a bracket form where a name must be', rule)
    if not NAME_RE.fullmatch(n) or n in banned:
        raise Reject('bad-name', n, n + (' is a reserved word' if n in RESERVED else ' is not a name'), rule,
                     f'rename {n} at {at(n.pos)} and every use of it')
    k, taken = key(n), taken or ()
    if n in seen or k in taken or k in CTX['consts']:
        kind, want = 'already visible here', 'a name that no visible value and no earlier constant has'
        if k in taken:
            kind, but = 'the name of this function or an earlier one', 'function'
            if k in CTX['types'] or k in CTX['cases'] or CTX['data'] and k not in CTX['fns']:
                kind, but = 'the name of a type or a case', 'function, type or case'
            if k in CTX['tests']:
                kind, but = 'the name of a test', 'function, type, case or test'
            want = f'a name that no visible value and no earlier {but} has'
        elif k in CTX['consts']:
            kind = 'the name of a constant'
        raise Reject('name-in-use', n, f'{n} is {kind}', want, f'rename {n} at {at(n.pos)} and every use of it')
    return n


def said(x, t):
    """For why: the expression x has the type t."""
    return f'{show(x)[:40]} is {t}{from_loop(x, t)}'


def from_loop(x, t):
    """For why: the accumulator that gave x its type t, when x is a loop without FINAL or a let that ends in one."""
    while head(x) == 'let':
        x = x[-1]
    if head(x) == 'loop' and not loop_parts(x)[1]:
        return f'; the loop at {at(x.pos)} gives its first accumulator {x[4][0][0]}, which is {t}'
    return ''


def write(form, x):
    """The fix: line for when only one form is right."""
    return f'write {form} at {at(x.pos)}'


def typ(t, cap=False, actor=True):
    """Check a type. Returns its text, which is the same for the same type.
    cap: a capability may be written here; actor: an actor may."""
    if isinstance(t, str):
        if t in ACTIONS and cap:
            return str(t)
        if t in ACTIONS or t == 'actor' and not actor:
            raise Reject('capability-escape', t, f'{t} is written where a value could be kept' if t == 'actor' else f'{t} is a capability, and this is not the type of a parameter',
                         'actor only as a parameter, a result, or inside opt and res' if t == 'actor' else 'a capability only as the whole type of a parameter of fn')
        k = key(t)
        if t in TYPES or k in CTX['types']:
            return str(k)
        if not NAME_RE.fullmatch(t) and k == t or t in RESERVED:
            raise Reject('bad-form', t, show(t), TYPE_FORM)
        why = f'{t} is not a type declared before this place'
        if k == CTX['data']:
            why = f'{t} is the type being declared; a type cannot hold itself'
        elif k in CTX['cases']:
            why = f"{t} is a case of the type {CTX['cases'][k][1]}, not a type"
        elif k in CTX['later']:
            why = f'{t} is declared later; only earlier types can be used'
        raise Reject('unknown-type', t, why, TYPE_FORM)
    if not t or not isinstance(t[0], str) or t[0] not in SHAPES:
        raise Reject('bad-form', t, show(t)[:40], TYPE_FORM)
    h, k = str(t[0]), SHAPES[t[0]]
    if len(t) - 1 != k:
        raise Reject('wrong-count', t, f'{h} has {len(t) - 1} types after it', '(map TYPE TYPE)' if k == 2 else f'({h} TYPE)')
    args = [typ(y, actor=actor and h in ('opt', 'res')) for y in t[1:]]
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


def has_actor(t):
    return t == 'actor' or any(map(has_actor, parts(t)[1]))


def in_contract():
    return re.search(r'(^| )(requires|ensures) [0-9]+$', CTX['part'])


def contract(x, why):
    raise Reject('action-in-contract', x, why, 'a condition that touches nothing outside: no do, and no capability handed on')


def outside_par(x, why):
    """Stop here if x is inside the E of a par, where nothing that acts may be named."""
    if CTX['par']:
        raise Reject('action-in-par', x, why + ', and this is inside a par',
                     'only values with no actor and no capability inside the E of par; act before the par, or on the row it gives')


def cap(x, seen, wanted=None):
    """Check a place where a capability is handed on: NAME or (narrow CAP TEXT). Returns (node, type)."""
    if isinstance(x, str) and seen.get(x) in ACTIONS:
        if in_contract():
            contract(x, f'{x} is {seen[x]}, a capability')
        outside_par(x, f'{x} is {seen[x]}, a capability')
        n, t = node(x, 'var', str(x)), seen[x]
    elif isinstance(x, list) and x and x[0] == 'narrow':
        form = '(narrow CAP TEXT) with a text or a constant'
        if not in_contract():   # there the name inside is reported
            outside_par(x, 'narrow gives a capability')
        if len(x) != 3:
            raise Reject('wrong-count', x, f'narrow has {len(x) - 1} parts after it', '2 parts after narrow: ' + form)
        inner, t = cap(x[1], seen)
        if t not in ('files', 'net'):
            raise Reject('wrong-type', x[1], f'{show(x[1])[:40]} is {t}', 'files or net for narrow')
        if not isinstance(x[2], str) or x[2] in seen:
            raise Reject('bad-form', x[2], f'{show(x[2])[:40]} is not known before the program runs', form)
        if CTX['consts'].get(key(x[2]), ('', '', ''))[2]:
            raise Reject('bad-form', x[2], f'{x[2]} is a constant written as a row, not as a text', form)
        n, tt = ck(x[2], {}, {})
        if tt != 'seq':
            raise Reject('wrong-type', x[2], f'{show(x[2])[:40]} is {tt}', 'a text for narrow')
        value = n[1] if n[0] == 'lit' else n[1][1]
        text = bytes(iter(value.items()))
        good, kind, form = (
            (text[-1:] == b'/' and path_ok(text[:-1]), 'folder', 'a folder path that ends with /, such as "orders/"') if t == 'files' else
            (net_part_ok(text), 'relative path', 'after another narrow of net, folders that end with /, such as "v1/"') if inner[0] == 'narrow' else
            (net_start_ok(text), 'start of a destination', 'SCHEME://HOST/ with a whole host, then folders that end with / if needed, such as "https://pay.example/"'))
        if not good:
            raise Reject('bad-form', x[2], f'{show(x[2])[:40]} is not a {kind}', form)
        n = node(x, 'narrow', inner, text)
    else:
        n, t = ck(x, seen, CTX['fns'])
        raise Reject('wrong-type', x, f'{show(x)[:40]} is {t}', f'{wanted or "a capability"}: the name of a parameter, or (narrow CAP TEXT)')
    if wanted and t != wanted:
        raise Reject('wrong-type', x, f'{show(x)[:40]} is {t}', wanted)
    return n, t


def must_use(name, t, *nodes):
    """A name for a (res T) must be used where it is visible: a failure is never lost without a word."""
    if parts(t)[0] == 'res' and str(name) not in used(nodes):
        raise Reject('unused-result', name, f'{name} is {t} and is never used', 'match or try on it; to go on after a failure write the case ((Err _) E)')


def path_ok(p):
    """The path rules of section 12."""
    try:
        p = p.decode('utf-8')
    except UnicodeDecodeError:
        return False
    return all(s not in ('', '.', '..') and not re.search(r'[\0-\x1f\x7f\\:]', s) for s in p.split('/'))


def dest_ok(d):
    """The destination rules of section 12."""
    segments = re.split(rb'[?#]', d)[0].lower().replace(b'%2e', b'.').split(b'/')
    return bool(d) and not re.search(rb'[^!-~]|\\', d) and b'.' not in segments and b'..' not in segments


ENCODED = re.compile(rb'%2[ef]|%5c', re.I)   # . / and \ that the other side may decode into a way out of the root
REPLY = re.compile(rb'(?:(?!204|205|304)[2-5][0-9]{2} (?:html|text|json|css|js|svg|png)\n|(?:204|205|304) (?:html|text|json|css|js|svg|png)\n\Z)')
HOST = re.compile(rb'[a-z][a-z0-9+.-]*://([a-z0-9][a-z0-9._-]*|\[[0-9a-f:.]+\])(:[0-9]+)?/', re.I)


def net_part_ok(t):
    """Folders that narrow adds after a host. No : inside, so :// is in a root once for each host it names."""
    return t[-1:] == b'/' and path_ok(t[:-1]) and dest_ok(t) and not re.search(rb'[?#]', t) and not ENCODED.search(t)


def net_start_ok(t):
    m = HOST.match(t)
    return bool(m) and (m.end() == len(t) or net_part_ok(t[m.end():]))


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


def ck(x, seen, fns, tail=0):
    """Check one expression. Returns (node to run, type). tail: 1 when giving the value here ends the function,
    the test or the loop, so that done and try can stand in its blocks; 2 when refuse is allowed here too."""
    n, t = ck_any(x, seen, fns, tail)
    if has_actor(t):
        outside_par(x, f'{show(x)[:40]} is {t}')
    return n, t


def ck_any(x, seen, fns, tail):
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
        if seen.get(x) in ACTIONS:
            if in_contract():
                contract(x, f'{x} is {seen[x]}, a capability')
            outside_par(x, f'{x} is {seen[x]}, a capability')
            raise Reject('capability-escape', x, f'{x} is {seen[x]}, a capability, and here it would be kept, returned or chosen',
                         'a capability only after do, or handed to a parameter of the same type')
        if x in seen:
            return node(x, 'var', str(x)), seen[x]
        k = key(x)
        if k in CTX['consts']:
            value, t, _ = CTX['consts'][k]
            return node(x, 'const', (str(x), value)), t
        if re.fullmatch(r'[-+]?0[xX].*', x):
            raise Reject('bad-number', x, x, '0x0, or 0x and digits 0-9 a-f not starting with 0, with no sign in front')
        if re.fullmatch(r'[-+]?[0-9].*', x):
            raise Reject('bad-number', x, x, '0, or digits not starting with 0, with an optional - in front')
        why = f'{x} is not visible here'
        if x == 'result':
            why = 'result is known only inside ensures'
        elif k in CTX['all']:
            why = f'{x} is a function, not a value'
        elif k in CTX['later_consts']:
            why = f'{x} is a constant declared later; only earlier constants can be used'
        elif x in CTX['gone']:
            why = f'{x} belongs to one round of the loop, and FINAL runs after the last round'
        elif k in CTX['cases'] or x == 'None':
            form = made(CTX['cases'][k][0]) if k in CTX['cases'] else FORMS[x]
            raise Reject('unknown-name', x, f'{x} is a case, not a value by itself', form, write(form, x))
        raise Reject('unknown-name', x, why, ('a field of this case' if CTX['data'] else 'a parameter of this function') +
                     ', a constant declared earlier, or a name made before this place by let, try, check, match, loop or par, inside its block')
    if not x or not isinstance(x[0], str) or x[0][0] == '"':
        raise Reject('bad-form', x, show(x)[:40], '(WORD part ...)')
    h, a = key(x[0]), x[1:]

    def need(k):
        if len(a) != k:
            raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', f'{k} parts after {h}' + (f': {FORMS[h]}' if h in NEW else ''))

    def sub(y, wanted=None, note='', tail=0):
        n, t = ck(y, seen, fns, tail)
        if wanted and t != wanted:
            raise Reject('wrong-type', y, said(y, t), f'{wanted}{note or " for " + h}')
        return n, t

    if h in OPS:
        need(2)
        tin, tout = OPS[h]
        return node(x, 'op', str(h), sub(a[0], tin)[0], sub(a[1], tin)[0]), tout
    if h in ('and', 'or'):
        if len(a) < 2:
            raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', f'2 or more parts after {h}')
        return node(x, str(h), *[sub(y, 'bool')[0] for y in a]), 'bool'
    if h in ('=', '!='):
        need(2)
        left, t = sub(a[0])
        if t not in ('int', 'bool'):
            raise Reject('wrong-type', a[0], said(a[0], t), f'int or bool for {h}; other types without raw are compared as ({h} (compare A B) 0)')
        return node(x, 'op', str(h), left, sub(a[1], t, f', the same type as the left side of {h}')[0]), 'bool'
    if h in STEPS and (h, len(a)) != ('check', 5) or h == 'next':
        if h not in ('let', 'try') or len(a) < 3:
            raise stray(x)
        n, t = steps([cut(x)] + a[2:], seen, fns, tail, own=True)
        n.x = x
        return n, t
    if h == 'seq':   # a row written directly; where a type stands typ reads the word
        if not a:
            raise Reject('wrong-count', x, 'seq has 0 parts after it', FORMS[h])
        f = a[0]
        if not a_type(f) if isinstance(f, list) else f in ('true', 'false') or f[0] in '"+-0123456789' or f in seen and f not in TYPES and key(f) not in CTX['types']:
            raise Reject('bad-form', x, f'the first part of seq is {show(f)[:40]}, which is not a type', '(seq TYPE E ...): the type of one value, then the values',
                         f'put the type of the values before {show(f)[:40]} at {at(f.pos)}, as in (seq int 1 2 3)')
        t = typ(f, actor=False)
        return node(x, 'row', t == 'int', [sub(y, t)[0] for y in a[1:]]), 'seq' if t == 'int' else made_type('seq', t)
    if h in FORMS:
        return ck_data(x, str(h), a, need, sub, lambda ys, names, tail=tail: steps(ys, {**seen, **names}, fns, tail),
                       lambda n, names: fresh(n, {**seen, **names}))
    if h in CTX['cases']:
        case, t = CTX['cases'][h]
        fields_ok(x, a, case, True)
        where = [case.fields.index(p[0]) for p in a]
        vals = [sub(p[1], case.ptypes[i], f' for field {p[0]} of {h}')[0] for p, i in zip(a, where)]
        return node(x, 'make', case, vals, [where.index(i) for i in range(len(a))]), t
    if h == 'not':
        need(1)
        return node(x, 'not', sub(a[0], 'bool')[0]), 'bool'
    if h == 'if':
        if len(a) < 3 or len(a) % 2 == 0:
            even = len(a) % 2 == 0
            raise Reject('wrong-count', x, f'if has {len(a)} parts after it', 'an odd number of parts after if, at least 3: (if C A ... ELSE), each one expression'
                         + '; the final ELSE is missing' * even, f'add the final ELSE, the value when no condition is true, as the last part of the if at {at(x.pos)}' if even else None)
        ways, t = [], None
        for c, y in zip(a[::2], a[1::2]):
            c = sub(c, 'bool', ' for the condition of if')[0]
            y, t = sub(y, t, ', the same type as the other branch of if', tail)
            ways.append((c, y))
        n = sub(a[-1], t, ', the same type as the other branch of if', tail)[0]
        for c, y in reversed(ways):   # (if C1 A C2 B ELSE) is (if C1 A (if C2 B ELSE))
            n = node(x, 'if', c, y, n)
        return n, t
    if h == 'check':
        n = fresh(a[0], seen)
        v = sub(a[1], 'raw')[0]
        opened = {**seen, n: 'seq'}
        c, tc = ck(a[2], opened, fns)
        if tc != 'bool':
            raise Reject('wrong-type', a[2], said(a[2], tc), 'bool for the condition of check')
        good, t = ck(a[3], opened, fns, tail)
        return node(x, 'check', str(n), v, c, good, sub(a[4], t, ', the same type as the other branch of check', tail)[0]), t
    if h == 'refuse':
        if tail < 2:
            raise Reject('bad-form', x, 'refuse is not in the last place of the body of a main that takes raw',
                         'refuse as the body of (fn main ((NAME raw)) seq ...), or last in it through if, let, done, check or match')
        need(1)
        return node(x, 'refuse', sub(a[0], 'seq')[0]), 'seq'
    if h == 'loop':
        if len(a) < 5:
            raise Reject('wrong-count', x, f'loop has {len(a)} parts after it', '(loop NAME A B ((ACC INIT) ...) STEP ... (next E ...) FINAL), where only STEP and FINAL can be left out')
        var = fresh(a[0], seen)
        lo, hi = sub(a[1], 'int', ' for the first value of loop')[0], sub(a[2], 'int', ' for the last value of loop')[0]
        if not isinstance(a[3], list) or not a[3]:
            raise Reject('bad-form', a[3], show(a[3])[:40], '((ACC INIT) ...) with at least one accumulator')
        inner, accs, types = {**seen, var: 'int'}, [], []
        for p in a[3]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(ACC INIT)')
            n = fresh(p[0], inner)
            if isinstance(p[1], str) and p[1] in inner and p[1] not in seen:
                raise Reject('unknown-name', p[1], f'{p[1]} belongs to this loop; an INIT is worked out before the loop starts',
                             'only names visible outside the loop')
            init, t = sub(p[1])  # INIT sees only names outside the loop
            inner[n] = t
            accs.append((str(n), init, t))
            types.append(t)
        final, gives, note = None, types[0], f'the type of the first accumulator {accs[0][0]}'
        parts_, last = loop_parts(x)
        if head(parts_[-1]) != 'next' and any(head(y) == 'next' for y in last):   # not a FINAL: a wrong form stands before next
            ending(parts_[-1], inner, fns, accs)
        if last:   # before the steps, because done needs its type
            around, CTX['gone'] = CTX['gone'], CTX['gone'] | {var} | {y[1] for y in parts_ if head(y) in ('let', 'try', 'check') and len(y) > 1 and isinstance(y[1], str)}
            final, gives = steps(last, {**seen, **{n: t for n, _, t in accs}}, fns, 1)
            CTX['gone'] = around
            note = 'the type of FINAL of this loop'
        body = steps(parts_, inner, fns, 1, (gives, note), accs)[0]
        for p, t in zip(a[3], types):
            must_use(p[0], t, body, final)
        return node(x, 'loop', str(var), lo, hi, accs, body, final), gives
    if h in ('do', 'narrow', 'fake', 'acted', 'stopped', 'failed'):
        return ck_act(x, str(h), a, need, sub, seen)
    if h in RESERVED:
        raise Reject('bad-form', x, f'{h} cannot start an expression', 'an operator, if, let, loop, check, ' + ', '.join(FORMS) + ', do, a case, or a function call')
    if h not in fns:
        if h in CTX['types']:
            forms = ' or '.join(made(c) for c in CTX['types'][h])
            raise Reject('unknown-function', x[0], f'{h} is a type; its values are made by its cases', forms)
        why = f'{h} is not a function or case declared before this place' if h in CTX['later'] else f'{h} is not a function declared before this one'
        if h in CTX['all']:
            why = f'{h} is this function or is declared later; only earlier functions can be called'
        elif x[0] in seen or h in CTX['consts']:
            why = f'{h} is a value, not a function'
        raise Reject('unknown-function', x[0], why, 'a function or case declared earlier in the file')
    if len(a) != len(fns[h]['ptypes']):
        raise Reject('wrong-count', x, f'{h} is called with {len(a)} values', f"{len(fns[h]['ptypes'])} values, one per parameter of {h}")
    if h in CTX['entry'] and not CTX['test']:
        raise Reject('unknown-function', x[0], f'{h} is called by the system', 'a function that is not the start of the program; only a test calls start, turn, or a main with capabilities')
    args = [cap(y, seen, t)[0] if t in ACTIONS else sub(y, t, f" for parameter {p} of {h}")[0] for y, t, p in zip(a, fns[h]['ptypes'], fns[h]['params'])]
    return node(x, 'call', str(h), args), fns[h]['ret']


def ck_act(x, h, a, need, sub, seen):
    """Check do, and the forms that only a test may use."""
    if h == 'narrow':
        outside_par(x, 'narrow gives a capability')
        raise Reject('capability-escape', x, 'narrow gives a capability, and here it would be kept, returned or chosen',
                     'narrow only after do, or handed to a parameter of the same type')
    if h == 'do':
        if in_contract():
            contract(x, 'do acts on the world outside')
        outside_par(x, 'do acts on the world outside')
        if len(a) < 2:
            raise Reject('wrong-count', x, f'do has {len(a)} parts after it', '(do CAP VERB E ...)')
        c, t = cap(a[0], seen)
        verbs = ACTIONS[t]
        if not isinstance(a[1], str) or a[1] not in verbs:
            raise Reject('unknown-verb', a[1], f'{show(a[1])[:40]} is not an action of {t}', f'an action of {t}: ' + ', '.join(verbs))
        takes, gives = verbs[a[1]]
        takes = takes.split()
        if a[1] in ('create', 'replace') and not CTX['test']:
            CTX['logged'] = True
        if len(a) - 2 != len(takes):
            raise Reject('wrong-count', x, f'{a[1]} has {len(a) - 2} parts after it', ' '.join(['(do CAP', str(a[1])] + takes) + ')')
        args = [sub(y, PART_TYPES.get(p, 'int'), f' for {p} of {a[1]}')[0] for y, p in zip(a[2:], takes)]
        return node(x, h, c, str(a[1]), args, takes, gives), gives
    if not CTX['test']:
        raise Reject('test-only', x, f'{h} is outside a test', f'{h} only inside (test ...)')
    outside_par(x, f'{h} belongs to the test and its fakes')
    if h == 'stopped':
        need(1)
        return node(x, h, sub(a[0])[0]), 'bool'
    if h in ('acted', 'failed'):
        need(1)
        if not isinstance(a[0], str):
            raise Reject('bad-form', a[0], show(a[0])[:40], f'({h} NAME) with the name of a capability of this test')
        if h == 'failed':
            CTX['strict'] = True
        return node(x, h, cap(a[0], seen)[0]), 'bool' if h == 'failed' else made_type('seq', 'seq')
    if len(a) != 2 or a[0] not in ('raw', 'actor'):
        raise Reject('bad-form', x, show(x)[:40], '(fake raw E) or (fake actor E) here; the capabilities of a test are made in its list: ' + TEST_FORM)
    return node(x, h, str(a[0]), sub(a[1], 'seq')[0]), str(a[0])


def fields_ok(x, given, case, every):
    """Check the names of (FIELD E) parts, in any order: every field for a new value, some of them for with."""
    names, seen = case.fields, []
    known = [f for f in names if any(isinstance(p, list) and p and p[0] == f for p in given)]
    form = made(case) if every else '(with E ' + ' '.join(f'({f} E)' for f in known) + ')'
    want = f'every field of {case.name} once, in any order' if every else \
        f'fields of {case.name}, each at most once: ' + ', '.join(names)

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
        seen.append(f)
    if every and len(seen) < len(names):
        bad('bad-field', x, f'{next(f for f in names if f not in seen)} is missing')


def ck_data(x, h, a, need, sub, inner, name):
    """Check a form that starts with one of FORMS. inner(es, names) checks the block es with more names visible
    (its third part 0: the block does not end what is around it);
    name(n, names) checks that n can be a new name."""
    if h not in ('with', 'match', 'par') or len(a) < 4 and h == 'par':
        need(FORMS[h].count(' '))
    elif len(a) < (2 if h == 'with' else 1):
        raise Reject('wrong-count', x, f'{h} has {len(a)} parts after it', FORMS[h])

    def of(y, words, want):
        """Check y, whose type must be made with one of words. Returns (node, type, its part types)."""
        n, t = sub(y)
        if parts(t)[0] not in words:
            raise Reject('wrong-type', y, said(y, t), f'{want} for {h}')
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
    if h == 'par':
        n = name(a[0], {})
        lo, hi = sub(a[1], 'int', ' for the first value of par')[0], sub(a[2], 'int', ' for the last value of par')[0]
        around, CTX['par'] = CTX['par'], True
        e, t = inner(a[3:], {n: 'int'}, 0)
        CTX['par'] = around
        return node(x, h, str(n), lo, hi, e, t == 'int'), 'seq' if t == 'int' else made_type('seq', t)
    if h == 'compare':
        left, t = sub(a[0])
        if has_actor(t):
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}', 'the names compared, (get A name), and not the actors')
        if has_raw(t):
            raise Reject('wrong-type', a[0], said(a[0], t) + (', which has raw inside' if t != 'raw' else ''), 'a type with no raw inside for compare')
        return node(x, h, left, sub(a[1], t, ', the same type as the left side of compare')[0]), 'int'
    if h == 'muldiv':
        nums = [sub(y, 'int')[0] for y in a[:3]]
        if a[3] not in ROUNDS:
            raise Reject('bad-form', a[3], show(a[3])[:40], 'down, up, half_up or half_even as the last part of muldiv')
        return node(x, h, *nums, str(a[3])), 'int'

    n, t = sub(a[0])
    opened(t, a[0])
    cases = [(ACTOR, ['seq'])] if t == 'actor' and h == 'get' else cases_of(t)
    if h in ('get', 'with'):
        if len(cases) != 1:
            many = f', a type with {len(cases)} cases' if cases else ''
            raise Reject('wrong-type', a[0], f'{show(a[0])[:40]} is {t}{many}' + from_loop(a[0], t), f'a data type with one case for {h}' + ('; match opens the others' if cases else ''))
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
        raise Reject('wrong-type', a[0], said(a[0], t), 'a data type, (opt T) or (res T) for match')
    form = '(match E ' + ' '.join('((' + ' '.join([c.name] + ['_'] * len(c.fields)) + ') E)' for c, _ in cases) + ')'
    want, names = f'every case of {t} once, in any order, and no other', [c.name for c, _ in cases]

    def bad(what, y, why):
        raise Reject(what, y, why, want, write(form, x))
    given = []
    for arm in a[1:]:
        if not isinstance(arm, list) or len(arm) < 2 or not isinstance(arm[0], list) or not arm[0] or not isinstance(arm[0][0], str):
            bad('bad-form', arm, f'{show(arm)[:40]} is not ((CASE BIND ...) STEP ... E)')
        c = key(arm[0][0])
        if c not in names:
            bad('missing-case', arm, f'{c} is not a case of {t}')
        if c in given:
            bad('missing-case', arm, f'{c} is written twice')
        given.append(c)
    if len(given) < len(cases):
        bad('missing-case', x, f'{next(c for c in names if c not in given)} is missing')
    arms, tout = [None] * len(cases), None
    for arm, i in zip(a[1:], map(names.index, given)):
        c, types = cases[i]
        binds, new = arm[0][1:], {}
        if len(binds) != len(types):
            raise Reject('wrong-count', arm[0], f'{c.name} has {len(binds)} names after it', f'{len(types)} names, one per field of {c.name}; _ for a value that is not used')
        for b, bt in zip(binds, types):
            if b != '_':
                new[name(b, new)] = bt
        body, tb = inner(arm[1:], new)
        for b in new:
            must_use(b, new[b], body)
        if tout and tb != tout:
            raise Reject('wrong-type', arm[-1], said(arm[-1], tb), f'{tout}, the same type as the first case of match')
        tout = tb
        arms[i] = [str(b) for b in binds], body
    return node(x, h, n, arms), tout


def made_type(word, t):
    PARTS[f'({word} {t})'] = word, [t]
    return f'({word} {t})'


def flat(x):
    """x is a step whose rest follows it in the block."""
    return head(x) in STEPS and len(x) == (5 if x[0] == 'check' else 3)


def cut(x):
    """The step at the start of a let, done or try that has its rest inside it."""
    s = L(x[:3])
    s.pos = x.pos
    return s


def loop_parts(x):
    """The steps of a loop with the form that ends them, all flat, and the parts of its FINAL."""
    out, rest, final = [], x[5:], None
    while rest:
        p, rest = rest[0], rest[1:]
        if flat(p):
            out.append(p)
            continue
        if final is None:
            final = rest
        elif rest:
            raise Reject('bad-form', rest[0], f'{show(rest[0])[:40]} follows the end of the steps, inside a let, done or try', 'FINAL after the last ) of the steps',
                         f'move {show(rest[0])[:40]} at {at(rest[0].pos)} out of the steps, directly into the loop')
        if head(p) not in STEPS or p[0] == 'check' or len(p) < 4 or len(p) > 4 and p[0] == 'done':
            return out + [p], final
        out.append(cut(p))
        rest = p[3:]
    return out, final or []


def stray(x, more=False):
    """The report for a step, or next, where it cannot stand. more: other parts of a block follow it."""
    h, two = head(x), f'2 parts after {head(x)}: {STEPS.get(head(x))}, and then the rest of the block'
    if h == 'next':
        return Reject('bad-form', x, 'next is not directly among the steps of a loop', 'next only as the end of the steps of its loop',
                      'choose the values inside next, as (next (if C A B) ...), and write it directly in the loop')
    if h == 'check' and not flat(x):
        two = f'4 parts after check: {STEPS[h]}, and then the rest of the block'
        if more and len(x) == 6:
            return Reject('bad-form', x, 'this check has both its values inside it, and more follows it', two,
                          f'write the check at {at(x.pos)} as {STEPS[h]}, and its fourth part after it')
        return Reject('wrong-count', x, f'check has {len(x) - 1} parts after it', two if more else f'5 parts after check: (check NAME RAW COND A B); or, as a step of a block, 4: {STEPS[h]}')
    if len(x) < 3 or h == 'done' and len(x) > 4:
        return Reject('wrong-count', x, f'{h} has {len(x) - 1} parts after it', two)
    if len(x) > 3 and h != 'check' and not more:
        return Reject('bad-form', x, 'done has its rest inside it, and is not among the steps of a loop', two, f'write if in place of done at {at(x.pos)}')
    if len(x) > 3 and h != 'check':
        return Reject('bad-form', x, f'this {h} has its rest inside it, and more follows it', two,
                      f'close the {h} at {at(x.pos)} after its second part, and write the rest after it')
    return Reject('bad-form', x, f'{show(x)[:40]} is a step, and here one expression must be', f'{STEPS[h]} only in a block; as one expression {WHOLE[h]}',
                  write(WHOLE[h], x))


def steps(xs, seen, fns, tail=0, gives=None, accs=None, own=False):
    """Check a block: the steps xs[:-1], then xs[-1]. Returns (node, type).
    gives: (type, where it comes from) of what a done must give. The caller compares the type of the block with it.
    accs: the accumulators when these are the steps of a loop, which end with next.
    own: the first step has the rest inside it, so its try can stand anywhere."""
    seen, made, given, tried = dict(seen), [], gives, False

    def leave(y, form, one):
        """Check y, the value with which the step x ends the block."""
        nonlocal gives
        e, t = ck(y, seen, fns, tail)
        if gives and t != gives[0]:
            raise Reject('wrong-type', y, said(y, t), f'{gives[0]} for {form}, {gives[1]}')
        if tried and parts(t)[0] != 'res':
            raise Reject('wrong-type', y, said(y, t), f'(res T) for {one} after a try')
        gives = gives or (t, f'the type of {"the done" if h == "done" else "the ELSE of the check"} at {at(x.pos)}')
        return e, t

    for i, x in enumerate(xs[:-1]):
        h, c = head(x), None
        if not flat(x):
            if h in STEPS or h == 'next':
                raise stray(x, True)
            if h in ('requires', 'ensures'):
                raise Reject('bad-form', x, f'{h} after the body has begun', 'every requires, then every ensures, then the body',
                             f'move the {h} at {at(x.pos)} before the first step')
            raise Reject('bad-form', x, f'{show(x)[:40]} is not the last part of its block, and nothing uses its value', f'steps {A_STEP}, then one last expression',
                         f'write (let NAME E) with this as E at {at(x.pos)}, or remove it')
        if h != 'let' and not tail and not (own and i == 0):
            raise Reject('bad-form', x, f'{h} ends a function, a test or a loop, and this block gives its value to the form around it', f'here {WHOLE[h]}',
                         f'{write(WHOLE[h], x)}, where REST is what follows it in this block')
        if h == 'done':
            c, t = ck(x[1], seen, fns)
            if t != 'bool':
                raise Reject('wrong-type', x[1], said(x[1], t), 'bool for done')
            e, t = leave(x[2], 'done', 'a done')
        else:
            c = fresh(x[1], seen)
            e, t = ck(x[2], seen, fns)
            if h == 'check':
                if t != 'raw':
                    raise Reject('wrong-type', x[2], said(x[2], t), 'raw for check')
                cond, t = ck(x[3], {**seen, c: 'seq'}, fns)
                if t != 'bool':
                    raise Reject('wrong-type', x[3], said(x[3], t), 'bool for the condition of check')
                e, t = (e, cond, leave(x[4], 'the ELSE of check', 'the ELSE of a check')[0]), 'seq'
            if h == 'try':
                if parts(t)[0] != 'res':
                    raise Reject('wrong-type', x[2], said(x[2], t), '(res T) for try')
                if gives and parts(gives[0])[0] != 'res':
                    raise Reject('wrong-type', x, f'try ends here with an Err, but the value must be {gives[0]}, {gives[1]}', '(res T) as that type, or match in place of try',
                                 f'end with (Ok E) so that the value is a res, or write match in place of the try at {at(x.pos)}')
                t, tail, tried = parts(t)[1][0], min(tail, 1), True
            seen[c] = t
        made.append((x, h, c, e, t))
    x = xs[-1]
    if accs is not None:
        body, t = ending(x, seen, fns, accs), None
    elif flat(x):
        if x[0] != 'done':
            fresh(x[1], seen)
        raise Reject('bad-form', x, f'{x[0]} is the last part of its block, so the block has no value', 'steps, then one last expression that gives the value',
                     (f'add the value when {show(x[1])[:40]} is false' if x[0] == 'done' else f'add the expression that uses {show(x[1])[:40]}') + f' after the {x[0]} at {at(x.pos)}'
                     + (', or, if its last part is the value when COND is true, add the value when COND is false as a fifth part' if x[0] == 'check' else ''))
    else:
        body, t = ck(x, seen, fns, tail)
        if tried and parts(t)[0] != 'res':
            raise Reject('wrong-type', x, said(x, t), '(res T) for the body of try')
        if gives is not given and t != gives[0]:
            raise Reject('wrong-type', x, said(x, t), f'{gives[0]}, {gives[1]}')
    for x, h, c, e, ty in reversed(made):
        if h == 'done':
            body = node(x, 'if' if accs is None else 'done', c, e, body)
        elif h == 'check':   # in a loop a done that is always taken gives ELSE, so that it ends the loop
            v, cond, other = e
            body = node(x, h, str(c), v, cond, body, other if accs is None else node(x, 'done', node(x, 'lit', True), other, None))
        else:
            must_use(c, ty, body)
            body = node(x, h if h == 'let' or accs is None else 'leave', str(c), e, body)
    return body, t


def ending(x, seen, fns, accs):
    """Check the form that ends the steps of a loop."""
    form = '(next' + ' E' * len(accs) + ')'
    if head(x) == 'next':
        if len(x) - 1 != len(accs):
            raise Reject('wrong-count', x, f'next has {len(x) - 1} values', f'{len(accs)} values, one per accumulator, in order')
        out = []
        for y, (name, _, t) in zip(x[1:], accs):
            n, ty = ck(y, seen, fns)
            if ty != t:
                raise Reject('wrong-type', y, said(y, ty), f'{t} for accumulator {name}')
            out.append(n)
        return node(x, 'next', out)
    if head(x) in STEPS and not flat(x) and (x[0], len(x)) != ('check', 6):
        raise stray(x)
    want = f'the steps of a loop: {A_STEP}, then {form}'
    if flat(x):
        raise Reject('bad-form', x, 'the steps of this loop end without next', want, f'add {form} after the {x[0]} at {at(x.pos)}')
    raise Reject('bad-form', x, show(x)[:40], want, f'put the {x[0]} inside {form} as the value of one E, or leave the loop with {STEPS["check" if head(x) == "check" else "done"]} before next'
                 if head(x) in ('if', 'match', 'check') else f'write {form}, or a step before it, at {at(x.pos)}')


BUILT_IN = {   # the types declared before every program: TYPE -> its cases, each with its fields
    'Fault': {'Fault': 'code int what seq'},
    'Entry': {'Added': 'no int time int who seq from seq topic seq body raw', 'Saved': 'no int time int who seq body raw',
              'Erased': 'no int time int who seq'},
    'Event': {'Request': 'id int body raw', 'Answer': 'tag int body (res~raw)', 'Tick': 'now int'}}
BUILT_IN_TYPES = {t: [Case(c, i, f.split()[::2], [w.replace('~', ' ') for w in f.split()[1::2]]) for i, (c, f) in enumerate(cs.items())]
                  for t, cs in BUILT_IN.items()}
BUILT_IN = {*BUILT_IN, *(c for cs in BUILT_IN.values() for c in cs)}


def start():
    """Forget the last program."""
    CTX.update(logged=False,   # whether an action that the log of the runner records stands outside the tests
               file='', uses={'': {}}, exports={}, used=set(),   # the file being checked ('' if there is no (file PATH)), for each
               # file what its prefixes stand for and the names it exports, and the files this file has used
               fn='', part='', io=False,       # the function or type being checked, its part; main takes raw
               all=set(), later=set(),        # names of all functions, and of all types and cases, in the file
               raw={'raw', 'Entry', 'Event'},                    # raw and the declared types with raw inside
               data='',                        # the type being declared
               consts={}, later_consts=set(),  # constants declared so far: name -> (value, type, 'seq' for a row); names of all in the file
               tests={}, test=False, strict=False,   # the tests: name -> what run_test needs; a test is being checked; it uses failed
               gone=set(),                     # names of the rounds of a loop whose FINAL is being checked
               par=False,                      # the E of a par is being checked
               entry=set(), acts=False,        # functions that only the system calls; this program needs capabilities
               types=dict(BUILT_IN_TYPES), cases={c.name: (c, t) for t, cs in BUILT_IN_TYPES.items() for c in cs})   # declared so far
    for w in ('raw', 'int', '(seq seq)', '(seq Entry)'):
        made_type('res', w)
    made_type('seq', 'seq'), made_type('seq', 'Entry')


start()   # so that read can be used by itself


def check_data(f, taken):
    """Check one data form and add its type and cases to what is known."""
    if len(f) < 3:
        raise Reject('bad-form', f, show(f)[:40], f'(data NAME CASE ...) with at least one case {CASE_FORM}')
    name = fresh(f[1], {}, taken)
    CTX['fn'], CTX['data'] = str(name), key(name)
    cases = []
    for c in f[2:]:
        CTX['part'] = ''
        if not isinstance(c, list) or not c:
            raise Reject('bad-form', c, show(c)[:40], CASE_FORM)
        own = fresh(c[0], {}, taken | {d.name for d in cases} | ({key(name)} if len(f) > 3 else set()))
        CTX['part'] = f'case {own}'
        case, seen = Case(str(key(own)), len(cases)), {}
        cases.append(case)
        for p in c[1:]:
            CTX['part'] = f'case {own}'
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(FIELD TYPE) or (requires E) in a case')
            if p[0] != 'requires':
                if case.req:
                    raise Reject('bad-form', p, 'a field after a requires', 'every field before the first requires',
                                 f'move {show(p)[:40]} at {at(p.pos)} before the first requires')
                n = str(fresh(p[0], seen))
                seen[n] = typ(p[1], actor=False)
                case.fields, case.ptypes = list(seen), list(seen.values())
                continue
            CTX['part'] = f'case {own} requires {len(case.req) + 1}'
            n, t = ck(p[1], seen, CTX['fns'])
            if t != 'bool':
                raise Reject('wrong-type', p[1], said(p[1], t), 'bool for requires')
            case.req.append(n)
    name = str(key(name))
    CTX['types'][name] = cases
    if any(has_raw(t) for c in cases for t in c.ptypes):
        CTX['raw'].add(name)
    CTX['cases'].update({c.name: (c, name) for c in cases})
    CTX['data'] = ''


def check_const(f, taken):
    """Check one const form and add it to what is known."""
    if len(f) != 3:
        raise Reject('bad-form', f, show(f)[:40], CONST_FORM)
    name = fresh(f[1], {}, taken)
    CTX['fn'] = str(name)
    literal(f[2])
    n, t = ck(f[2], {}, {})
    CTX['consts'][str(key(name))] = ev(n, {}, {}), t, head(f[2])


def a_type(x):
    """Is the list x written as a type? (seq T a) is a row, a value."""
    return head(x) in SHAPES and (x[0] != 'seq' or len(x) == 2)


def literal(x):
    """Check that x can be the value of a constant. A row with a wrong type or no type is left to ck."""
    if head(x) == 'seq':
        t = x[1] if len(x) > 1 else 'int'
        named = a_type(t) if isinstance(t, list) else NAME_RE.fullmatch(t) and t not in ('true', 'false')
        if named and set(re.findall('[^ ()]+', show(t))) - {'int', 'bool', 'seq'}:
            raise Reject('bad-form', t, f'{show(t)[:40]} is not a type of literals', 'int, bool, seq, or (seq TYPE) of these, for a row in a constant')
        for y in x[2:]:
            literal(y)
    elif not isinstance(x, str) or x not in ('true', 'false') and not re.match('["0-9]|[-+][0-9]', x):
        raise Reject('bad-form', x, f'{show(x)[:40]} is not a literal', 'a number, true, false, a text, or (seq TYPE V ...) of these, as the value of a constant')


def use_path(f):
    """The word PATH of a use form whose shape is right."""
    if len(f) not in (2, 4) or not all(isinstance(w, str) for w in f) or len(f) == 4 and f[2] != 'as':
        raise Reject('bad-form', f, show(f)[:40], '(use PATH), or (use PATH as NAME) when two last parts are the same')
    return good_path(f[1])


def good_path(w):
    if not PATH_RE.fullmatch(w):
        raise Reject('bad-name', w, f'{w} is not a path', 'names joined by / from the root folder, such as shop/price: no .. , no / at the start and no file extension')
    return w


def check_uses(forms):
    """Check the use lines of a file and note what each prefix stands for."""
    path, uses, seen = CTX['file'], {}, {}
    for f in forms:
        p = use_path(f)
        if p in seen:
            raise Reject('name-in-use', p, f'{p} is already used at {at(seen[p].pos)}', 'one use line for each file', f'remove {show(f)} at {at(f.pos)}')
        if p not in CTX['exports']:
            why = 'is this file' if p == path else 'comes later in the program' if p in CTX['paths'] else 'is not in the program'
            raise Reject('unknown-file', p, f'{p} {why}', 'a file that comes earlier; files cannot use each other in a circle')
        seen[p] = f
    lasts = [p.split('/')[-1] for p in seen]
    for (p, f), last in zip(seen.items(), lasts):
        long = p.replace('/', '_')
        clash = lasts.count(last) > 1 and long != last
        prefix, form = (long, f'(use {p} as {long})') if clash else (last, f'(use {p})')
        if show(f) != form:
            if len(f) == 2:
                raise Reject('name-in-use', p, f'{last} is also the last part of another use line', form, write(form, f))
            raise Reject('bad-form', f, show(f), 'as only when two last parts are the same, and then the whole PATH with _ for /', write(form, f))
        if prefix in uses:
            raise Reject('name-in-use', p, f'{prefix}. already stands for {uses[prefix]}', 'a different prefix for each use line', f'rename the file {p} or {uses[prefix]}')
        uses[prefix] = str(p)
    CTX['uses'][path] = uses


def check_names(f):
    """Check the shape of an export form. Returns its names."""
    if len(f) < 2 or not all(isinstance(n, str) for n in f):
        raise Reject('bad-form', f, show(f)[:40], '(export NAME NAME ...) with at least one name')
    for i, n in enumerate(f):
        if n in f[:i]:
            raise Reject('name-in-use', n, f'{n} is written twice', 'each name once in export', f'remove {n} at {at(n.pos)}')
    return f[1:]


def check_export(names):
    """At the end of a file: check its export line and give its names to the files after it."""
    given = CTX['exports'][CTX['file']] = {str(n) for n in names}
    for n in names:
        k, types = CTX['file'] + SEP + n, []   # not key: only what this file declares
        if k in CTX['types']:
            types = [t for c in CTX['types'][k] for t in c.ptypes]
            if k in CTX['raw']:
                raise Reject('wrong-type', n, f'the type {n} has raw inside', 'an exported type with no raw inside; a function may still take and return raw')
        elif k in CTX['fns']:
            types = CTX['fns'][k]['ptypes'] + [CTX['fns'][k]['ret']]
        elif k not in CTX['consts']:
            why = f"{n} is a case of the type {CTX['cases'][k][1]}; a type is exported with all its cases" if k in CTX['cases'] else f'{n} is not declared in this file'
            raise Reject('unknown-name', n, why, 'a type, function or constant of this file')
        for path, t in KEY_RE.findall(' '.join(types)):
            if path == CTX['file'] and t not in names:
                raise Reject('not-exported', n, f'{n} has the type {t} in its declaration, and {t} is not exported', 'every type that an exported thing shows, exported too',
                             f'add {t} to the export at {at(n.pos)}')
    given |= {bare(c.name) for n in names for c in CTX['types'].get(CTX['file'] + SEP + n, ())}


def head(f):
    return f[0] if isinstance(f, list) and f and isinstance(f[0], str) else ''


def check(forms):
    """Check a whole program. Returns the table of functions."""
    CTX['fns'] = {}
    if not forms or head(forms[0]) != 'file':
        check_file(forms, True)
    else:
        cuts = [i for i, f in enumerate(forms) if head(f) == 'file'] + [len(forms)]
        CTX['paths'] = {show(forms[i][1]) for i in cuts[:-1] if len(forms[i]) > 1}   # all files of the program
        for i, j in zip(cuts, cuts[1:]):
            f = forms[i]
            CTX['file'], CTX['used'] = '', set()
            if len(f) != 2 or not isinstance(f[1], str) or f.pos != (f[1], 0, 1):
                raise Reject('bad-form', f, show(f)[:40], '(file PATH) with one space, alone on its line, from column 1')
            if good_path(f[1]) in CTX['exports']:
                raise Reject('name-in-use', f[1], f'the program already has a file {f[1]}', 'each file once')
            CTX['file'] = path = str(f[1])
            CTX['uses'][path] = {}
            body = i + 1
            while body < j and head(forms[body]) == 'use':
                body += 1
            check_uses(forms[i + 1:body])
            names = []
            if body < j and head(forms[body]) == 'export':
                names = check_names(forms[body])
                body += 1
            check_file(forms[body:j], j == len(forms))
            check_export(names)
            for f in forms[i + 1:body]:
                if head(f) == 'use' and f[1] not in CTX['used']:
                    raise Reject('unused-use', f, f'nothing of {f[1]} is used in this file', 'only use lines that are needed', f'remove {show(f)} at {at(f.pos)}')
    fns, main = CTX['fns'], CTX['fns'].get(key('main'))
    if key('turn') in fns:
        check_service(fns, main)
        return fns
    if CTX['acts'] and main:
        check_caps('main', main, list(zip(main['params'], main['ptypes'])), ('post',), True, MAIN_FORMS)
        if main['ret'] != '(res int)':
            raise Reject('no-main', main['pos'], f"main has capabilities and returns {main['ret']}", MAIN_FORMS)
        return fns
    if not main:
        raise Reject('no-main', top(), 'no function is named main', MAIN_FORMS, 'add a main function' + (f' to {CTX["file"]}, the last file' if CTX['file'] else ''))
    CTX['io'] = main['ptypes'] == ['raw'] and main['ret'] == 'seq'
    if not CTX['io'] and (main['params'] or main['ret'] not in ('int', 'bool')):
        why = f"main has parameters {' '.join(main['ptypes'])} and returns {main['ret']}" if main['params'] else f"main has no parameters and returns {main['ret']}"
        raise Reject('no-main', main['pos'], why, MAIN_FORMS)
    return fns


def check_caps(name, f, given, banned, actor, form):
    """Check the capabilities that the system gives to the start of a program."""
    for p, t in given:
        if t in banned or t not in ACTIONS and not (actor and t == 'actor'):
            raise Reject('no-main', f['pos'], f'the parameter {p} of {name} is {t}', form)
    for w, why in ('store', ', so that one round is one write'), ('post', ', so that one round is one write'), ('term', ', because a program has one input and one output'):
        if sum(t == w for _, t in given) > 1:
            raise Reject('no-main', f['pos'], f'{name} has two parameters of type {w}', f'at most one {w}{why}')


def check_service(fns, main):
    """Check start and turn, the two functions of a program that runs until it is closed."""
    turn, start_ = fns[key('turn')], fns.get(key('start'))
    if main:
        raise Reject('no-main', main['pos'], 'the program has both main and turn', 'main, or start and turn, not both')
    if not start_:
        raise Reject('no-main', turn['pos'], 'turn has no start before it or after it', START_FORM)
    state, p = turn['ret'], turn['ptypes']
    if len(p) < 2 or p[0] != state or p[1] != 'Event' or has_actor(state):
        raise Reject('no-main', turn['pos'], f"turn has parameters {' '.join(p)} and returns {state}", TURN_FORM + '; the state S holds no actor')
    if parts(state)[0] == 'res':
        raise Reject('no-main', turn['pos'], f'the state of turn is {state}', 'a state that is not itself a res, so that (res S) from start has one meaning')
    given = list(zip(turn['params'], p))[2:]
    check_caps('turn', turn, given, ('files', 'net', 'term'), False, TURN_FORM)
    if start_['ret'] not in (state, f'(res {state})'):
        raise Reject('no-main', start_['pos'], f"start returns {start_['ret']}, and the state of turn is {state}", START_FORM)
    first = list(zip(start_['params'], start_['ptypes']))
    check_caps('start', start_, first, ('post', 'term'), False, START_FORM)
    both = dict(given)
    for n, t in first:
        if both.get(n, t) != t or t == 'store' and t in both.values() and n not in both:
            raise Reject('no-main', start_['pos'], f'the parameter {n} is {t} in start, but turn has ' + (f'{n} as {both[n]}' if n in both else 'its store under another name'),
                         'the same name and type in start and turn for the same capability')


def check_test(f, taken):
    """Check one test form and note it."""
    if len(f) < 4 or not isinstance(f[2], list):
        raise Reject('bad-form', f, show(f)[:40], TEST_FORM)
    name = fresh(f[1], {}, taken)
    CTX['fn'], CTX['part'], CTX['test'], CTX['strict'] = str(name), 'test', True, False
    seen, fakes = {}, []
    for p in f[2]:
        if not isinstance(p, list) or len(p) != 2 or not isinstance(p[1], list) or len(p[1]) < 2 or p[1][0] != 'fake' or not isinstance(p[1][1], str) or p[1][1] not in ACTIONS:
            raise Reject('bad-form', p, show(p)[:40], '(NAME (fake CAPABILITY E ...)); (fake raw E) and (fake actor E) are written in the body')
        n, word, given = fresh(p[0], seen), str(p[1][1]), p[1][2:]
        want = [FAKE_PART[word]] if word in FAKE_PART else []
        if len(given) != len(want):
            raise Reject('wrong-count', p[1], f'fake {word} has {len(given)} parts after it', f'(fake {word}' + ' E' * len(want) + ')' + ''.join(f' with E {w}' for w in want))
        nodes = []
        for y, w in zip(given, want):
            e, t = ck(y, {}, CTX['fns'])
            if t != w:
                raise Reject('wrong-type', y, f'{show(y)[:40]} is {t}', f'{w} for fake {word}')
            nodes.append(e)
        seen[n] = word
        fakes.append((str(n), word, nodes))
    body, t = steps(f[3:], seen, CTX['fns'], 1, ('bool', 'the last part of test'))
    if t != 'bool':
        raise Reject('wrong-type', f[-1], f'{show(f[-1])[:40]} is {t}', 'bool for the last part of test')
    CTX['test'] = False
    CTX['tests'][str(key(name))] = fakes, body, f.pos, CTX['strict']


def check_file(forms, last):
    """Check the declarations of one file and add its functions to the table. last: main belongs here."""
    fns = CTX['fns']
    if not forms and last:
        raise Reject('no-main', top(), 'the file has no function', MAIN_FORMS)
    named = [f for f in forms if isinstance(f, list) and len(f) > 1]
    CTX['all'] = set(fns) | {str(key(f[1])) for f in named if f[0] not in ('data', 'const', 'note', 'test') and isinstance(f[1], str) and NAME_RE.fullmatch(f[1])}
    CTX['later_consts'] = {str(key(f[1])) for f in named if f[0] == 'const' and isinstance(f[1], str) and NAME_RE.fullmatch(f[1])}
    CTX['later'] = {str(key(n)) for f in named if f[0] == 'data' for n in [f[1]] + [c[0] for c in f[2:] if isinstance(c, list) and c] if isinstance(n, str) and NAME_RE.fullmatch(n)}
    if last and key('turn') in CTX['all']:
        CTX['entry'] = {key('start'), key('turn')}
        CTX['acts'] = True
    for i, f in enumerate(forms):
        CTX['fn'] = CTX['part'] = ''
        names = set(fns) | set(CTX['types']) | set(CTX['cases']) | set(CTX['tests'])
        if head(f) == 'note':
            follows = head(forms[i + 1]) if i + 1 < len(forms) else 'the end of the file'
            if len(f) != 2 or not isinstance(f[1], str) or f[1][0] != '"':
                raise Reject('bad-form', f, show(f)[:40], '(note TEXT) with one text')
            if follows in ('use', 'export', 'file', 'the end of the file'):   # any other wrong form is reported itself
                raise Reject('bad-form', f, f'a note before {follows}', 'a note directly before a data, fn, const or test, or before another note')
            continue
        if head(f) == 'test':
            check_test(f, names)
            continue
        if isinstance(f, list) and f and f[0] == 'data':
            check_data(f, names)
            continue
        if isinstance(f, list) and f and f[0] == 'const':
            check_const(f, names)
            continue
        if head(f) in ('use', 'export', 'file'):
            raise Reject('bad-form', f, show(f)[:40], 'every use first, then one export, then the declarations' if CTX['file'] else
                         'a program whose first line is (file PATH); a file with use or export must be joined with the files it uses first')
        if not isinstance(f, list) or len(f) < 5 or f[0] != 'fn' or not isinstance(f[2], list):
            other = '' if isinstance(f, list) and f and f[0] == 'fn' else f', (data NAME CASE ...), {CONST_FORM} or {TEST_FORM}'
            raise Reject('bad-form', f, show(f)[:40], FN_FORM + other)
        name = fresh(f[1], {}, names)
        if name in ('main', 'turn') and not last:
            raise Reject('no-main', name, f'{name} is in {CTX["file"]}, which is not the last file', f'{name} only in the last file of the program')
        CTX['fn'], CTX['part'] = str(name), 'parameters'
        seen = {}
        for p in f[2]:
            if not isinstance(p, list) or len(p) != 2:
                raise Reject('bad-form', p, show(p)[:40], '(PARAM TYPE)')
            seen[fresh(p[0], seen)] = typ(p[1], cap=True)
        if name == 'main' and any(t in ACTIONS or t == 'actor' for t in seen.values()):
            CTX['entry'], CTX['acts'] = {key(name)}, True
        CTX['part'] = 'result type'
        ret = typ(f[3])
        req, ens = [], []
        first = next((i for i, c in enumerate(f) if i > 3 and head(c) not in ('requires', 'ensures')), len(f) - 1)   # where the body starts
        for c in f[4:first] + ([] if first == len(f) - 1 or head(f[first]) in STEPS else [f[first]]):
            CTX['part'] = 'conditions'
            if head(c) not in ('requires', 'ensures') or len(c) != 2:
                raise Reject('bad-form', c, show(c)[:40], '(requires E) or (ensures E) before the body; the body is steps such as (let NAME E), then one last expression')
            if c[0] == 'requires' and ens:
                CTX['part'] = f'requires {len(req) + 1}'
                raise Reject('requires-after-ensures', c, 'a requires after an ensures', 'every requires before the first ensures',
                             f'move the requires at {at(c.pos)} before the first ensures')
            CTX['part'] = f"{c[0]} {len(req if c[0] == 'requires' else ens) + 1}"
            n, t = ck(c[1], seen if c[0] == 'requires' else {**seen, 'result': ret}, fns)
            if t != 'bool':
                raise Reject('wrong-type', c[1], said(c[1], t), f'bool for {c[0]}')
            (req if c[0] == 'requires' else ens).append(n)
        if head(f[first]) in ('requires', 'ensures'):
            CTX['part'] = ''
            raise Reject('bad-form', f[-1], f'{name} has no body: its last part is {show(f[-1])[:40]}', 'one expression as the body, after every ensures',
                         f'add the body after {at(f[-1].pos)}')
        if not ens:
            CTX['part'] = ''
            raise Reject('no-ensures', f, f'{name} has no ensures', 'at least one (ensures E) before the body',
                         'add (ensures E) before the body; (ensures true) if nothing can be promised')
        CTX['part'] = 'body'
        io = name == 'main' and list(seen.values()) == ['raw'] and ret == 'seq'
        body, t = steps(f[first:], seen, fns, 2 if io else 1, (ret, f'the declared result type of {name}'))
        if t != ret:
            raise Reject('wrong-type', f[-1], f'the body is {t}' + from_loop(f[-1], t), f'{ret}, the declared result type of {name}')
        CTX['part'] = 'parameters'
        for p, t in zip(f[2], seen.values()):
            must_use(p[0], t, body, req, ens)
        fns[str(key(name))] = dict(params=list(seen), ptypes=list(seen.values()), ret=ret, req=req, ens=ens, body=body, pos=f.pos)
    CTX['fn'] = CTX['part'] = ''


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


GO_ON = {'let', 'if', 'done', 'match', 'try', 'leave', 'check'}


def ev(e, env, fns):
    while (k := e[0]) in GO_ON:   # the forms whose value is that of one part: no recursion, so a block can be long
        if k == 'let':
            env, e = {**env, e[1]: ev(e[2], env, fns)}, e[3]
        elif k == 'if':
            e = e[2] if ev(e[1], env, fns) else e[3]
        elif k == 'done':
            if ev(e[1], env, fns):
                return (ev(e[2], env, fns),)
            e = e[3]
        elif k == 'match':
            v = ev(e[1], env, fns)
            binds, e = e[2][v.case.i]
            env = {**env, **{b: x for b, x in zip(binds, v.vals) if b != '_'}}
        elif k == 'check':
            q = ev(e[2], env, fns)
            opened = {**env, e[1]: Seq(q.box, q.n, q.ver)}
            env, e = (opened, e[4]) if ev(e[3], opened, fns) else (env, e[5])
        else:   # try, or leave: a try among the steps of a loop
            v = ev(e[2], env, fns)
            if v.case is ERR:
                return v if k == 'try' else (v,)
            env, e = {**env, e[1]: v.vals[0]}, e[3]
    if k == 'lit':
        return e[1]
    if k == 'var':
        return env[e[1]]
    if k == 'const':
        return e[1][1]
    if k == 'op':
        op, a = e[1], ev(e[2], env, fns)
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
    if k in ('and', 'or'):   # from the left, until one decides
        return next((k == 'or' for y in e[1:] if ev(y, env, fns) == (k == 'or')), k == 'and')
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
    if k == 'row':
        q = Seq(Box(array('q') if e[1] else []), 0)
        for y in e[2]:
            v = ev(y, env, fns)
            try:
                q = q.push(v)
            except MemoryError:
                raise Limit('out-of-storage', e)
        return q
    if k == 'refuse':
        raise Refuse(to_bytes(ev(e[1], env, fns), e, env, 'refuse message', f'the refuse at {at(e.pos)}'))
    if k == 'not':
        return not ev(e[1], env, fns)
    if k == 'call':
        args = [ev(y, env, fns) for y in e[2]]
        return (one_round if e[1] in CTX['entry'] else call)(fns, e[1], args, e.pos)
    if k == 'next':
        return [ev(y, env, fns) for y in e[1]]
    if k == 'loop':
        _, var, lo, hi, accs, st, final = e
        lo, hi = ev(lo, env, fns), ev(hi, env, fns)
        vals = [ev(init, env, fns) for _, init, _ in accs]
        names = [n for n, _, _ in accs]
        for i in range(lo, hi + 1):
            on_time()
            vals = ev(st, {**env, var: i, **dict(zip(names, vals))}, fns)
            if type(vals) is tuple:   # done, or the Err of a try
                return vals[0]
        return ev(final, {**env, **dict(zip(names, vals))}, fns) if final else vals[0]
    return ev_data(k, e, env, fns)


def ev_data(k, e, env, fns):
    """The forms on rows of any type, maps and data that ev does not know."""
    if k == 'make':
        vals = [ev(y, env, fns) for y in e[2]]   # in written order; e[3] puts them in the order of the fields
        return valid(Val(e[1], [vals[i] for i in e[3]] if e[3:] else vals), range(len(e[1].req)), e.pos, fns)
    if k == 'get':
        return ev(e[1], env, fns).vals[e[2]]
    if k == 'with':
        old = ev(e[1], env, fns)
        vals = list(old.vals)
        for i, y in e[2]:
            vals[i] = ev(y, env, fns)
        return valid(Val(old.case, vals), e[3], e.pos, fns)
    if k == 'narrow':
        c = ev(e[1], env, fns)
        return Cap(c.world, c.root + e[2])
    if k == 'do':
        return act(e, env, fns)
    if k == 'acted':
        return given('(seq seq)', ev(e[1], env, fns).world.log)
    if k == 'failed':
        return RUN['world'] is ev(e[1], env, fns).world
    if k == 'fake':
        data = to_bytes(ev(e[2], env, fns), e, env, 'fake ' + e[1], fix_at(e, fns))
        if e[1] == 'actor':
            some_name(data, e, env, fns)
        return given(e[1], data)
    if k == 'stopped':
        depth = len(STACK)
        try:
            ev(e[1], env, fns)
            return False
        except Stop:
            del STACK[depth:]
            return True
    if k == 'empty':
        return Seq(Box([]), 0) if e[1] == 'seq' else Map()
    if k == 'par':   # one after another, which is the meaning; a compiler may use more cores (section 7)
        _, var, lo, hi, body, ints = e
        lo, hi = ev(lo, env, fns), ev(hi, env, fns)
        q = Seq(Box(array('q') if ints else []), 0)
        for i in range(lo, hi + 1):
            on_time()
            v = ev(body, {**env, var: i}, fns)
            try:
                q = q.push(v)
            except MemoryError:
                raise Limit('out-of-storage', e)
        return q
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


def some_name(name, e, env, fns):
    """An actor always has a name."""
    if not name:
        raise Stop('requires-false', e, env, 'the NAME of actor is empty', 'a NAME with at least 1 byte', fix_at(e, fns))


def call(fns, name, args, pos):
    on_time()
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
    if CTX['io'] and name == key('main'):
        STACK[-1][2] = 'body'
        data = to_bytes(res, f['body'], env, 'result', f'the body of main at {at(f["body"].pos)}')
        res = data if len(STACK) == 1 else res   # a test that calls main gets the seq
    STACK.pop()
    return res


# ---------- actions ----------

class Fail(Exception):
    """An action that fails, with a code of FAULTS."""


class Cap:
    """A capability of the running program: the world it acts on, and the start that narrow put before every path."""
    def __init__(self, world, root=b''):
        self.world, self.root = world, root


class World:
    """What one capability acts on. There is one method for each verb of ACTIONS; it gets the calling function,
    the root of the capability and the parts of do as int and bytes, and returns plain Python values or raises Fail.
    log holds what was done, for acted. begin, changed, drop and keep belong to worlds that hold their effects until a round ends."""
    def __init__(self):
        self.log = []


class Held(World):
    def begin(self):
        self.before = {k: v.copy() for k, v in vars(self).items() if k != 'before'}

    def changed(self):
        return self.log != self.before['log']

    def drop(self):
        vars(self).update(self.before)

    def keep(self):
        """Write what the round held back. False when that failed."""
        return True


class FakeFiles(World):
    def __init__(self, files):
        super().__init__()
        self.files = files

    def full(self, root, path):
        if not path_ok(path):
            raise Fail(3)
        return root + path

    def read(self, fn, root, path):
        path = self.full(root, path)
        if path not in self.files:
            raise Fail(1)
        return self.files[path]

    def list(self, fn, root, path):
        folder = self.full(root, path) + b'/' if path else root
        rest = [p[len(folder):].partition(b'/') for p in self.files if p.startswith(folder)]
        if folder and not rest:
            raise Fail(1)
        return sorted({a + b for a, b, _ in rest})

    def create(self, fn, root, who, path, data):
        path = self.full(root, path)
        if any(p == path or p.startswith(path + b'/') or path.startswith(p + b'/') for p in self.files):
            raise Fail(2)
        self.files[path] = data
        return len(data)

    def replace(self, fn, root, who, path, data):
        path = self.full(root, path)
        if path not in self.files:
            raise Fail(1)
        self.files[path] = data
        return len(data)


class FakeClock(World):
    def __init__(self, time):
        super().__init__()
        self.time = time

    def now(self, fn, root):
        self.time = min(self.time + 1, MAX + 1)
        return self.time - 1


class FakeRandom(World):
    def __init__(self, seed):
        super().__init__()
        self.x = seed % 2 ** 31

    def bytes(self, fn, root, count):
        out = bytearray()
        use(max(count, 0))
        for _ in range(count):
            self.x = (self.x * 1103515245 + 12345) % 2 ** 31
            out.append(self.x >> 16 & 255)
        return bytes(out)


class FakeNet(World):
    def __init__(self, answers):
        super().__init__()
        self.answers = answers

    def fetch(self, fn, root, who, dest, data, wait):
        # a root with :// twice: a function that was handed a narrowed net named a host again
        if not dest_ok(root + dest) or root and (ENCODED.search(dest) or root.count(b'://') > 1):
            raise Fail(3)
        if wait <= 0:
            raise Fail(4)
        return self.send(root + dest, data, wait)

    def send(self, dest, data, wait):
        if dest not in self.answers:
            raise Fail(1)
        return self.answers[dest]


class FakePost(Held):
    def __init__(self):
        super().__init__()
        self.answered = set()
        self.begin()

    def fail(self, id_):
        """The system answers this request, because the program tried to with a text that is no reply. The round is dropped."""
        self.before['answered'].add(id_)

    def reply(self, fn, root, id_, data):
        new = id_ not in self.answered
        self.answered.add(id_)
        return new

    def ask(self, fn, root, who, tag, dest, data, wait):
        return tag


class FakeStore(Held):
    def __init__(self):
        super().__init__()
        self.entries = []

    def time(self):
        return 0

    def append(self, fn, root, who, topic, data):
        self.entries.append(('Added', len(self.entries) + 1, self.time(), who, fn, topic, data))
        return len(self.entries)

    def save(self, fn, root, who, data):
        self.entries.append(('Saved', len(self.entries) + 1, self.time(), who, data))
        return len(self.entries)

    def erase(self, fn, root, who, no):
        if not 1 <= no <= len(self.entries) or self.entries[no - 1][0] == 'Erased':
            raise Fail(1)
        time_ = self.time()
        for i, e in enumerate(self.entries):
            if e[1] == no or e[0] == 'Saved':   # any state may hold what is erased, even one saved before it was appended
                self.entries[i] = ('Erased', e[1], time_, who)
        return no

    def read(self, fn, root, first, count):
        return self.entries[max(first, 1) - 1:][:max(count, 0)]

    def size(self, fn, root):
        return len(self.entries)

    def saved(self, fn, root):
        return max((e[1] for e in self.entries if e[0] == 'Saved'), default=0)


class FakeGate(World):
    def actor(self, fn, root, name):
        return name


class FakeTerm(World):
    """The one who types and reads. RealTerm has other ways to get and to put bytes; the rules of a line are here."""
    def __init__(self, typed=b''):
        super().__init__()
        self.typed, self.ended, self.long = bytearray(typed), False, False   # typed: what has come and no line has taken; long: it is the rest of a line too long

    def more(self):
        """The next bytes of the input, none at its end."""
        return b''

    def put(self, data):
        """Write all of data to the output."""

    def line(self, fn, root, who):
        seen = 0   # how much of typed has no line feed
        while (end := self.typed.find(10, seen)) < 0 and not self.ended:
            seen = len(self.typed)
            if seen > LINE:   # too long already: keep nothing of it, but find its end
                self.typed.clear()
                seen, self.long = 0, True
            got = self.more()
            self.typed += got
            self.ended = not got
        if end < 0 and not self.typed and not self.long:
            raise Fail(1)
        out = bytes(self.typed[:end] if end >= 0 else self.typed)
        del self.typed[:end + 1 if end >= 0 else None]
        long, self.long = self.long or len(out) > LINE, False
        if long:
            raise Fail(5)
        use(len(out))
        return out

    def say(self, fn, root, who, data):
        self.put(data)
        return len(data)


# The table between the language and the world in a test. real.py makes the real worlds with the same methods.
FAKES = {'files': FakeFiles, 'clock': FakeClock, 'random': FakeRandom, 'net': FakeNet, 'post': FakePost,
         'store': FakeStore, 'gate': FakeGate, 'term': FakeTerm}


def given(t, v):
    """The value of type t made from what a world gives: int, bool, bytes, or a list or tuple of them."""
    if t in ('seq', 'raw'):
        return (Raw if t == 'raw' else Seq)(Box(array('q', list(v))), len(v))
    if t == 'actor':
        return Val(ACTOR, [given('seq', v)])
    if parts(t)[0] == 'seq':
        return Seq(Box([given(parts(t)[1][0], x) for x in v]), len(v))
    if t == 'Entry':
        case = CTX['cases'][v[0]][0]
        return Val(case, [given(pt, x) for pt, x in zip(case.ptypes, v[1:])])
    return v


def fault(code):
    return Val(ERR, [Val(CTX['cases']['Fault'][0], [code, given('seq', FAULTS[code].encode())])])


def fails_now(what, world):
    """Count one thing that world can fail at. True when this run of the test must make it fail."""
    RUN['count'] += 1
    if RUN['count'] == RUN['fail']:
        RUN.update(note=what, world=world)   # not kept in the world: a dropped round would undo it
    return RUN['count'] == RUN['fail']


def act(e, env, fns):
    """(do CAP VERB E ...)"""
    _, c, verb, args, takes, gives = e
    c, vals = ev(c, env, fns), [ev(y, env, fns) for y in args]
    vals = [bytes(iter(v.vals[0].items())) if p == 'ACTOR' else to_bytes(v, e, env, p + ' of ' + verb, fix_at(e, fns)) if isinstance(v, Seq) else v
            for p, v in zip(takes, vals)]
    if verb == 'actor':
        some_name(vals[0], e, env, fns)
    if verb == 'reply' and not REPLY.match(vals[1]):
        c.world.fail(vals[0])
        raise Stop('requires-false', e, env, f"the BYTES of reply start with {fmt(given('seq', vals[1][:20]))}",
                   'CODE TYPE, a line feed and the body: CODE 200 to 599, TYPE html text json css js svg or png, and no body with 204 205 304', fix_at(e, fns))
    can_fail, inside = parts(gives)[0] == 'res', gives
    if can_fail:
        inside = parts(gives)[1][0]
        if fails_now(f'{verb} at {at(e.pos)}', c.world):
            return fault(6)
    try:
        got = getattr(c.world, verb)(STACK[-1][0].replace(SEP, '.').encode(), c.root, *vals)
    except Fail as f:
        return fault(f.args[0])
    if 'ACTOR' in takes or verb == 'reply' and got:
        line = [c.root + v if p in ('PATH', 'DEST') else v if isinstance(v, bytes) else b'%d' % v for p, v in zip(takes, vals)]
        c.world.log.append(b' '.join([verb.encode()] + line))
    return Val(OK, [given(inside, got)]) if can_fail else given(inside, got)


class NotOpened(Exception):
    """The write at the end of start failed, so the service did not open."""


def one_round(fns, name, args, pos):
    """Call main, start or turn as the system does: what it holds back is kept whole when it ends well, or dropped whole."""
    held = list({id(c.world): c.world for c in args if isinstance(c, Cap) and isinstance(c.world, Held)}.values())
    for w in held:
        w.begin()
    may_fail = parts(fns[name]['ret'])[0] == 'res'   # main or start; the state of turn is never a res
    kept = False
    try:
        out = call(fns, name, args, pos)
        if not (may_fail and out.case is ERR):
            kept = not any(isinstance(w, FakeStore) and w.changed() and (fails_now(f'the write at the end of {bare(name)}, called at {at(pos)}', w) or not w.keep())
                           for w in held)   # there is at most one store
            if not kept:
                if name == key('turn'):
                    return args[0]
                if not may_fail:
                    raise NotOpened
                return fault(6)
        return out
    finally:
        if not kept:
            for w in held:
                w.drop()
                if isinstance(w, FakePost) and args[1].case is CTX['cases']['Request'][0]:   # only turn has post
                    w.answered.add(args[1].vals[0])   # the system answered this one: it failed


def plain(v):
    """What a fake is made from: int, or (map seq seq) as a dict of bytes."""
    return v if isinstance(v, int) else {k: x for _, ks, vs in v.chunks for k, x in zip(ks, vs)}


def run_test(fns, name, fail):
    """Run a test once, with fallible thing number fail failing (0: none). Returns the lines that say what is wrong, or None."""
    fakes, body, pos, strict = CTX['tests'][name]
    lax = fail and not strict
    del STACK[:]
    USED[0] = 0
    RUN.update(count=0, fail=fail, note='', world=None)
    STACK.append([name, pos, 'test'])
    try:
        env = {}
        for n, word, nodes in fakes:
            vals = [ev(y, {}, fns) for y in nodes]
            vals = [to_bytes(v, nodes[0], {}, 'fake ' + word, fix_at(nodes[0], fns)) if isinstance(v, Seq) else plain(v) for v in vals]
            if vals and isinstance(vals[0], dict):
                vals = [{to_bytes(k, nodes[0], {}, 'fake ' + word, fix_at(nodes[0], fns)): to_bytes(x, nodes[0], {}, 'fake ' + word, fix_at(nodes[0], fns))
                         for k, x in vals[0].items()}]
                for k in vals[0] if word == 'files' else ():
                    if not path_ok(k):
                        raise Stop('requires-false', nodes[0], {}, f"the path {fmt(given('seq', k))} of fake files breaks the path rules",
                                   'paths of parts joined by /, no part empty, . or .., and no control byte, \\ or :', fix_at(nodes[0], fns))
            env[n] = Cap(FAKES[word](*vals))
        if ev(body, env, fns) or lax:
            return None
        raise Stop('test-false', body, env, '', 'true', 'the test, or what it calls')
    except Stop as e:
        return None if lax and e.own else e.lines[1:]
    except Refuse:
        del STACK[1:]
        return None if lax else ['what: test-false', f'where: {running(body)}', 'why: main ended with refuse', 'want: true', 'fix: the test, or what it calls']
    except NotOpened:
        return None


def test_all(src):
    """Run every test of a program. Returns lines as outcome does."""
    del STACK[:]
    start()
    try:
        fns = check(read(src))
        faults, failed, bad = 0, 0, []
        for name in CTX['tests']:
            wrong, note = run_test(fns, name, 0), ''
            for k in range(1, RUN['count'] + 1) if not wrong else ():
                faults += 1
                wrong = run_test(fns, name, k)
                if wrong:
                    note = f' when this fails: {RUN["note"]}'
                    break
            if wrong:
                failed += 1
                bad += [f'test {name.replace(SEP, ".")}{note}'] + wrong
        n = len(CTX['tests'])
        return [(f'fail {failed} of {n}' if failed else f'pass {n}') + f' tests, {faults} faults'] + bad
    except (Reject, Limit) as e:
        return e.lines
    except RecursionError:
        return ['limit', 'what: program-too-large']
    except MemoryError:
        return ['limit', 'what: out-of-storage']


def told(lines):
    """What an executable says of a stop behind its first line: what, and where without the calls that led there (section 11)."""
    return ''.join(x.split(', called from ')[0] + '\n' for x in lines[1:3])


def outcome(src, give=lambda: b''):
    """Returns the lines to print; the first is the outcome as written in expect.txt.
    After `output` and `refuse` comes one bytes object. give() returns the program's input; it is
    called only when main takes raw."""
    del STACK[:]
    start()
    USED[0] = 0
    try:
        fns = check(read(src))
        if CTX['acts']:   # these run with --grant
            raise Limit('direct-run-not-supported')
        if not CTX['io']:
            return ['value ' + fmt(call(fns, key('main'), [], (0, 0)))]
        try:
            data = give()
        except OSError:
            raise Limit('input-unreadable')
        use(len(data))
        return ['output', call(fns, key('main'), [Raw(Box(array('q', list(data))), len(data))], (0, 0))]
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


def read_pins(root):
    """The lines of the file pins at the root, as {PATH: (line, HASH)}; nothing when there is no such file (section 5)."""
    def bad(n, why):
        raise Reject('bad-pins', ('pins', n, 1), why, 'lines HASH PATH in the order of PATH: 64 of 0-9 a-f, one space, a path of two parts or more, a line feed')
    name, pins, last = os.path.join(root, 'pins'), {}, ''
    if not os.path.isdir(root) or not os.access(root, os.R_OK) or 'pins' not in os.listdir(root) or os.path.isdir(name) and not os.path.islink(name):
        return pins
    if os.path.islink(name) or not os.path.isfile(name) or not os.access(name, os.R_OK):
        bad(0, 'pins is a link or cannot be read')
    lines = text(name).split('\n')
    for n, line in enumerate(lines, 1):
        if n == len(lines) and not line:
            return pins
        m = re.fullmatch('([0-9a-f]{64}) (' + NAME_RE.pattern + '/' + PATH_RE.pattern + ')', line)
        if not m or n == len(lines):
            bad(n, 'this line is not HASH PATH and a line feed')
        if m[2] <= last:
            bad(n, f'{m[2]} is not after {last}')
        last = m[2]
        pins[last] = n, m[1]


def bundle(root, start):
    """The files that start needs and start itself, joined into one program: what a file uses comes before it.
    For pins:PATH the lines of pins for those files instead."""
    done, open_, sums = {}, [], {}
    real_root = os.path.realpath(root)
    listing = start.startswith('pins:')
    start = start.removeprefix('pins:')

    def add(p, x):
        """Join the file with path p, asked for at x."""
        def bad(why, want='a file under the root folder'):
            raise Reject('unknown-file', x, why, want)
        if p in open_:
            bad(' uses '.join(open_[open_.index(p):] + [p]), 'files that do not use each other in a circle')
        if p in done:
            return
        name = real_root
        for part in (p + '.mlt').split('/'):   # listdir: the case of letters counts on every disk
            if not os.path.isdir(name) or not os.access(name, os.R_OK) or part not in os.listdir(name):
                bad(f'there is no file {p}.mlt under the root folder')
            name = os.path.realpath(os.path.join(name, part))
            if os.path.commonpath([real_root, name]) != real_root:
                bad(f'{p}.mlt leads outside the root folder')
        if not os.path.isfile(name):
            bad(f'{p}.mlt is not a file')
        if not os.access(name, os.R_OK):
            bad(f'{p}.mlt cannot be read')
        data = contents(name)
        if '/' in p:
            sums[p] = now = hashlib.sha256(data).hexdigest()
            line, sum_ = pins.get(p, (0, now if p.split('/')[0] not in folders else ''))
            if not sum_:
                raise Reject('pin-missing', x, f'pins has no line for {p}, and {p}.mlt has {now}', 'a line for every file of a folder that pins names')
            if sum_ != now:
                raise Reject('pin-differs', ('pins', line, 1), f'{p}.mlt now has {now}', sum_)
        src = f'(file {p})\n' + data.decode('utf-8', 'surrogateescape')
        src += '' if src[-1] in '\r\n' else '\n'
        open_.append(p)
        for i in starts(src)[0][1:]:
            raise Reject('bad-form', (p, len(re.findall(r'\r\n|\r|\n', src[:i])), 1), 'a file form in a file', 'no file form; the tool that joins files writes it')
        for f in read(src)[1:]:
            if head(f) == 'file':
                raise Reject('bad-form', f, 'a file form in a file', 'no file form; the tool that joins files writes it')
            if head(f) == 'use':
                q = use_path(f)
                add(str(q), q)
        open_.pop()
        done[p] = src

    first = T(start)
    first.pos = (start, 0, 1)
    good_path(first)
    pins = {} if listing else read_pins(real_root)
    folders = {p.split('/')[0] for p in pins}
    add(start, first)
    return ''.join(f'{sums[p]} {p}\n' for p in sorted(sums)) if listing else ''.join(done.values())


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
    if name.startswith('t-'):
        return test_all(text(os.path.join(folder, name)))
    data = os.path.join(folder, name[:-4] + '.in')
    return outcome(text(os.path.join(folder, name)), lambda: contents(data) if os.path.exists(data) else b'')


def reports(folder):
    """The text of expect-report.txt: for each reject, stop or failed test, the file name, then its five report lines."""
    out = []
    for name, _ in cases(folder):
        got = run_case(folder, name)
        if got[0] in ('reject', 'stop') or got[0].startswith('fail '):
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
    if any(a.startswith('--grant') for a in sys.argv[1:-1]):
        import real   # it imports this file as the module ref and uses only that copy
        sys.exit(real.launch(sys.argv[1:]))
    sys.stdout.reconfigure(encoding='utf-8')
    if len(sys.argv) == 3 and sys.argv[1] == '--suite':
        sys.exit(suite(sys.argv[2]))
    if len(sys.argv) == 3 and sys.argv[1] == '--reports':
        print(reports(sys.argv[2]), end='')
    elif len(sys.argv) == 3 and sys.argv[1] == '--test':
        got = test_all(text(sys.argv[2]))
        print('\n'.join(got))
        sys.exit({'pass': 0, 'fail': 1, 'reject': 2, 'limit': 3}[got[0].split()[0]])
    elif len(sys.argv) == 3 and sys.argv[1] == '--short':
        print(outcome(text(sys.argv[2]), lambda: contents(0))[0])
    elif len(sys.argv) == 4 and sys.argv[1] == '--root':
        try:
            put(1, bundle(sys.argv[2], sys.argv[3]).encode('utf-8'))
        except Reject as e:
            put(2, ('\n'.join(e.lines) + '\n').encode('utf-8'))
            sys.exit(2)
    elif len(sys.argv) == 4 and sys.argv[1] == '--in':
        sys.exit(run_file(sys.argv[3], sys.argv[2]))
    elif len(sys.argv) == 2:
        sys.exit(run_file(sys.argv[1], 0))
    else:
        sys.exit(__doc__)
