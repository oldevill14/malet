#!/usr/bin/env python3
"""Compare the modules of std/ with Python on random inputs. Usage: run.py [--with COMPILER] [MODULE ...]
With a compiler the same cases go through the programs it makes, not through ref.py.

Each t_MODULE.mlt reads lines of hex fields separated by one space and answers one line of hex a line,
so one run takes many cases. A program that must stop is run on its own.
"""
import base64, datetime, hashlib, hmac, json as pyjson
import html, os, random, re, subprocess, sys, tempfile, time, urllib.parse

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
REF = [sys.executable, os.path.join(ROOT, 'core', 'ref.py')]
ARGS = sys.argv[1:]
EXE = os.path.abspath(ARGS[1]) if ARGS[:1] == ['--with'] else None
if EXE: ARGS = ARGS[2:]
TMP = tempfile.TemporaryDirectory()
R = random.Random(20261222)
THAI = 'ภาษาเมล็ด ราคา ๑๒๓ บาท น้ำผึ้ง ที่นี่ กี่ ปู่'
MIN, MAX = -2 ** 63, 2 ** 63 - 1


def b(x):
    return x if isinstance(x, bytes) else str(x).encode('utf-8')


def program(root, path):
    p = subprocess.run(REF + ['--root', root, path], stdin=subprocess.DEVNULL, capture_output=True)
    if p.returncode:
        sys.exit(p.stderr.decode())
    name = os.path.join(TMP.name, path.replace('/', '_') + '.bundle')
    with open(name, 'wb') as f:
        f.write(p.stdout)
    return name


def ran(name, data):
    if not EXE:
        return subprocess.run(REF + (['--in', data] if data else []) + [name], stdin=subprocess.DEVNULL, capture_output=True)
    made = name + '.exe'
    if not os.path.exists(made):
        with open(name) as f, open(made, 'wb') as out:
            subprocess.run([EXE], stdin=f, stdout=out, check=True)
        os.chmod(made, 0o755)
    with open(data or os.devnull) as f:
        return subprocess.run([made], stdin=f, capture_output=True)


def compare(module, cases):
    """cases: (fields, wanted answer in bytes, or None for any answer that starts with error)"""
    data = os.path.join(TMP.name, 'in')
    with open(data, 'wb') as f:
        f.write('\n'.join(' '.join(b(x).hex() for x in fields) for fields, _ in cases).encode())
    p = ran(program(ROOT, 'tests/std/t_' + module), data)
    if p.returncode:
        print(f'FAIL {module}: exit {p.returncode}\n{(p.stdout + p.stderr).decode()[:1500]}')
        return len(cases)
    got = [bytes.fromhex(x) for x in p.stdout.decode().split('\n')[:-1]]
    bad = [(f, w, g) for (f, w), g in zip(cases, got) if (not g.startswith(b'error') if w is None else b(w) != g)]
    for f, w, g in bad[:5]:
        print(f'FAIL {module} {f}\n  want {w}\n  got  {g}')
    return len(bad) + (len(got) != len(cases))


def stops(module, cases):
    """cases: (expression of type int, what the report says)"""
    bad = 0
    whole = open(program(ROOT, 'tests/std/t_' + module), 'rb').read()
    start = whole.index(b'(file tests/std/')
    for n, (e, what) in enumerate(cases):
        name = os.path.join(TMP.name, f'{module}-stop{n}')
        with open(name, 'wb') as f:
            f.write(whole[:start] + f'(file app)\n(use std/{module})\n(fn main () int (ensures true) {e})\n'.encode())
        p = ran(name, None)
        if p.stdout.decode().split('\n')[:2] != ['stop', '' if EXE else 'what: ' + what]:
            bad += 1
            print(f'FAIL {module} {e}\n{p.stdout.decode()}')
    return bad


def words(n, letters):
    return ''.join(R.choice(letters) for _ in range(R.randrange(n)))


def ascii_lower(s):
    return ''.join(c.lower() if c < '\x80' else c for c in s)


def text():
    out = []
    for i in range(60):
        s = words(30, 'aAbB ,' + THAI)
        c = sorted(R.randrange(len(s) + 1) for _ in range(2))
        lo, hi = (len(s[:k].encode()) for k in c)
        out.append((('slice', s, lo, hi), s[c[0]:c[1]]))
        t = words(12, 'ab,กา')
        w = words(3, 'ab,กา') if i % 9 else ''
        k = R.randrange(len(t) + 1)
        at = t.encode().find(w.encode(), len(t[:k].encode()))
        out.append((('find', t, w, len(t[:k].encode())), at if at >= 0 else 'none'))
        w = w or ','
        out.append((('split', t, w), '|\0|'.join(t.split(w))))
        out.append((('starts', t, w, len(t[:k].encode())), 'yes' if t[k:].startswith(w) else 'no'))
        s = words(5, ' \t\r\n') + words(8, 'ก ข\t') + words(5, ' \t\r\n')
        out.append((('trim', s, ''), s.strip(' \t\r\n')))
        n = R.choice([R.randrange(-200, 200), R.randrange(MIN, MAX + 1), MIN + R.randrange(9), MAX - R.randrange(9)])
        out.append((('from_int', n, ''), n))
        n = R.choice([n, n * 10, n + 2 ** 63, MAX + R.randrange(12), MIN - R.randrange(12)])
        s = R.choice([str(n), '00' + str(n), words(4, '-+0 9a๑'), f'{n:05d}'])
        digits = s[s.startswith('-'):]
        good = digits != '' and set(digits) <= set('0123456789') and MIN <= int(s) <= MAX
        out.append((('to_int', s, ''), int(s) if good else 'none'))
        s = words(8, 'aAzZ@[`{กÉ')
        t = R.choice([s.swapcase(), s.upper(), s, s[1:], ''.join(chr(ord(c) ^ 32) for c in s)])
        out.append((('case', s, t), 'yes' if ascii_lower(s) == ascii_lower(t) else 'no'))
    return compare('text', out) + stops('text', [
        ('(len (text.slice "กา" 1 3))', 'requires-false'),
        ('(len (text.slice "กา" 0 4))', 'requires-false'),
        ('(len (text.slice "abc" 2 9))', 'requires-false'),
        ('(len (text.split "abc" ""))', 'requires-false')]), len(out) + 4


def utf8():
    out = []
    edges = [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff]
    for i in range(250):
        s = ''.join(R.choice([R.choice(THAI), chr(R.choice(edges)), chr(R.randrange(0xd800))]) for _ in range(R.randrange(9)))
        raw = bytearray(s.encode())
        for _ in range(R.randrange(3) if raw else 0):
            raw[R.randrange(len(raw))] = R.choice([0x7f, 0x80, 0xbf, 0xc0, 0xc1, 0xe0, 0xed, 0xa0, 0x9f, 0xf0, 0xf4, 0x90, 0x8f, 0xf5, 0xff, R.randrange(256)])
        try:
            t = bytes(raw).decode('utf-8')
            want = ''.join(f'{ord(c)} ' for c in t) + str(len(t))
        except UnicodeDecodeError:
            want = 'bad'
        out.append((('walk', bytes(raw)), want))
        room = R.randrange(20)
        out.append((('cut', s, room), s.encode()[:room].decode('utf-8', 'ignore')))
        code = R.choice(edges + [R.randrange(0xd800), R.randrange(0xe000, 0x110000)])
        out.append((('encode', code), chr(code)))
    for x in range(256):   # every head of two bytes, every second byte after the heads whose range is narrow
        for raw in ([x, 0x80], [0xe0, x, 0x80], [0xed, x, 0x80], [0xef, x, 0x80], [0xf0, x, 0x80, 0x80], [0xf4, x, 0x80, 0x80]):
            raw = bytes(raw)
            try:
                t = raw.decode()
                want = ''.join(f'{ord(c)} ' for c in t) + str(len(t))
            except UnicodeDecodeError:
                want = 'bad'
            out.append((('walk', raw), want))
    return compare('utf8', out) + stops('utf8', [
        ('(utf8.count "\\ff")', 'requires-false'),
        ('(len (utf8.encode 0xd800))', 'requires-false'),
        ('(if (utf8.valid (push "" 300)) 1 (/ 1 0))', 'divide-by-zero')]), len(out) + 3


def rounded(a, points):
    q, r = divmod(abs(a) * points, 10000)
    return (q + (2 * r >= 10000)) * (1 if a >= 0 else -1)


def toward_zero(a, b):
    return abs(a) // b * (1 if a >= 0 else -1)


def money():
    out = []
    for i in range(70):
        x, y = (R.choice([R.randrange(-500, 500), R.randrange(MIN // 2, MAX // 2), R.randrange(10 ** 9)]) for _ in 'ab')
        q = R.randrange(-9, 1000)
        small = R.choice([x // 1000, R.randrange(-999, 999)])
        points = R.choice([0, 1, 700, 750, 5000, 10000, R.randrange(10001)])
        weights = [R.choice([0, 1, 3, R.randrange(100), R.randrange(10 ** 15)]) for _ in range(R.randrange(8))] + [R.randrange(1, 9)]
        R.shuffle(weights)
        out += [(('add', x, y), x + y), (('subtract', x, y), x - y), (('times', small, q), small * q),
                (('tax', x, points), rounded(x, points))]
        seen, given, parts = 0, 0, ''
        for w in weights:
            seen += w
            due = toward_zero(x * seen, sum(weights))
            assert abs((due - given) * sum(weights) - x * w) < sum(weights)   # each part is within one unit
            parts += f'{due - given} '
            given = due
        assert given == x
        out.append((('split', x, *weights), parts))
    return compare('money', out) + stops('money', [
        (f'(get (money.add (money.Money (units {MAX})) (money.Money (units 1))) units)', 'overflow'),
        ('(len (money.split (money.Money (units 5)) ""))', 'requires-false'),
        ('(len (money.split (money.Money (units 5)) (push (push "" 3) -1)))', 'requires-false'),
        ('(len (money.split (money.Money (units 5)) (push "" 0)))', 'requires-false'),
        (f'(len (money.split (money.Money (units 5)) (push (push "" {MAX}) 1)))', 'overflow'),
        ('(get (money.tax (money.Money (units 5)) -1) units)', 'requires-false')]), len(out) + 6


def rand():
    word = 2 ** 64 - 1

    def step(x):
        x ^= x << 13 & word
        x ^= x >> 7
        return x ^ x << 17 & word

    def draws(seed, low, high, n):
        x = (seed & word ^ 0x1e3779b97f4a7c15) or 1
        for _ in range(20):
            x = step(x)
        size, got = high - low + 1, []
        while len(got) < n:
            x = step(x)
            if x >> 1 < 2 ** 63 - 2 ** 63 % size:
                got.append(low + (x >> 1) % size)
        return got
    out, wide = [], 3 * 2 ** 61
    for i in range(220):
        seed = R.choice([0, 1, -1, 0x1e3779b97f4a7c15, R.randrange(MIN, MAX)])
        low = R.randrange(-50, 50)
        high = low + R.choice([0, 1, 5, 99, R.randrange(2 ** 62), wide - 60])
        out.append((('draws', seed, low, high, 6), ''.join(f'{v} ' for v in draws(seed, low, high, 6))))
        out.append((('pick', seed, i + 1), draws(seed, 0, i, 1)[0]))
    bad = 0
    # the program's own numbers are the ones above, so the evenness of the same numbers is measured here
    for size, cells in ((6, 6), (100, 10), (wide, 3)):
        got = draws(7, 0, size - 1, 30000)
        counts = [0] * cells
        for v in got:
            counts[v * cells // size] += 1
        even = len(got) / cells
        chi = sum((c - even) ** 2 / even for c in counts)
        if chi > 30:
            bad += 1
            print(f'FAIL rand: size {size} is uneven: {counts}')
    return bad + compare('rand', out) + stops('rand', [
        ('(get (rand.pick (rand.start 1) 0) value)', 'requires-false'),
        (f'(get (rand.between (rand.start 1) {MIN} {MAX}) value)', 'overflow'),
        ('(get (rand.Rand (state 0)) state)', 'data-invalid')]), len(out) + 6


def strict(raw):
    """What std/json must do, from Python's reader made strict. Returns the text written back, or None."""
    class Raw(str):
        pass

    def whole(t):
        if not MIN <= int(t) <= MAX:
            raise ValueError
        return int(t)

    def pairs(p):
        if len(dict(p)) != len(p):
            raise ValueError
        return dict(p)

    def never(t):
        raise ValueError

    def shown(v):
        if isinstance(v, Raw):
            return str(v)
        if isinstance(v, list):
            return '[' + ','.join(map(shown, v)) + ']'
        if isinstance(v, dict):
            return '{' + ','.join(shown(k) + ':' + shown(v[k]) for k in sorted(v)) + '}'
        return pyjson.dumps(v, ensure_ascii=False)
    try:
        v = pyjson.loads(raw.decode('utf-8'), parse_float=Raw, parse_int=whole, parse_constant=never, object_pairs_hook=pairs)
        return shown(v).encode('utf-8'), v
    except (ValueError, UnicodeError):
        return None, None


def json():
    letters = 'ab"\\/\b\n\r\t\f\x01\x1f\x7f é😀' + THAI

    def value(depth):
        k = R.randrange(9 if depth else 6)
        if k > 5:
            n = R.randrange(4)
            if k == 6:
                return [value(depth - 1) for _ in range(n)]
            return {words(5, letters): value(depth - 1) for _ in range(n)}
        return [None, R.random() < .5, R.randrange(-99, 99), R.choice([MIN, MAX, 0, MAX + 1, MIN - 1, 1e300, 1.5, -0.25, 1e-7]),
                words(9, letters), ''][k]
    out = []
    by_hand = ['', ' ', '-', '-0', '-0.0', '01', '1.', '.5', '1e5', '1E+05', '1e', '1.e3', '+1', 'nul', 'nulll', 'NaN', 'Infinity',
               '[1,]', '[,1]', '[1 2]', '{"a":1,}', '{"a" 1}', '{a:1}', '{"a":1,"\\u0061":2}', '{"a":{"a":1},"b":[{"a":2}]}',
               '"\\ud800"', '"\\udc00"', '"\\ud83d\\ude00"', '"\\ud83d\\u0041"', '"\\ud83d\\udbff"', '"\\ud83d\\ue000"', '"\\udbff\\udfff"', '"\\u00e9\\u0e01\\u0000"', '"\\u12g4"', '"\\x"', '"a', '"\\', '"\\u12',
               '\ufeff1', '1 2', '[1]]', '[}', '{]', '[1}', '{"a":1]', '\x0b1', ' [ ] ', ' { } ', '[[[[]]],{}]', '"\t"', '{"a":}', '{"":0}',
               '[' * 50, '9223372036854775808', '-9223372036854775809', '-9223372036854775808', '1e999', '{1:2}', '[1:2]', '{"a":1:2}']
    for t in by_hand + [f'"{chr(c)}"' for c in range(35)]:
        out.append(t.encode())
    for i in range(330):
        t = bytearray(pyjson.dumps(value(3), ensure_ascii=i % 2 == 0, indent=R.choice([None, 1])).encode())
        if i % 3:
            for _ in range(R.randrange(1, 3)):
                k = R.randrange(len(t) + 1)
                if R.random() < .5:
                    t[k:k + R.randrange(3)] = R.choice([b'', b',', b'"', b'\\', b'}', b']', b'[', b'{', b':', b'0', b'-', b'e', b'.', b' ', b'\xe0', b'\xff', b'u'])
                else:
                    del t[k:k + R.randrange(1, 4)]
        out.append(bytes(t))
    deep = b'[' * 3000 + b']' * 3000
    cases, good = [(('copy', deep), deep)], 0
    data = [(t, *strict(t)) for t in out]
    for t, want, v in data:
        good += want is not None
        cases.append((('copy', t), want))
        if isinstance(v, dict):
            key = R.choice(list(v) + ['zz'])
            got = v.get(key, 'none')
            cases.append((('member', t, key), got if type(got) is int or got == 'none' and key not in v else ''))
    for t, place in (('', 0), ('[1,2', 4), ('[1 2]', 3), ('{"a":1,"a":2}', 7), ('"ab\\q"', 3), ('[1]x', 3), ('{"a" 1}', 5), ('"a', 2),
                     ('99999999999999999999', 0), (' [ 1, tru]', 6)):
        cases.append((('copy', t), f'error {place}'))
    bad = compare('json', cases)
    print(f'json: {good} of {len(out)} inputs are good JSON')
    return bad + stops('json', [
        ('(len (json.write (json.Doc (nodes (empty (seq json.Value))))))', 'data-invalid'),
        ('(len (json.write (json.Doc (nodes (push (empty (seq json.Value)) (json.List (items (push "" 0))))))))', 'data-invalid'),
        ('(len (json.write (json.Doc (nodes (push (empty (seq json.Value)) (json.Text (text "\\ff")))))))', 'data-invalid'),
        ('(len (json.write (json.Doc (nodes (push (empty (seq json.Value)) (json.Number (source "1")))))))', 'data-invalid')]), len(cases) + 4


def date():
    out, epoch = [], datetime.date(1970, 1, 1).toordinal()

    def shown(d):
        return f'{d.year} {d.month} {d.day}'
    for i in range(260):
        y = R.choice([1, 4, 100, 400, 1900, 2000, 2024, 2026, 9999, 0, 10000, R.randrange(1, 10000)])
        m, d = R.randrange(-1, 14) if i % 5 == 0 else R.randrange(1, 13), R.choice([0, 1, 28, 29, 30, 31, 32, R.randrange(1, 29)])
        try:
            t = datetime.date(y, m, d)
            want = f'{shown(t)} {t.toordinal() - epoch} {t.isoweekday()} {y + 543}'
        except ValueError:
            want = 'none'
        out.append((('make', y, m, d), want))
        out.append((('buddhist', y + 543, m, d), want))
        if i % 20 == 0:
            out.append((('buddhist', R.choice([MIN, -1, -543, R.randrange(-10 ** 6, 0)]), m, d), 'none'))
        n = R.choice([1, 3652059, epoch, epoch - 1, R.randrange(1, 3652060), datetime.date(R.randrange(1, 9999), 12, 31).toordinal() + R.randrange(2)])
        out.append((('from', n - epoch), shown(datetime.date.fromordinal(n))))
        zone = R.choice([420, 0, -210, 345, 1439, -1439, R.randrange(-1439, 1440)])
        t = datetime.datetime(R.randrange(2, 9999), R.randrange(1, 13), R.randrange(1, 29), R.randrange(24), R.randrange(60), R.randrange(60),
                              tzinfo=datetime.timezone(datetime.timedelta(minutes=zone)))
        seconds = (t - datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)) // datetime.timedelta(seconds=1)
        out.append((('at', seconds, zone), f'{shown(t)} {t.hour * 3600 + t.minute * 60 + t.second}'))
    return compare('date', out) + stops('date', [
        ('(date.to_days (date.Date (year 2026) (month 2) (day 29)))', 'data-invalid'),
        ('(get (date.from_days 2932897) year)', 'requires-false'),
        ('(get (date.at_offset 253402300800 0) offset)', 'requires-false'),
        ('(+ (get (date.at_offset 253402300799 0) offset) (/ 1 0))', 'divide-by-zero')]), len(out) + 4


def hash():
    out = []
    for i in range(130):
        s = R.randbytes(i)
        key = R.randbytes(R.choice([0, 1, 32, 63, 64, 65, 100]))
        out.append((('sha', s), hashlib.sha256(s).digest()))
        if i % 3 == 0:
            out.append((('hmac', key, s), hmac.new(key, s, 'sha256').digest()))
    out.append((('sha', THAI * 9), hashlib.sha256((THAI * 9).encode()).digest()))
    for i in range(210):
        s = R.randbytes(R.randrange(12))
        out += [(('hex', s), s.hex()), (('b64', s), base64.b64encode(s))]
        t = bytearray(R.choice([s.hex().encode(), s.hex().upper().encode()]))
        if t and i % 2:
            t[R.randrange(len(t))] = R.choice(b'gG/:@`0fF ')
        good = len(t) % 2 == 0 and all(c in b'0123456789abcdefABCDEF' for c in t)
        out.append((('unhex', bytes(t)), bytes.fromhex(t.decode()) + b'!' if good else 'none'))
        t = bytearray(base64.b64encode(s))
        if t and i % 2:
            t[R.randrange(len(t))] = R.choice(b'=AB/+-_ \n')
        if i % 7 == 0:
            t = t[:-1]
        try:
            back = base64.b64decode(bytes(t), validate=True)
            back = back + b'!' if base64.b64encode(back) == t else 'none'
        except ValueError:
            back = 'none'
        out.append((('unb64', bytes(t)), back))
        other = R.choice([s, s[::-1], s + b'\0', s[:-1] + b'\1'])
        out.append((('equal', s, other), 'yes' if s == other else 'no'))
    return compare('hash', out) + stops('hash', [
        ('(len (hash.sha256 (push "" 256)))', 'requires-false'),
        ('(len (hash.to_hex (push "" -1)))', 'requires-false')]), len(out) + 2


def web():
    def decoded(raw):
        """Python leaves a bad % and a bad byte in; std/web does not take them."""
        try:
            return None if re.search(rb'%(?![0-9a-fA-F]{2})', raw) else urllib.parse.unquote_to_bytes(raw).decode('utf-8').encode()
        except UnicodeDecodeError:
            return None

    def value(raw, name):
        for pair in raw.replace(b'+', b' ').split(b'&'):
            k, _, v = pair.partition(b'=')
            if decoded(k) == name:
                return decoded(v)

    def shown(v):
        return 'none' if v is None else b'=' + v
    out = []
    pieces = [b'%', b'%4', b'%41', b'%zz', b'%e0%b8%81', b'%E0%B8', b'%ff', b'%00', b'%0a', b'%26', b'%3D', b'%2B', b'%25', b'a', b'b', b'+', b'=', b'&', b'?', b'/', b' ', b'\n', b'\x80', 'ก'.encode()]
    for i in range(300):
        raw = b''.join(R.choice(pieces) for _ in range(R.randrange(12)))
        out += [(('decode', raw), shown(decoded(raw))), (('value', raw, 'a'), shown(value(raw, b'a')))]
        keys = [R.choice(['a', 'b', 'ชื่อ', 'a b', '&=', words(4, 'ab')]) for _ in range(R.randrange(1, 5))]
        pairs = [(k, words(8, 'aB1 +&=%?/#\n' + THAI)) for k in keys]
        name = R.choice(keys) or 'zz'
        query = urllib.parse.urlencode(pairs, quote_via=R.choice([urllib.parse.quote, urllib.parse.quote_plus]))
        got = urllib.parse.parse_qs(query, keep_blank_values=True, strict_parsing=True).get(name)
        out.append((('value', query, name), shown(got and got[0].encode())))
        target = R.choice(['/', '//', '/a%20b', '/' + words(5, 'ab/.')]) + R.choice(['', '?', '?' + query, '?a?b=1'])
        body, method = R.randbytes(R.randrange(6)) + raw, R.choice(['GET', 'POST', 'PUT', 'DELETE'])
        path, _, rest = target.partition('?')
        out.append((('read', f'{method} {target}\n'.encode() + body), b'|\0|'.join([method.encode(), path.encode(), rest.encode(), body])))
        s = words(12, '&<>"\'a;' + THAI)
        out.append((('escape', s), html.escape(s)))
        kind, code = R.choice(['page', 'plain', 'json', 'failure']), R.choice([400, 404, 599])
        start = {'page': '200 html', 'plain': '200 text', 'json': '200 json', 'failure': f'{code} text'}[kind]
        out.append(((kind, s, code), f'{start}\n{s}'))
    out += [(('read', s), 'none') for s in ('', 'GET', 'GET /', 'GET\n', '\n', 'GET\n / ', ' ')]
    return compare('web', out) + stops('web', [
        ('(len (web.failure 200 "ok"))', 'requires-false'),
        ('(match (web.value "a=1" "") ((Some v) (len v)) ((None) 0))', 'requires-false')]), len(out) + 2


ALL = {'text': text, 'utf8': utf8, 'money': money, 'rand': rand, 'json': json, 'date': date, 'hash': hash, 'web': web}

if __name__ == '__main__':
    total = 0
    for name in ARGS or ALL:
        start = time.time()
        bad, n = ALL[name]()
        total += bad
        print(f'{name}: {n - bad}/{n} agree, {time.time() - start:.1f} s')
    sys.exit(1 if total else 0)
