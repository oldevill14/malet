#!/usr/bin/env python3
"""tools/format.mlt over every .mlt file of the repository, against the reader of core/ref.py.
The same program with its steps in a row as tests/form.py writes them, a second run changes nothing, any layout of the same
words gives one output, the same outcome in ref.py, broken sources are refused where ref.py says, 1 MB and deep nesting take
no long time.
Usage: format.py [--with COMPILER] [--seed N]   Without --with the compiler is built from the seed (seconds)."""
import os, random, re, subprocess, sys, tempfile, time

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HOME + '/core')
sys.path.insert(0, HOME + '/tests')
import form, manual, ref

form.DONES = form.CHECKS = False   # the formatter leaves the choice between if and done, and between the two forms of check, to the writer

sys.setrecursionlimit(20000)
TOOL = HOME + '/tools/format.mlt'
WORDS = re.compile(r'\(|\)|"[^"]*"|[^ \t\n\r()"][^ \t\n\r()]*')
FILE_LINE = re.compile(r'(?:^|(?<=[\r\n]))\(file [^ \t\n\r()"]+\)(?=[\r\n]|$)')
bad = 0


def check(good, *why):
    global bad
    if not good:
        bad += 1
        print('FAIL', *why)
    return good


def run(cmd, data=b''):
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=600)
    return p.returncode, p.stdout, p.stderr


def program(compiler, source, path):
    code, out, err = run([compiler], source)
    if code or out[:4] != b'\xcf\xfa\xed\xfe':
        return None
    with open(path, 'wb') as f:
        f.write(out)
    os.chmod(path, 0o755)
    return out


def build(tmp):
    subprocess.run(['./build.sh', 'seed06'], cwd=HOME + '/seed', check=True, stdout=subprocess.DEVNULL)
    boot, source = (open(f'{HOME}/compiler/{x}.mlt', 'rb').read() for x in ('boot', 'compiler'))
    subprocess.run([HOME + '/seed/seed06'], input=boot, cwd=tmp, check=True)
    assert program(tmp + '/out', source, tmp + '/first') and program(tmp + '/first', source, tmp + '/compiler')
    return tmp + '/compiler'


def text(data):
    return data.decode('utf-8', 'surrogateescape')


def data(words):
    return words.encode('utf-8', 'surrogateescape')


def refusal(source):
    """LINE:COLUMN of what is broken in the brackets or texts, or None. What the formatter leaves to the compiler is
    replaced first: escapes and hidden characters that are not the one way to write a byte, and other characters."""
    def plain(m):
        return re.sub(r'\\[0-9a-f]{2}', '...', ''.join('.' if ord(c) > 126 else c for c in m.group()))
    source = re.sub(r'[^\n\r]+', plain, source)
    source = re.sub('[^ -~\t\n\r]', '.', source)
    try:
        ref.read(source)
    except ref.Reject as e:
        pos = re.match(r'where: (?:(.*):)?(\d+):(\d+)', next(x for x in e.lines if x.startswith('where')))
        before = 0
        if pos[1]:   # in a joined program ref.py counts lines from the line (file PATH), which is line 0
            before = re.split('\r\n|\r|\n', source).index(f'(file {pos[1]})') + 1
        return f'{int(pos[2]) + before}:{pos[3]}'


def misplaced(source, words):
    """True when a (file PATH) is not on a line of its own: the one place where the layout has a meaning. The compiler
    rejects such a program, and the formatter puts the line right."""
    depth = found = 0
    for a, b in zip(words, words[1:]):
        found += depth == 0 and a == '(' and b == 'file'
        depth = max(0, depth + (a == '(') - (a == ')'))
    return found != len(FILE_LINE.findall(source))


def shaken(words, rnd):
    """The same words in a random layout. The line (file PATH) has only one."""
    out, i, depth = '', 0, 0
    while i < len(words):
        if depth == 0 and words[i:i + 2] == ['(', 'file'] and words[i + 3:i + 4] == [')']:
            out += ('' if not out or out[-1] in '\r\n' else '\n') + f'(file {words[i + 2]})\n'
            i += 4
            continue
        tight = not out or out[-1] in '()' or words[i] in '()'
        space = ''.join(rnd.choice(' \t\n\r') for _ in range(rnd.choice((0, 1, 1, 2, 5))))
        if words[i] == '(' and (words[i + 1:i + 2] == ['file'] or depth and words[i + 1:i + 2] and words[i + 1] in ref.TOP):   # in column 1 it would end the form around it
            space = ' '
        out += (space or ('' if tight else ' ')) + words[i]
        depth = max(0, depth + (words[i] == '(') - (words[i] == ')'))
        i += 1
    return out


def joined(x):
    """The tree x with every and that is the last part of an and taken into it, and the same for or."""
    if isinstance(x, str):
        return x
    x = [joined(y) for y in x]
    while len(x) > 2 and x[0] in ('and', 'or') and ref.head(x[-1]) == x[0] and len(x[-1]) > 2:
        x[-1:] = x[-1][1:]
    return x


def read(source):
    """The forms of a source whose brackets are right. ref.read finds the place of every word, which takes minutes for the compiler."""
    open_forms = [ref.L()]
    for x in WORDS.findall(source):
        if x == '(':
            open_forms.append(ref.L())
            open_forms[-1].pos = None
        elif x != ')':
            open_forms[-1].append(x)
        elif len(open_forms) > 1:
            open_forms[-2].append(open_forms.pop())
    return open_forms[0]


def tree(source):
    return [ref.show(x) for x in read(source)]


def content(source):
    """What formatting never changes, in broken programs too: the words that are no bracket, and or or."""
    return [x for x in WORDS.findall(source) if x not in ('(', ')', 'and', 'or')]


def outcome(source, name, folder):
    if name.startswith('t-'):
        return [x for x in ref.test_all(source) if not re.match('where|fix|test', x)][:1]
    path = os.path.join(folder, name[:-4] + '.in')
    got = ref.outcome(source, lambda: open(path, 'rb').read() if os.path.exists(path) else b'')
    return got[:2]   # the word and the bytes, or the word and `what:`


NESTED = '''(use a/b)
(export f)
(const A 1)

(note "n")
(const TEXT "''' + 'x' * 90 + '''")
(const B 2)

(data Shape
  (Dot)
  (Line (from int) (to int) (thickness int) (colour_of_the_line seq) (another_field int)
    (requires (< from to))))

(fn f ((s seq) (x int)) (opt int)
  (requires (> x 0))
  (ensures (match result
    ((Some i) (and (< i (len s)) (and (= (at s i) x) (> (at s i) (- 0 1000000)))))
    ((None) true)))
  (let limit (loop i 0 (- (len s) 1) ((best 0) (count_of_the_others 0))
      (next (if (> (at s i) best) (at s i) best) (+ count_of_the_others 1)))
  (let wide (+ limit x)
  (if (> wide 1000000000) (None int)
  (if (and (> wide 100000000000000000000000) (< wide 200000000000000000000000000000000000000000000))
    (Some wide)
    (loop i 0 (- (len s) 1) ((none (None int)))
      (let c (at s i)
      (done (= c x) (Some i)
      (done (= c 1000000000000000000000000000000000000000000000) (None int)
        (next (match none ((Some i) (Some i)) ((None) (None int)))))))))))))
'''


GOLDEN = '''(use a/b)
(export f)
(const A 1)

(note "n")
(const TEXT "''' + 'x' * 90 + '''")
(const B 2)

(data Shape
  (Dot)
  (Line (from int) (to int) (thickness int) (colour_of_the_line seq) (another_field int)
    (requires (< from to))))

(fn f ((s seq) (x int)) (opt int)
  (requires (> x 0))
  (ensures (match result
    ((Some i) (and (< i (len s)) (= (at s i) x) (> (at s i) (- 0 1000000))))
    ((None) true)))
  (let limit (loop i 0 (- (len s) 1) ((best 0) (count_of_the_others 0))
    (next (if (> (at s i) best) (at s i) best) (+ count_of_the_others 1))))
  (let wide (+ limit x))
  (if (> wide 1000000000) (None int)
  (if (and (> wide 100000000000000000000000) (< wide 200000000000000000000000000000000000000000000))
    (Some wide)
    (loop i 0 (- (len s) 1) ((none (None int)))
      (let c (at s i))
      (done (= c x) (Some i))
      (done (= c 1000000000000000000000000000000000000000000000) (None int))
      (next (match none ((Some i) (Some i)) ((None) (None int))))))))
'''

STAYS = (   # rejected, and must stay so; names that are words of the language; an if, which only the writer turns into a done
    '(fn main () int (ensures true) (let a 1 (let b 2)) a)',
    '(fn main () int (ensures true) (loop i 0 1 ((s 0)) (let a 1 (next s) s) s))',
    '(fn main () int (ensures true) (loop i 0 1 ((s 0)) (let a 1 (let b 2)) (next s)))',
    '(fn main () int (ensures true) (let x (try a (Ok 1) (try b (Ok 2) (Ok b)))) 5)',
    '(fn main () int (ensures true) (P (and (and a b)) (let 5) (or a (or b))))',
    '(fn main () int (ensures true) (if a (let b 1 b) (if c 2 3)))')


def main():
    args = sys.argv[1:]
    seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 1
    rnd = random.Random(seed)
    with tempfile.TemporaryDirectory() as tmp:
        compiler = os.path.abspath(args[args.index('--with') + 1]) if '--with' in args else build(tmp)
        tool = tmp + '/format'
        assert program(compiler, open(TOOL, 'rb').read(), tool), 'the compiler rejects tools/format.mlt'
        for x in (GOLDEN, NESTED, NESTED[:-1] + '))\n)'):
            got = run([tool], data(x))
            check(got == (0, data(GOLDEN), b''), 'the layout changed:\n' + text(got[1] + got[2]))
        for x in STAYS:
            got = run([tool], data(x))
            check(tree(text(got[1])) == tree(x), 'this must stay as it is:', x, text(got[1]))
        before, after = '(fn a () seq (ensures true) "', '")'
        fits = ('ที่' * 40)[:100 - len(before + after)]   # 100 characters, more bytes
        for x, lines in ((fits, 1), (fits + 'a', 3)):
            got = run([tool], data(before + x + after))
            check(got[1].count(b'\n') == lines, 'width in characters:', lines, 'lines wanted', text(got[1]))
        check(run([tool]) == (0, b'', b''), 'empty source')

        files = sorted(os.path.join(d, n) for d, _, names in os.walk(HOME) for n in names if n.endswith('.mlt'))
        good, refused, runs, flat, other, longest = {}, 0, 0, 0, 0, 0
        for path in files:
            name, source = os.path.relpath(path, HOME), open(path, 'rb').read()
            # shortcut: ref.read takes a minute for the compiler, so of large files we only know that they are whole; when one is not
            want = refusal(text(source)) if len(source) < 50000 else None
            code, out, err = run([tool], source)
            if want:
                refused += 1
                check(code == 2 and not out and text(err).startswith(want + ' '), name, 'want', want, 'got', code, err)
                continue
            words = WORDS.findall(text(source))
            if check(code == 0 and not err and content(text(out)) == content(text(source)), name, 'other words', code, err):
                good[path] = source, out
                check(run([tool], out) == (0, out, b''), name, 'a second run differs')
                check(run([tool], data(shaken(words, rnd))) == (0, out, b''), name, 'another layout gives other output')
                over = [x for x in text(out).splitlines() if len(x) > 100]
                longest += len(over)
                for line in over:   # only where one word cannot be broken, or nothing but ) is left to move
                    check(re.search(r'[^ ()]\)*$', line) and len(re.sub(r'("[^"]*"|[^ ()"]+)\)*$', '', line)) <= 100, name, 'long line', line[:120])
        moved = [x for x in good if misplaced(text(good[x][0]), WORDS.findall(text(good[x][0])))]
        for path in moved:
            good.pop(path)
        print(f'{len(moved)} rejected programs with a (file PATH) line in a wrong layout: only the words compared')
        print(f'{len(files)} files: {len(good) + len(moved)} formatted, {refused} refused as broken, {longest} lines over 100')

        for path, (source, out) in good.items():
            folder, name = os.path.split(path)
            a = None
            if '/conformance' in folder:
                runs += 1
                a, b = outcome(text(source), name, folder), outcome(text(out), name, folder)
                other += a != b   # nested and in a row, ref.py may name another of the mistakes of a rejected program
                check(a == b or a[0] == b[0] == 'reject', path, a, b)
            if not a or a[0] != 'reject':
                flat += 1
                want = [ref.show(joined(x)) for x in read(form.flatten(text(source), read))]
                check(tree(text(out)) == want, path, 'not the program that tests/form.py writes')
        check(runs >= 1000 and flat >= 800, 'only', runs, 'cases and', flat, 'programs')
        print(f'{runs} cases give the same outcome in ref.py ({other} rejected for another reason), {flat} programs are as tests/form.py writes them')

        def formatted(x):
            code, out, err = run([tool], data(x))
            return text(out) if check(code == 0, x, err) else x

        def said(got):   # places differ, and what is written there
            return [x for x in got[0].splitlines() if not re.match('where: |fix: ', x)], got[1]
        programs = 0
        for at, words, group, given, _ in manual.programs(HOME + '/docs/05-manual.md'):
            if 'format' in words:
                continue
            group = [(name, x) for name, x in group if name != 'pins']   # a file in another layout has another hash
            got = []
            for each in (group, [(name, formatted(x) if refusal(x) is None else x) for name, x in group]):
                with tempfile.TemporaryDirectory() as box:
                    got.append(said(manual.run(words, each, given, box)))
            programs += 1
            check(got[0] == got[1], f'manual line {at}', *got)
        print(f'{programs} programs of the manual give the same')
        check(form.std(formatted) == 0, 'std behaves differently')

        damaged = accepted = 0
        sources = [text(open(x, 'rb').read()) for x in files if '/conformance' in x]
        while damaged < 1500:
            x = form.damaged(rnd.choice(sources), rnd)
            damaged += 1
            code, out, err = run([tool], data(x))
            want = refusal(x)
            if want:
                # one place has two names when a (file PATH) stands twice, and in bytes that are not UTF-8 (see position in tools/format.mlt)
                lines = FILE_LINE.findall(x)
                vague = len(set(lines)) < len(lines) or re.search('[\udc80-\udcff]', x)
                check(code == 2 and not out and (vague or text(err).startswith(want + ' ')), 'damaged: want', want, 'got', code, err, repr(x))
                continue
            if check(code == 0 and not err and run([tool], out) == (0, out, b''), 'damaged: a second run differs', code, err, repr(x)):
                got = []
                for y in (x, text(out)):
                    ref.LATE[:] = [time.monotonic() + .05]
                    got.append(ref.outcome(y)[:2])
                del ref.LATE[:]
                accepted += got[0][0] != 'reject'
                check(got[0] == got[1] or got[0][0] == got[1][0] == 'reject' or 'limit' in (got[0][0], got[1][0]), 'damaged:', *got, repr(x))
        print(f'{damaged} damaged programs, {accepted} of them accepted: refused where ref.py says, or the same outcome')

        broken = 0
        def plain(source):   # columns in bytes that are not UTF-8 differ, and a PATH given twice names two places
            lines = FILE_LINE.findall(source)
            return len(source) < 20000 and len(set(lines)) == len(lines) and not re.search('[\udc80-\udcff]', source)
        small = [x for x in good if plain(text(good[x][0]))]
        while broken < 1000:
            source = text(good[rnd.choice(small)][0])
            i = rnd.choice([m.start() for m in re.finditer(r'[()"\\]', source)] or [0])
            source = source[:i] + rnd.choice(('', '', '(', ')', '"', '\t"', '\\n')) + source[i + rnd.choice((0, 1)):]
            want = refusal(source)
            if want:
                broken += 1
                code, out, err = run([tool], data(source))
                check(code == 2 and not out and text(err).startswith(want + ' '), 'broken source: want', want, 'got', code, err, repr(source[:300]))
        print(f'{broken} broken sources refused at the place that ref.py names')

        fn = open(HOME + '/std/json.mlt', 'rb').read()
        deep = 200000
        main = b'(fn main () int (ensures true) '
        rows = {   # nested and in a row must give the same bytes
            'let': (main + b'(let a 1 ' * deep + b'x' + b')' * deep + b')', main + b'(let a 1)' * deep + b'x)'),
            'steps of a loop': (main + b'(loop i 0 1 ((s 0)) ' + b'(let a 1 (done c 2 ' * deep + b'(next s)' + b'))' * deep + b'))',
                                main + b'(loop i 0 1 ((s 0)) ' + b'(let a 1)(done c 2)' * deep + b'(next s)))'),
            'and': (main + b'(and x ' * deep + b'y' + b')' * deep + b')', main + b'(and' + b' x' * deep + b' y))')}
        for name, sources in rows.items():
            outs = []
            for how, source in zip(('nested', 'in a row'), sources):
                began = time.time()
                code, out, err = run([tool], source)
                took = time.time() - began
                outs.append(out)
                check(code == 0 and took < 5, name, how, code, err, took)
                print(f'{deep} {name}, {how}: {len(source)} bytes in, {len(out)} out, {took:.2f} s')
            check(outs[0] == outs[1] and tree(text(outs[0])) == tree(text(sources[1])), name, 'nested and in a row differ')
        for name, source in (
                ('compiler/compiler.mlt', open(HOME + '/compiler/compiler.mlt', 'rb').read()),
                ('1 MB of functions', fn * (1000000 // len(fn) + 1)),
                ('1 MB on one line', b'(f' + b' (g a b)' * 130000 + b')'),
                (f'{deep} deep, first part', b'(f ' * deep + b'x' + b')' * deep),
                (f'{deep} deep, last part', b'(+ 1 ' * deep + b'x' + b')' * deep),
                (f'{deep} let in a chain', b'(let a 1 ' * deep + b'x' + b')' * deep)):
            began = time.time()
            code, out, err = run([tool], source)
            took = time.time() - began
            check(code == 0 and took < 5 and content(text(out)) == content(text(source)), name, code, err, took)
            print(f'{name}: {len(source)} bytes in, {len(out)} out, {took:.2f} s')

        with open(tmp + '/broken', 'w', encoding='utf-8') as f:
            f.write('(note "ที่") x )')
        for path in (tmp + '/broken', TOOL, HOME + '/std/web.mlt', HOME + '/std/utf8.mlt'):
            got = run([sys.executable, HOME + '/core/ref.py', '--in', path, TOOL])
            check(got == run([tool], open(path, 'rb').read()), path, 'ref.py and the compiler disagree')
        print(f'{bad} problems, seed {seed}')
    sys.exit(bad > 0)


if __name__ == '__main__':
    main()
