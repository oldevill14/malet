#!/usr/bin/env python3
"""tools/format.mlt over every .mlt file of the repository, against the reader of core/ref.py.
Same words in the same order, a second run changes nothing, any layout of the same words gives one output, the same
program comes out of the compiler, broken sources are refused where ref.py says, 1 MB and deep nesting take no long time.
Usage: format.py [--with COMPILER] [--seed N]   Without --with the compiler is built from the seed (seconds)."""
import os, random, re, subprocess, sys, tempfile, time

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HOME + '/core')
import ref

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
        depth += (a == '(') - (a == ')')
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
        if words[i:i + 2] == ['(', 'file']:   # inside a form: in column 1 it would be the line that ends the form
            space = ' '
        out += (space or ('' if tight else ' ')) + words[i]
        depth += (words[i] == '(') - (words[i] == ')')
        i += 1
    return out


def outcome(source, name, folder):
    if name.startswith('t-'):
        return [x for x in ref.test_all(source) if not re.match('where|fix|test', x)][:1]
    path = os.path.join(folder, name[:-4] + '.in')
    got = ref.outcome(source, lambda: open(path, 'rb').read() if os.path.exists(path) else b'')
    return got[:2]   # the word and the bytes, or the word and `what:`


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


def main():
    args = sys.argv[1:]
    seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 1
    rnd = random.Random(seed)
    with tempfile.TemporaryDirectory() as tmp:
        compiler = os.path.abspath(args[args.index('--with') + 1]) if '--with' in args else build(tmp)
        tool = tmp + '/format'
        assert program(compiler, open(TOOL, 'rb').read(), tool), 'the compiler rejects tools/format.mlt'
        got = run([tool], data(GOLDEN))
        check(got == (0, data(GOLDEN), b''), 'the layout changed:\n' + text(got[1] + got[2]))
        own = open(TOOL, 'rb').read()
        check(run([tool], own) == (0, own, b''), 'tools/format.mlt is not in its own layout')
        before, after = '(fn a () seq (ensures true) "', '")'
        fits = ('ที่' * 40)[:100 - len(before + after)]   # 100 characters, more bytes
        for x, lines in ((fits, 1), (fits + 'a', 3)):
            got = run([tool], data(before + x + after))
            check(got[1].count(b'\n') == lines, 'width in characters:', lines, 'lines wanted', text(got[1]))
        check(run([tool]) == (0, b'', b''), 'empty source')

        files = sorted(os.path.join(d, n) for d, _, names in os.walk(HOME) for n in names if n.endswith('.mlt'))
        good, refused, compiled, same, runs, longest = {}, 0, 0, 0, 0, 0
        for path in files:
            name, source = os.path.relpath(path, HOME), open(path, 'rb').read()
            want = refusal(text(source))
            code, out, err = run([tool], source)
            if want:
                refused += 1
                check(code == 2 and not out and text(err).startswith(want + ' '), name, 'want', want, 'got', code, err)
                continue
            words = WORDS.findall(text(source))
            if check(code == 0 and not err and WORDS.findall(text(out)) == words, name, 'other words', code, err):
                good[path] = source, out
                check(run([tool], out) == (0, out, b''), name, 'a second run differs')
                for _ in range(2):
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
            before = program(compiler, source, tmp + '/a')
            after = program(compiler, out, tmp + '/b')
            if not check((before is None) == (after is None), os.path.relpath(path, HOME), 'accepted only once') or before is None:
                continue
            compiled += 1
            same += before == after
            if before != after:
                given = path[:-4] + '.in'
                given = open(given, 'rb').read() if os.path.exists(given) else b''
                # a program with capabilities says where its main, or start and turn, stands when a grant is missing, and formatting may move it
                x, y = (re.sub(r'(main|turn) at \d+:\d+', r'\1', repr(run([tmp + exe], given))) for exe in ('/a', '/b'))
                check(x == y, path, 'behaves differently')
        check(compiled >= 300, 'only', compiled, 'programs compiled')
        print(f'{compiled} programs compiled before and after: {same} executables identical')

        for path, (source, out) in good.items():
            folder, name = os.path.split(path)
            if '/conformance' in folder:
                runs += 1
                a, b = outcome(text(source), name, folder), outcome(text(out), name, folder)
                check(a == b, path, a, b)
        print(f'{runs} cases give the same outcome in ref.py')

        broken = 0
        def plain(source):   # columns in bytes that are not UTF-8 differ, and a PATH given twice names two places
            lines = FILE_LINE.findall(source)
            return len(source) < 20000 and len(set(lines)) == len(lines) and not re.search('[\udc80-\udcff]', source)
        small = [x for x in good if plain(text(good[x][0]))]
        while broken < 1500:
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
            check(code == 0 and took < 5 and WORDS.findall(text(out)) == WORDS.findall(text(source)), name, code, err, took)
            print(f'{name}: {len(source)} bytes in, {len(out)} out, {took:.2f} s')

        with open(tmp + '/broken', 'w', encoding='utf-8') as f:
            f.write('(note "ที่") )')
        for path in (tmp + '/broken', TOOL, HOME + '/std/web.mlt', HOME + '/std/utf8.mlt'):
            got = run([sys.executable, HOME + '/core/ref.py', '--in', path, TOOL])
            check(got == run([tool], open(path, 'rb').read()), path, 'ref.py and the compiler disagree')
        print(f'{bad} problems, seed {seed}')
    sys.exit(bad > 0)


if __name__ == '__main__':
    main()
