#!/usr/bin/env python3
"""Compares the test runner mt of compiler/build.sh with core/ref.py --test: over every conformance case with a test,
the programs of native-test/, the examples, the modules of std/ (without a main, refused alike), and the test programs of the manual and the one-page sheet.
The same bytes and the same exit code, but where a test stops: then an executable has what: and where: without the calls
that led there, and no why: want: fix: (section 11 of the spec); so these lines of ref.py are cut the same way before comparing.
Also the reasons of the programs that are refused. Usage: native-test.py EXE"""
import glob, os, shutil, subprocess, sys, tempfile

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path[:0] = [HOME + '/core', HOME + '/tests']
import ref
import manual

EXE = os.path.abspath(sys.argv[-1])
CODES = {'pass': 0, 'fail': 1, 'reject': 2, 'limit': 3}


def cut(lines):
    """The report of ref.py as an executable gives it. A false test and a refuse are whole, unless the test names constants."""
    out, i = lines[:1], 1
    while i < len(lines):
        whole = lines[i + 1] == 'what: test-false' and lines[i + 3] in ('why: the condition is false; it uses no names', 'why: main ended with refuse')
        out += lines[i:i + 6] if whole else [lines[i], lines[i + 1], lines[i + 2].split(', called from ')[0]]
        i += 6
    return out


def programs(tmp):
    for f in sorted(glob.glob(HOME + '/core/conformance*/*.mlt') + glob.glob(HOME + '/tests/native-test/*.mlt')):
        text = ref.text(f)
        if '(test ' in text:
            yield os.path.relpath(f, HOME), text
    for root, path in [(HOME, 'std/' + os.path.basename(f)[:-4]) for f in sorted(glob.glob(HOME + '/std/*.mlt'))] + \
            [(HOME, os.path.relpath(f, HOME)[:-4]) for f in sorted(glob.glob(HOME + '/examples/**/*.mlt', recursive=True))]:
        text = ref.text(os.path.join(root, path + '.mlt'))
        try:
            yield path, ref.bundle(root, path)
        except ref.Reject as e:
            print(f'skipped {path}: {e.lines[1]}')
    for doc in ('05-manual.md', '06-one-page.md'):
        for at, words, files, _, _ in manual.programs(f'{HOME}/docs/{doc}'):
            if 'test' not in words:
                continue
            text = files[0][1]
            if files[-1][0] or '(use ' in files[-1][1]:
                root = os.path.join(tmp, f'{doc}-{at}')
                os.makedirs(root)
                shutil.copytree(HOME + '/std', root + '/std')
                for name, body in files:
                    full = os.path.join(root, (name or 'app') + '.mlt') if name != 'pins' else root + '/pins'
                    os.makedirs(os.path.dirname(full), exist_ok=True)
                    open(full, 'w', encoding='utf-8').write(body)
                text = ref.bundle(root, files[-1][0] or 'app')
            yield f'{doc}:{at}', text


def main():
    count, bad, tests, faults = dict.fromkeys(CODES, 0), 0, 0, 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, text in programs(tmp):
            want = ref.test_all(text)
            kind = want[0].split()[0]
            data = text.encode('utf-8', 'surrogateescape')
            made = subprocess.run([EXE], input=data, capture_output=True, timeout=600)
            if made.returncode:
                code, got = made.returncode, made.stderr
                good = kind in ('reject', 'limit') and code == 2 and got.decode().split('\n')[0] == kind and (kind == 'limit' or got.decode().rstrip('\n').split('\n') == want)
            else:
                exe = os.path.join(tmp, 'exe')
                with open(exe + '.new', 'wb') as f:
                    f.write(made.stdout)
                os.chmod(exe + '.new', 0o755)
                os.replace(exe + '.new', exe)
                ran = subprocess.run([exe], stdin=subprocess.DEVNULL, capture_output=True, timeout=600)
                code, got = ran.returncode, ran.stdout + ran.stderr
                good = (code, got.decode()) == (CODES[kind], '\n'.join(cut(want)) + '\n')
            count[kind] += good
            if good and kind in ('pass', 'fail'):
                *_, n, _, k, _ = want[0].split()
                tests, faults = tests + int(n), faults + int(k)
            if not good:
                bad += 1
                print(f'FAIL {name}: exit {code} {got[:400]!r}\n  want {cut(want)}')
    print('test runner: ' + '  '.join(f'{k} {n}' for k, n in count.items()) + f'; {tests} tests, {faults} faults; wrong {bad}')
    sys.exit(bad > 0)


main()
