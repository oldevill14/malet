#!/usr/bin/env python3
"""Runs every program in docs/05-manual.md and docs/06-one-page.md and compares with the result written under it.

Blocks: ```mlt [test] [format] [file=PATH] [grant=NAME=VALUE,...]  then optional ```in (stdin), then ```out.
Consecutive file= blocks are one program; the last file is the start file. A ```pins block after them is the file pins
at the root. ```shape is skipped.
A format block is not run: it is the input of tools/format.mlt.
The exit code follows from the first line (stop 1, reject 2, limit 3, fail 1, else 0)
unless the last line of ```out is `exit N`. Usage: tests/manual.py [FILE.md]"""
import os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REF = os.path.join(ROOT, 'core', 'ref.py')

def blocks(path):
    found, at, info, body = [], 0, None, []
    for n, line in enumerate(open(path, encoding='utf-8'), 1):
        if info is None:
            if line.startswith('```'):
                at, info, body = n, line[3:].strip(), []
        elif line.startswith('```'):
            found.append((at, info.split(), ''.join(body)))
            info = None
        else:
            body.append(line)
    assert info is None, f'block at line {at} is not closed'
    return found

def ref(args, data=''):
    done = subprocess.run([sys.executable, '-B', REF] + args, input=data.encode(),
                          capture_output=True, timeout=120)
    return (done.stdout + done.stderr).decode('utf-8', 'replace').rstrip('\n'), done.returncode

def run(words, files, data, tmp):
    """files is [(PATH or None, text)]. Returns (output, exit code)."""
    if files[-1][0] or '(use ' in files[-1][1]:
        shutil.copytree(os.path.join(ROOT, 'std'), os.path.join(tmp, 'std'))
        for name, text in files:
            full = os.path.join(tmp, 'pins' if name == 'pins' else (name or 'app') + '.mlt')
            os.makedirs(os.path.dirname(full), exist_ok=True)
            open(full, 'w', encoding='utf-8').write(text)
        joined, code = ref(['--root', tmp, files[-1][0] or 'app'])
        if code:
            return joined, code
        text = joined + '\n'
    else:
        text = files[0][1]
    prog = os.path.join(tmp, 'joined.mlt')
    open(prog, 'w', encoding='utf-8').write(text)
    if 'format' in words:
        return ref(['--in', prog, os.path.join(ROOT, 'tools', 'format.mlt')])
    args = []
    for word in words:
        if word.startswith('grant='):
            os.mkdir(os.path.join(tmp, 'box'))
            for grant in word[6:].split(','):
                args += ['--grant', grant.replace('@', tmp + '/')]
            if '=@box' in word:
                args += ['--log', os.path.join(tmp, 'log')]
    if 'test' in words:
        args.append('--test')
    return ref(args + [prog], data)

def programs(path):
    """Yields (line, words, files, stdin, expected block or None)."""
    found, i = blocks(path), 0
    while i < len(found):
        at, info, body = found[i]
        i += 1
        if not info or info[0] != 'mlt':
            assert info and info[0] in ('shape', 'sh'), f'line {at}: unmarked block, or in/out without a program'
            continue
        files = []
        while True:
            name = next((w[5:] for w in info if w.startswith('file=')), None)
            files.append((name, body))
            if not (name and i < len(found) and any(w.startswith('file=') for w in found[i][1])):
                break
            at, info, body = found[i]
            i += 1
        if i < len(found) and found[i][1] == ['pins']:
            files.insert(0, ('pins', found[i][2]))
            i += 1
        data = want = None
        if i < len(found) and found[i][1] == ['in']:
            data, i = found[i][2], i + 1
        if i < len(found) and found[i][1] == ['out']:
            want, i = found[i][2].rstrip('\n'), i + 1
        yield at, info, files, data or '', want

def expected(want):
    lines = want.split('\n')
    last = re.fullmatch(r'exit (\d+)', lines[-1])
    if last:
        return '\n'.join(lines[:-1]), int(last[1])
    first = (lines[0].split() or [''])[0]
    return want, {'stop': 1, 'reject': 2, 'limit': 3, 'fail': 1}.get(first, 0)

def main():
    paths = sys.argv[1:2] or [os.path.join(ROOT, 'docs', n) for n in ('05-manual.md', '06-one-page.md')]
    ran = bad = 0
    for path in paths:
        for at, words, files, data, want in programs(path):
            ran += 1
            where = f'{os.path.basename(path)} line {at}'
            if want is None:
                print(f'FAIL {where}: no ```out block under the program')
                bad += 1
                continue
            with tempfile.TemporaryDirectory() as tmp:
                got = run(words, files, data, os.path.realpath(tmp))
            if got != expected(want):
                bad += 1
                print(f'FAIL {where}: want {expected(want)!r}\n  got {got!r}')
    print(f'{ran - bad}/{ran} programs agree')
    sys.exit(1 if bad or not ran else 0)

if __name__ == '__main__':
    main()
