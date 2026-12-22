#!/usr/bin/env python3
"""Experiment measure-02: build the packets the subjects read, and score their answers.
Temporary Python, not in the seed lineage.

  score.py packet short|report OUT.md   the manual, then each task: intent, broken program, tool output
  score.py score ANSWERS_DIR            ANSWERS_DIR/tNN.mlt = the repaired programs; prints one line per task
A repair counts only if main and all three hidden probes give the expected outcome (core/ref.py decides).
"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'core'))
sys.path.insert(0, here)
import ref, report

def tasks():
    return sorted(d for d in os.listdir(os.path.join(here, 'tasks')) if d.startswith('t'))

def rd(*p):
    return open(os.path.join(here, *p), encoding='ascii').read()

def packet(arm, out):
    parts = [rd('manual.md'), '\n# Tasks\n']
    for t in tasks():
        bad = rd('tasks', t, 'bad.mlt')
        lines = report.outcome(bad)
        shown = lines[:1] if arm == 'short' else lines
        want = rd('tasks', t, 'probes.txt').split('\n')[0].split(' => ')[1]
        parts.append(f"\n## {t}\n\nWhat the program is meant to do: {rd('tasks', t, 'intent.txt').strip()} "
                     f"Run as written below, `main` is meant to print `{want}`.\n\nThe program:\n\n```\n{bad}```\n\n"
                     f"What the tool printed:\n\n```\n" + '\n'.join(shown) + '\n```\n')
    open(out, 'w', encoding='ascii').write(''.join(parts))

def strip_main(src):
    forms = report.read(src)
    return '\n'.join(report.show(f) for f in forms if not (isinstance(f, list) and len(f) > 1 and f[1] == 'main')) + '\n'

def score(folder):
    ok = 0
    for t in tasks():
        path = os.path.join(folder, t + '.mlt')
        probes = rd('tasks', t, 'probes.txt').strip().split('\n')
        try:
            src = open(path, encoding='latin-1', newline='').read()
        except OSError:
            print(f'{t} MISSING'); continue
        got = [ref.outcome(src)[0]]
        try:
            rest = strip_main(src)
            for p in probes[1:]:
                typ, call = p.split(' => ')[0].split('|')
                got.append(ref.outcome(rest + f'(fn main () {typ} (ensures true) {call})\n')[0])
        except report.Reject:
            got += ['reject'] * 3
        want = [p.split(' => ')[1] for p in probes]
        good = got == want
        ok += good
        print(f"{t} {'PASS' if good else 'FAIL'}" + ('' if good else f'  got {got} want {want}'))
    print(f'{ok}/{len(tasks())}')

if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'packet' and sys.argv[2] in ('short', 'report'):
        packet(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == 'score':
        score(sys.argv[2])
    else:
        sys.exit(__doc__)
