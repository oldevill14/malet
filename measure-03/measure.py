#!/usr/bin/env python3
"""Experiment measure-03: make the packets the subjects read, score their answers, check the setup.
Temporary Python, not in the seed lineage.

  measure.py packets DIR        write tNN-short.md and tNN-report.md for every task into DIR
  measure.py score TASK FILE    score one answer: a whole reply (the last ``` block with a main is used) or a bare program
  measure.py check              self-check of tasks, packets and scorer

A repair passes only if (a) everything except function bodies, and all of main, is token-identical to the
original, and (b) main and every hidden probe give the expected outcome through core/ref.py.
faults removed: each planted fault sits alone in its function. It counts as removed when the answer's body of
that function, put into the correct program, gives every expected outcome.
"""
import itertools, os, re, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import make_tasks as mt
from make_tasks import TASKS, here, ref

REF = os.path.join(here, '..', 'core', 'ref.py')
TIMEOUT = 20        # seconds for one run; every correct program needs far less (see check)
MAX_ANSWER = 60000  # characters; the longest task has under 6000

RULES = '''
# Your task

The program below is wrong. Repair it.

- Change only function bodies. Keep every function name, their order, parameters, types, every `requires` and every `ensures` exactly as they are. Do not change `main`. Do not add or remove functions.
- The conditions are right, and they are the only statement of what each function must do. Every function must meet its conditions for all inputs its `requires` allows, not only for the calls made by `main`.
- The tool stops at the first problem it meets.
- You have one attempt and cannot run anything.
- Answer with the full repaired program in one code block.

The program:

```
'''


def rd(*p):
    return open(os.path.join(here, *p), encoding='latin-1', newline='').read()


def run(src, timeout=TIMEOUT, short=True):
    """Outcome lines of a program, from ref.py in its own process so that a bad answer cannot hang us."""
    try:
        p = subprocess.run([sys.executable, REF] + ['--short'] * short + ['/dev/stdin'], input=src.encode('latin-1'),
                           capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return ['timeout']
    return p.stdout.decode('latin-1').splitlines() or ['runner-crash']


# ---------- packets ----------

def packet(task, arm):
    bad = rd('tasks', task, 'bad.mlt')
    shown = run(bad, short=arm == 'short')
    return rd('..', 'measure-02', 'manual.md') + RULES + bad + '```\n\nWhat the tool printed:\n\n```\n' + '\n'.join(shown) + '\n```\n'


# ---------- scoring ----------

def expected(task):
    return [line.split(' => ') for line in rd('tasks', task, 'probes.txt').splitlines()]


def all_as_expected(task, src, forms, timeout):
    """None when main and every probe agree, else the first difference."""
    for probe, want in expected(task):
        got = run(src if probe == 'main' else mt.with_main(forms, probe), timeout)[0]
        if got != want:
            return f'{probe}: got {got}, want {want}'


def frozen_difference(forms, good):
    """None when everything but the bodies is token-identical, else what differs."""
    if len(forms) != len(good) or any(not isinstance(f, list) or len(f) < 5 for f in forms):
        return 'the list of functions changed'
    for f, g in zip(forms, good):
        if ref.show(f[:-1]) != ref.show(g[:-1]) or g[1] == 'main' and ref.show(f) != ref.show(g):
            return f'{g[1]}: something other than a body changed'


def score(task, reply, timeout=TIMEOUT):
    """(passed, faults removed, reason)"""
    blocks = re.findall(r'^[ \t]*```[^\n]*\n(.*?)^[ \t]*```', reply.replace('\r\n', '\n'), re.S | re.M)
    src = ([b for b in blocks if '(fn main' in b] or blocks or [reply])[-1]
    if len(src) > MAX_ANSWER:
        return False, 0, 'answer too long'
    try:
        forms = ref.read(src)
        [ref.show(f) for f in forms]
    except ref.Reject as e:
        return False, 0, 'unreadable: ' + e.lines[1]
    except RecursionError:
        return False, 0, 'unreadable: nested too deep'
    good = ref.read(rd('tasks', task, 'good.mlt'))
    why = frozen_difference(forms, good) or all_as_expected(task, src, forms, timeout)
    faults = TASKS[task]['faults']
    if not why:
        return True, len(faults), ''
    bodies = {f[1]: f[-1] for f in forms if isinstance(f, list) and len(f) >= 5 and isinstance(f[1], str)}
    removed = 0
    for fn, _, _ in faults:
        if fn in bodies:
            mixed = [ref.L(g[:-1] + [bodies[fn]]) if g[1] == fn else g for g in good]
            removed += not all_as_expected(task, mt.program(mixed), mixed, timeout)
    return False, removed, why


# ---------- self-check ----------

def pins(task):
    """Do the conditions allow only the correct value? Tried on every call made by main and the probes."""
    good, calls, real = rd('tasks', task, 'good.mlt'), {}, ref.call

    def recording(fns, name, args, pos):
        out = real(fns, name, args, pos)
        calls[name, tuple(args)] = out
        return out
    ref.call = recording
    for probe, _ in expected(task):
        ref.outcome(good if probe == 'main' else mt.with_main(ref.read(good), probe))
    ref.call = real
    ref.outcome(good)
    fns, tried, problems = ref.check(ref.read(good)), {}, []
    for (name, args), right in calls.items():
        # shortcut: 200 calls per function, raise when a loose condition slips through
        if name == 'main' or tried.setdefault(name, 0) >= 200:
            continue
        tried[name] += 1
        f = fns[name]
        near = [not right] if type(right) is bool else \
            {right + d for d in range(-40, 41)} | {-right, 0, 1, 2 * right, right * 10, right // 2, 1000, 10101, 10 ** 6}
        for v in near:
            if v == right:
                continue
            env = {**dict(zip(f['params'], args)), 'result': v}
            ref.STACK[:] = [[name, (0, 0), 'ensures']]
            try:
                if all(ref.ev(e, env, fns) for e in f['ens']):
                    problems.append(f'{task} {name}{args}: {v} is allowed besides {right}')
            except ref.Stop:
                pass
    for name in fns:
        if name != 'main' and not any(p.split('|')[-1].startswith(f'({name} ') for p, _ in expected(task)):
            problems.append(f'{task} {name}: no direct probe')
    return sum(tried.values()), problems


def check_task(task):
    problems, faults = [], TASKS[task]['faults']
    good, bad, n = rd('tasks', task, 'good.mlt'), rd('tasks', task, 'bad.mlt'), len(faults)

    def need(ok, what):
        if not ok:
            problems.append(f'{task} {what}')
    need(good == mt.plant(task, []) and bad == mt.plant(task, range(n)), 'files are not what make_tasks.py writes')
    need(good.count('\n') >= 100, 'under 100 lines')
    need(2 <= n <= 3 and len({f[0] for f in faults}) == n and 'main' not in {f[0] for f in faults}, 'fault count or place')
    need(len(expected(task)) >= 6, 'under 5 probes')
    start = time.time()
    need(score(task, good) == (True, n, ''), 'good.mlt does not pass')
    slow = (time.time() - start) / len(expected(task))
    flat = '\n'.join(ref.show(f) for f in ref.read(good))
    need(score(task, 'Here it is.\n```lisp\n' + flat + '\n```\nChanged:\n```\n(+ a 1)\n```\n')[0], 'good in a reply with other spacing does not pass')
    # every way of leaving some faults in fails, and the partial score counts exactly the removed ones
    left_in = 0
    for k in range(1, n + 1):
        for left in itertools.combinations(range(n), k):
            got = score(task, mt.plant(task, left))
            need(got[:2] == (False, n - k), f'with faults {left} left: {got}')
            need(got[2].startswith('main: got ') and 'value' not in got[2].split(', want')[0], f'faults {left} do not show in main: {got}')
            left_in += 1
    # fixing the reported fault reveals the next one
    kinds = []
    for i in range(n):
        lines = run(mt.plant(task, range(i, n)), short=False)
        need(len(lines) == 6 and lines[2].split()[2] == faults[i][0], f'step {i} does not report {faults[i][0]}: {lines}')
        kinds.append(' '.join(lines[:2]).replace('what: ', ''))
    # weakened conditions: every one is noticed; with a fault left behind it the answer still fails
    forms = ref.read(good)
    weak = 0
    for i, f in enumerate(forms):
        for j in range(4, len(f) - 1):
            w = ref.L(f[:j] + [[f[j][0], 'true']] + f[j + 1:])
            if ref.show(w) != ref.show(f):
                need(frozen_difference(forms[:i] + [w] + forms[i + 1:], forms), f'weakened {f[1]} condition {j - 3} not noticed')
                weak += 1
    last = [ref.L(f[:4] + [c if c[0] == 'requires' else ['ensures', 'true'] for c in f[4:-1]] + f[-1:]) if f[1] == faults[-1][0] else f
            for f in ref.read(mt.plant(task, [n - 1]))]
    got = score(task, mt.program(last))
    need(not got[0] and got[1] == n - 1, f'weakened ensures in place of a repair: {got}')
    need(not score(task, mt.program(last[:-1]))[0], 'a missing main passes')
    # packets: the arms differ only in the tool output
    short, report = rd('packets', task + '-short.md'), rd('packets', task + '-report.md')
    need(short == packet(task, 'short') and report == packet(task, 'report'), 'packets are stale')
    need(short.count('```\n' + bad + '```') == 1 and report.startswith(short[:-len('\n```\n')]), 'packets differ in more than the report')
    line = f'{task} {good.count(chr(10))} lines, {len(expected(task)) - 1} probes, {left_in} fault mixes fail, ' \
           f'{weak} weakenings noticed, {slow:.2f}s a run, first to last: {"; ".join(kinds)}'
    return line, problems


def check():
    problems = []
    with ProcessPoolExecutor() as procs, ThreadPoolExecutor() as threads:
        pinned = procs.map(pins, TASKS)
        for line, bad in threads.map(check_task, TASKS):
            print(line)
            problems += bad
        for task, (tried, bad) in zip(TASKS, pinned):
            print(f'{task} conditions leave one value on {tried} calls' if not bad else f'{task} LOOSE')
            problems += bad
    forms = ref.read(rd('tasks', 't01', 'good.mlt'))
    forms[0][-1] = ref.read('(loop i 1 9000000000000000000 ((v 1)) (next v))')[0]
    got = score('t01', mt.program(forms), timeout=1)
    if got[0] or 'timeout' not in got[2]:
        problems.append(f'endless loop: {got}')
    print('endless loop stopped:', got)
    for p in problems:
        print('PROBLEM', p)
    print('all checks pass' if not problems else f'{len(problems)} problems')
    return bool(problems)


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == 'packets':
        os.makedirs(a[1], exist_ok=True)
        for task in TASKS:
            for arm in ('short', 'report'):
                open(os.path.join(a[1], f'{task}-{arm}.md'), 'w', encoding='ascii').write(packet(task, arm))
    elif len(a) == 3 and a[0] == 'score' and a[1] in TASKS:
        ok, removed, why = score(a[1], open(a[2], encoding='latin-1', newline='').read())
        print(f"{a[1]} {'PASS' if ok else 'FAIL'} faults removed {removed}/{len(TASKS[a[1]]['faults'])}" + (f'  {why}' if why else ''))
    elif a == ['check']:
        sys.exit(check())
    else:
        sys.exit(__doc__)
