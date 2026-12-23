#!/usr/bin/env python3
"""Differential fuzzing of the newest seed against the core reference (outside seed lineage)."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import random
import re
import subprocess
import tempfile

import ref

ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / 'seed' / 'seed05'
INTS = [str(x) for x in (ref.MIN, ref.MAX, -1, 0, 1, -2, 2, 3, 7)]
NAMES = list('abcdefghijklmnopqrstuvwx')
TOKENS = re.compile(r'[()]|[^\s()]+')


class Generator:
    def __init__(self, rng):
        self.rng = rng

    def name(self, env):
        return self.rng.choice([n for n in NAMES if n not in dict(env)])

    def expr(self, typ, depth, env):
        r = self.rng
        leaves = (INTS if typ == 'int' else ['true', 'false']) + [
            n for n, t in env if t == typ]
        if depth == 0 or r.randrange(4) == 0:
            return r.choice(leaves)
        def e(t=typ, scope=env):
            return self.expr(t, depth - 1, scope)
        kind = r.choice(['op', 'if', 'let', 'call', 'loop'])
        if kind == 'if':
            return f'(if {e("bool")} {e()} {e()})'
        if kind == 'let':
            n, t = self.name(env), r.choice(['int', 'bool'])
            return f'(let {n} {e(t)} {e(typ, env + [(n, t)])})'
        if kind == 'call':
            return f'(helper {e("int")} {e("bool")})' if typ == 'int' else f'(pred {e("int")})'
        if kind == 'loop':
            i, a, b, c, z = r.sample([n for n in NAMES if n not in dict(env)], 5)
            lo = r.choice([-2, -1, 0, 1, ref.MAX])
            hi = lo + r.randint(-1, 2) if lo != ref.MAX else lo
            scope = env + [(i, 'int'), (a, typ), (b, 'int'), (c, 'bool')]
            if r.randrange(2):
                lo, hi = f'(let {i} 0 {lo})', f'(let {a} 0 {hi})'
            init = e()
            if r.randrange(2):
                init = f'(let {i} {init} {i})'
            return (f'(loop {i} {lo} {hi} (({a} {init}) ({b} (let {a} 0 {a})) ({c} false)) '
                    f'(let {z} {e(typ, scope)} (next {z} (+ {b} 1) (not {c}))))')
        if typ == 'int':
            return f'({r.choice("+-*/%")} {e()} {e()})'
        op = r.choice(['and', 'or', 'not', '<', '<=', '>', '>=', '=', '!='])
        if op == 'not':
            return f'(not {e()})'
        t = 'bool' if op in ('and', 'or') else r.choice(['int', 'bool']) if op in ('=', '!=') else 'int'
        return f'({op} {e(t)} {e(t)})'

    def program(self):
        r = self.rng
        # Helpers use only earlier functions; their contracts exercise both success and stop.
        req = r.choice(['true', 'g', '(>= x 0)'])
        ens = r.choice(['true', '(= result x)', '(>= result 0)'])
        helpers = (f'(fn pred ((p int)) bool (ensures true) (< p {r.choice(INTS)}))\n'
                   f'(fn helper ((x int) (g bool)) int (requires {req}) '
                   f'(ensures {ens}) (if g x (+ x 1)))\n')
        typ = r.choice(['int', 'bool'])
        body = self.expr(typ, r.randint(2, 5), [])
        main = f'(fn main () {typ} (ensures {r.choice(["true", "true", "false", "(= result result)"])}) {body})'
        return helpers + main


def wide(r):
    """A program that holds more values than a machine has registers: 26 to 40 names alive to the end, across calls,
    pushes and nested loops, with accumulators that trade places and a function of 9 to 14 parameters."""
    n = r.randint(9, 14)
    typ = r.choice(['int', 'int', 'bool'])
    params = [f'p{k}' for k in range(n)]
    ints, seqs = [], []

    def small(depth):
        kind = r.choice(['name', 'op', 'op', 'op', 'if', 'at', 'call', 'many', 'let', 'risky', 'loop']) if depth else 'name'
        e = lambda: small(depth - 1)
        if kind == 'op':
            return f'({r.choice(["bxor", "band", "bor", "bxor"])} {e()} {e()})'
        if kind == 'risky':
            return r.choice([f'(+ {e()} {r.choice(INTS + ["4095", "4096", "-4095", "-4096"])})', f'(- {e()} {e()})', f'(* {e()} {e()})',
                             f'(/ {e()} {r.choice(["3", "-7", "-1", e()])})', f'(% {e()} {r.choice(["3", "-7", "-1", e()])})',
                             f'(shr {e()} {r.choice(["0", "1", "63", "(band 63 " + e() + ")"])})', f'(shl {e()} {r.choice(["0", "1", "63"])})'])
        if kind == 'if':
            return f'(if {test(depth - 1)} {e()} {e()})'
        if kind == 'at':
            q = r.choice(seqs) if seqs else '"abc"'
            return f'(let z{depth} {q} (if (> (len z{depth}) 0) (at z{depth} (% (band {e()} 1023) (len z{depth}))) {e()}))'
        if kind == 'call':
            return f'(mixed {e()} {e()})'
        if kind == 'many' and ints[:1] != ['p0']:   # no recursion
            return f'(many {" ".join(small(0) for _ in params)})'
        if kind == 'let':
            return f'(let y{depth} {e()} (bxor y{depth} (bor y{depth} {e()})))'
        if kind == 'loop':
            return f'(loop j{depth} 0 {r.randint(-1, 3)} ((w{depth} {e()}) (x{depth} {e()})) (next (bxor x{depth} {e()}) w{depth}))'
        return r.choice(ints[-45:] + ['5']) if r.randrange(8) else r.choice(INTS)

    def test(depth):
        kind = r.choice(['cmp', 'cmp', 'and', 'or', 'not', 'if']) if depth else 'cmp'
        if kind == 'cmp':
            return f'({r.choice(["<", "<=", ">", ">=", "=", "!="])} {small(min(depth, 1))} {small(0)})'
        if kind == 'if':
            return f'(if {test(depth - 1)} {test(depth - 1)} {test(depth - 1)})'
        return f'({kind} {test(depth - 1)})' if kind == 'not' else f'({kind} {test(depth - 1)} {test(depth - 1)})'

    def nest(level):
        """a loop form whose accumulators rotate, take new values, or stay"""
        k = r.randint(2, 7)
        accs = [f'a{level}{c}' for c in range(k)]
        inits = [small(1) for _ in accs]
        q, i = f'q{level}', f'i{level}'
        start = r.choice(seqs)
        ints.extend(accs + [i])
        seqs.append(q)
        inner = nest(level + 1) if level < 2 else small(2)
        new = accs[:]
        r.shuffle(new)
        new = [a if r.randrange(3) else small(1) for a in new]
        step = f'(next {" ".join(new)} (push {q} m{level}))'
        ints.append(f'm{level}')
        if r.randrange(2):
            step = f'(done {test(1)} {small(1)} {step})'
        step = f'(let m{level} {inner} {step})'
        del ints[-(k + 2):]
        seqs.pop()
        return (f'(loop {i} {r.choice([0, 1, -1])} {r.randint(0, 2)} '
                f'({" ".join(f"({a} {x})" for a, x in zip(accs, inits))} ({q} {start})) {step})')

    ints[:] = params
    many = small(2)
    ints[:] = ['a', 'b']
    mixed = small(0) if r.randrange(2) else '(bxor a (shr b 1))'
    body, tail = '', ''
    ints.clear()
    for v in range(r.randint(26, 40)):
        if v % 9 == 0:
            value = f'(push {r.choice(seqs)} {small(1)})' if seqs else '"start"'
            name = f's{v}'
            keep = seqs
        else:
            value, name, keep = small(r.choice([0, 1, 1, 2])), f'v{v}', ints
        body += f'(let {name} {value}\n'
        tail += ')'
        keep.append(name)
    held = '0'
    for name in ints:
        held = f'(bxor {held} {name})'
    for name in seqs:
        held = f'(+ {held} (len {name}))'
    last = f'(let first {nest(0)} (let second {nest(0)} (bxor first (bxor second {held}))))'
    if typ == 'bool':
        last = f'(< {last} {r.choice(INTS)})'
    return (f'(fn mixed ((a int) (b int)) int (ensures (= result result)) {mixed})\n'
            f'(fn many ({" ".join(f"({p} int)" for p in params)}) int (requires (= p{n - 1} p{n - 1})) (ensures (or (= p0 p0) (= result p8))) {many})\n'
            f'(fn main () {typ} (ensures true) {body}{last}{tail})')


DIVISORS = list(range(-70, 71)) + [sign * 2 ** k for k in range(7, 63) for sign in (1, -1)] + [ref.MIN, ref.MAX, 10 ** 9 + 7, 1000003, -10 ** 18]


def division(r, d):
    """Quotient, remainder and both questions about it, by one constant, for numbers at every end."""
    near = [k * d + e for k in (0, 1, -1, 2, r.randint(-10 ** 6, 10 ** 6)) for e in (-1, 0, 1)]
    ends = [ref.MIN + (d == -1), ref.MIN + 1, ref.MAX, ref.MAX - 1, r.randint(ref.MIN, ref.MAX)] + near
    row = '""'
    for x in ends:
        row = f'(push {row} {min(max(x, ref.MIN + (d == -1)), ref.MAX)})'
    low = r.choice(['', '(requires (>= x 0)) '])
    x = '(if (< x 0) (bxor x -1) x)' if low else 'x'
    return (f'(fn f ((x int)) int {low}(ensures true) (bxor (bxor (shl (/ x {d}) 3) (% x {d})) '
            f'(+ (if (= (% x {d}) {r.choice([1, 1, 2, -1])}) 4 0) (if (!= (% x {d}) 0) 2 0))))\n'
            f'(fn main () int (ensures true) (let s {row} (loop i 0 (- (len s) 1) ((n 0)) (let x (at s i) (next (bxor (shl n 1) (f {x})))))))')


def shapes(r):
    """Loops that come to rest, small functions with contracts, and division by constants: what the passes on rows change."""
    ends = [ref.MIN, ref.MIN + 1, ref.MAX, ref.MAX - 1, -1, 0, 1, 2, -2, 3, 7, 10, 64, -64]
    num = lambda: str(r.choice(ends) if r.random() < .3 else r.randint(-9, 9))
    small = lambda: str(r.randint(-3, 5))
    power = lambda: r.choice([1, 1, 1, -1]) * 2 ** r.randint(0, 62)
    divisor = lambda: str(power() if r.random() < .5 else r.randint(-70, 70))
    ints = ['a', 'b', 'p', 'q']

    def value(depth, names):
        if depth == 0 or r.random() < .25:
            return r.choice(names) if r.random() < .75 else num()
        x, k = value(depth - 1, names), r.random()
        if k < .2:
            return f'({r.choice("/%")} {x} {divisor()})'
        if k < .28:
            return f'(% {x} {value(depth - 1, names)})'
        if k < .36:
            return f'(if {asks(names)} {x} {value(depth - 1, names)})'
        if k < .5:
            return f'({r.choice(["g", "h"])} {x} {value(depth - 1, names)})'
        if k < .56:
            return f'(at s {x})'
        if k < .6:
            return '(len s)'
        return f'({r.choice(["+", "+", "+", "-", "-", "*", "band", "bxor"])} {x} {r.choice([small(), value(depth - 1, names)])})'

    def asks(names):
        k = r.random()
        if k < .15:
            return f'({r.choice(["=", "!="])} (% {r.choice(names)} {r.choice(["2", "4", "8", divisor()])}) {r.choice(["0", "0", small()])})'
        if k < .25:
            return f'(= (at s {r.choice(names)}) {small()})'
        return f'({r.choice(["<", "<=", ">", ">=", "=", "=", "!=", "!="])} {r.choice(names)} {r.choice([small(), small(), r.choice(names)])})'

    def small_function(name, calls):
        body = value(2, ['x', 'y']).replace('(at s ', '(+ 1 ').replace('(len s)', 'x')
        for other in ('g', 'h'):
            if other not in calls:
                body = body.replace(f'({other} ', '(- ')
        test = lambda *v: r.choice(['true', f'({r.choice(["<", ">=", "!=", "<="])} {r.choice(v)} {num()})', f'(or (< x {small()}) (> y {small()}))'])
        if r.random() < .3:
            body = f'(let z {body} (if (> z {small()}) (- z y) z))'
        return f'(fn {name} ((x int) (y int)) int (requires {test("x", "y")}) (ensures {test("result", "x")}) {body})'

    def rests():
        names = ints + (['i'] if r.random() < .4 else [])
        flag = r.random() < .35
        ask = r.choice(['ok', '(not ok)']) if flag else (f'({r.choice(["=", "!=", ">", "<"])} i {r.randint(1, 6)})' if r.random() < .2 else asks(ints if r.random() < .85 else names))
        same = re.fullmatch(r'\((!?=) (\S+) (\S+)\)', ask)
        first = r.random() < .5
        still = r.random() < .85
        both = lambda name, other: ((name, other) if first else (other, name))
        def step(name):
            other = value(2, names + ['i']) if name != 'ok' else r.choice([asks(names), asks(names + ['i']), 'true', 'false'])
            kept = name if still or r.random() < .5 else (small() if name != 'ok' else 'true')
            if same and name in same.groups() and r.random() < .5:
                kept = same[3] if name == same[2] else same[2]
            if r.random() < .2:
                kept = f'(let z {value(1, ints)} {kept})'   # a stop on the way that changes nothing
            if flag and name == 'ok' and r.random() < .5:
                return f'({r.choice(["and", "or"])} ok {other})'
            if r.random() < .1:
                return kept if name != 'ok' else 'ok'
            return '(if %s %s %s)' % ((ask,) + both(kept, other))
        body = f'(next {step("a")} {step("b")} {step("ok")})'
        k = r.random()
        if k < .2:
            body = f'(let c {value(1, names)} {body.replace("(next a", "(next c")})'
        elif k < .35:
            body = f'(done {asks(names + ["i"])} {r.choice(ints)} {body})'
        elif k < .45:
            body = f'(let c (+ a {small()}) (next (if {ask} a c) (if {ask} b (+ b c)) ok))'
        elif k < .6:
            body = f'(next {r.choice(["a", "(+ a 1)"])} (if {ask} b (loop i2 1 3 ((n b)) (next (if (= n {small()}) n (+ n {small()}))))) ok)'
        after = r.choice(['', '(+ a b)', '(if ok a b)', '(g a b)', '(- a (if ok 1 b))'])
        low, high = r.choice([('1', '12'), ('0', '(- (len s) 1)'), (small(), '9'), (str(ref.MAX - 5), str(ref.MAX)), (str(ref.MIN), str(ref.MIN + 6)), ('p', '(+ p 5)'), ('0', '(len s)')])
        return f'(loop i {low} {high} ((a {r.choice(ints[2:] + [small()])}) (b {r.choice(ints[2:] + [small()])}) (ok {r.choice(["true", "false"])})) {body} {after})'

    def rows():
        """A row walked by its length, itself or a copy that grows, shrinks or ends inside the loop."""
        low = r.choice(['0', '0', '0', '1', '-1', small()])
        high = r.choice(['(- (len s) 1)'] * 4 + ['(- (len s) 0)', '(len s)', '(- (len s) 2)'])
        one = value(1, ['i', 'p', '(at t i)', '(at s i)', '(at s i)'])
        t = r.choice([f'(set t i {one})', f'(push t {one})', f'(if (= i {r.randint(0, 5)}) "" t)', f'(if {asks(["i", "p"])} (push "" i) t)', 't'])
        return f'(loop i {low} {high} ((n {small()}) (t s)) (next (bxor n (at {r.choice(["s", "s", "t"])} i)) {t}) (+ n (len t)))'

    kind = r.random()
    body = rests() if kind < .65 else rows() if kind < .8 else value(3, ['p', 'q'])
    grows = f'(loop j 1 {r.randint(0, 6)} ((s "")) (next (push s {r.choice(["j", "0", "(- j 3)"])})))'
    if r.random() < .15:
        grows = f'(loop j 0 6 ((s (push "" {small()}))) (next (if (> (len s) {r.randint(0, 5)}) s (push s (+ (at s j) 1)))))'
    call = f'(f {num()} {num()} s)'
    if r.random() < .5:
        call = f'(loop m {small()} 6 ((t 0)) (next (bxor t (f m {r.choice([num(), "m", "t"])} s))))'
    return (f'{small_function("g", "")}\n{small_function("h", "g")}\n'
            f'(fn f ((p int) (q int) (s seq)) int (ensures true) {body})\n(fn main () int (ensures true) (let s {grows} {call}))')


def mutate(src, rng):
    edits = list(TOKENS.finditer(src))
    for _ in range(20):
        tok = rng.choice(edits)
        replacement = rng.choice(['', ')', '(', '@', '00', 'result', 'true', 'int', tok.group() + '!'])
        candidate = src[:tok.start()] + replacement + src[tok.end():]
        if bounded_loops(candidate) and ref.outcome(candidate)[0] == 'reject':
            return candidate
    return src + ')'


def generate(seed, count, is_wide=False, is_shapes=False):
    rng = random.Random(seed)
    if is_wide:
        yield from ((i, wide(rng)) for i in range(count))
        return
    if is_shapes:
        yield from ((i, shapes(rng) if i % 4 else division(rng, DIVISORS[i // 4 % len(DIVISORS)])) for i in range(count))
        return
    for i in range(count):
        gen = Generator(rng)
        src = gen.program()
        if i % 20 in (0, 1, 2, 3):
            a, b, c = rng.sample(NAMES, 3)
            if i % 20 == 0:
                init = f'(let {a} 5 {a})' if i == 0 or rng.randrange(2) else f'(loop {a} 0 0 (({b} 5)) (next {b}))'
                body = f'(loop {a} 0 3 (({b} {init}) ({c} (let {b} 0 {b}))) (next (+ {b} {a}) {c}))'
            elif i % 20 == 1:
                body = '(+ 1 ' * rng.randint(110, 160) + '0'
                body += ')' * body.count('(')
            elif i % 20 == 2:
                body = f'(let {a} 1 {a})'
                while len(body) < 600:
                    body = f'(+ {body} {body})' if len(body) < 300 else f'(+ {body} (let {a} 1 {a}))'
            else:
                body = rng.choice([f'(let {a} 0 (let {a} 1 {a}))',
                                   f'(loop {a} 0 0 (({b} {a})) (next {b}))',
                                   f'(loop {a} 0 0 (({b} 0) ({c} {b})) (next {b} {c}))'])
            yield i, f'(fn main () int (ensures true) {body})'
            continue
        # Deliberate boundary and evaluation-order examples, mixed with the recursive grammar.
        if i % 10 == 0:
            expr = rng.choice(['(% -9223372036854775808 -1)', '(/ -9223372036854775808 -1)',
                               '(+ 9223372036854775807 1)', '(/ 1 0)', '(- -9223372036854775808 1)',
                               '(if false (/ 1 0) 0)', '(loop i 9223372036854775807 9223372036854775807 ((a 0)) (next (+ a 1)))'])
            src = f'(fn main () int (ensures true) {expr})'
        if i % 5 == 1:
            src = mutate(src, rng)
        yield i, src


def bounded_loops(src):
    # shortcut: literal bounds or literal lets only; extend before generating other bounds.
    def bound(x):
        if isinstance(x, list) and len(x) == 4 and x[0] == 'let':
            if isinstance(x[2], str) and ref.INT_RE.fullmatch(x[2]):
                x = x[3]
        return int(x) if isinstance(x, str) and ref.INT_RE.fullmatch(x) else None

    try:
        pending = ref.read(src)
    except ref.Reject:
        return True
    while pending:
        x = pending.pop()
        if not isinstance(x, list) or not x:
            continue
        if x[0] == 'loop' and len(x) == 6:
            lo, hi = map(bound, x[2:4])
            if lo is None or hi is None or hi - lo > 3:
                return False
        pending.extend(x)
    return True


def seed_outcome(src, cwd, timeout, compiler):
    out = cwd / 'out'
    out.unlink(missing_ok=True)
    try:
        p = subprocess.run([compiler], input=src.encode('ascii'), cwd=cwd,
                           capture_output=True, timeout=timeout)
        line = p.stdout.decode('ascii', errors='replace').strip()
        if p.returncode == 2 and line == 'reject':
            return 'reject'
        if p.returncode == 3:
            return 'over-limit'
        if p.returncode:
            return f'seed exit {p.returncode}: {line}'
        p = subprocess.run([out], cwd=cwd, capture_output=True, timeout=timeout)
        line = p.stdout.decode('ascii', errors='replace').strip()
        return line if p.returncode == 0 or (p.returncode == 1 and line == 'stop') else f'out exit {p.returncode}: {line}'
    except subprocess.TimeoutExpired:
        return 'timeout'
    except OSError as exc:
        return f'exec error: {exc.strerror}'


def compare(src, cwd, timeout, compiler, fault=False):
    want = ref.outcome(src)[0]
    got = seed_outcome(src, cwd, timeout, compiler)
    if fault and got == 'value 0':
        got = 'value 1'
    return want, got


def spans(parts):
    """(start, end) of every word and bracketed form, longest first."""
    found, opened = [], []
    for i, x in enumerate(parts):
        if x == '(':
            opened.append(i)
        elif x == ')' and opened:
            found.append((opened.pop(), i + 1))
        elif x != ')':
            found.append((i, i + 1))
    return sorted(found, key=lambda s: s[0] - s[1])


def shrink(src, pair, cwd, timeout, compiler, fault=False):
    def preserves(s):
        if not bounded_loops(s) or ref.outcome(s)[0] != pair[0]:
            return False
        return compare(s, cwd, timeout, compiler, fault) == pair

    # Replace a bracketed form by one of its own parts while the outcome pair stays the same.
    word = re.compile(r'[()]|[^\s()]+')
    changed = True
    while changed:
        changed = False
        parts = word.findall(src)
        for start, end in spans(parts):
            for a, b in [(0, 0)] + [s for s in spans(parts) if start < s[0] and s[1] <= end]:
                trial = ' '.join(parts[:start] + parts[a:b] + parts[end:])
                if preserves(trial):
                    src, changed = trial, True
                    break
            if changed:
                break
    return src


def batch(args):
    cases, timeout, compiler, fault = args
    counts = Counter()
    failures = []
    with tempfile.TemporaryDirectory() as tmp:
        cwd = Path(tmp)
        for i, src in cases:
            want, got = compare(src, cwd, timeout, compiler, fault)
            if got == 'over-limit':
                counts[got] += 1
            elif want == got and (want in ('reject', 'stop') or want.startswith('value ')):
                counts['value bool' if want in ('value true', 'value false') else 'value int' if want.startswith('value ') else want] += 1
            else:
                counts['mismatch'] += 1
                # Shrinking takes seconds, so only the first mismatch of a batch is shrunk.
                failures.append((i, want, got, src if failures else shrink(src, (want, got), cwd, timeout, compiler, fault)))
    return counts, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=[1], nargs='+')
    parser.add_argument('--count', type=int, default=1000, help='programs per RNG seed')
    parser.add_argument('--workers', type=int, choices=range(1, 7), default=6)
    parser.add_argument('--timeout', type=float, default=2)
    parser.add_argument('--compiler', type=Path, default=BINARY)
    parser.add_argument('--wide', action='store_true', help='programs with more live values than registers')
    parser.add_argument('--shapes', action='store_true', help='loops that come to rest, small functions with contracts, division by constants')
    parser.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    if args.count < 1 or args.timeout <= 0:
        parser.error('count and timeout must be positive')
    compiler = args.compiler.resolve()
    if args.selftest:
        counts, failures = batch(([(0, '(fn main () int (ensures true) 0)')], args.timeout, compiler, True))
        print('selftest:', counts, failures)
        if counts['mismatch'] != 1 or failures[0][1:3] != ('value 0', 'value 1'):
            return 1
        return 0
    failed = False
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        runs = [(seed, list(generate(seed, args.count, args.wide, args.shapes)), []) for seed in args.seed]
        for i in range(0, args.count, 50):
            for _, cases, jobs in runs:
                jobs.append(pool.submit(batch, (cases[i:i + 50], args.timeout, compiler, False)))
        for seed, _, jobs in runs:
            total = Counter({kind: 0 for kind in ('value int', 'value bool', 'stop', 'reject',
                                                 'over-limit', 'mismatch')})
            errors = []
            for job in jobs:
                counts, failures = job.result()
                total.update(counts)
                errors.extend(failures)
            print(f'seed={seed} count={args.count}: {dict(sorted(total.items()))}', flush=True)
            for i, want, got, src in sorted(errors):
                print(f'mismatch {seed}:{i} ref={want!r} seed={got!r} program={src!r}', flush=True)
            failed |= bool(errors)
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
