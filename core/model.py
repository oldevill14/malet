#!/usr/bin/env python3
"""Random test of rows, maps, set, compare and muldiv in the core reference against plain Python
lists, dicts and exact fractions (outside seed lineage). Usage: model.py [--seed N] [--count N]"""
import argparse
from fractions import Fraction
from functools import cmp_to_key
import math
import random
import sys

import ref

DECLS = '(data P (A) (B (x int) (y seq)) (C (z (opt bool))))\n'
P = ('data', [('A', []), ('B', [('x', 'int'), ('y', ('seq', 'int'))]), ('C', [('z', ('opt', 'bool'))])])
SMALL = [ref.MIN, -1, 0, 1, 2, ref.MAX]


# A type is 'int', 'bool', P, or (word, part types ...). A value is an int, a bool, a list for a row,
# a list of [key, value] pairs in order for a map, or a tuple (case number, fields ...).

def a_type(r, depth):
    word = r.choice(['int', 'bool'] if depth == 0 else ['int', 'bool', 'seq', 'seq', 'map', 'opt', 'res', 'data'])
    if word == 'data':
        return P
    return word if word in ('int', 'bool') else (word, *[a_type(r, depth - 1) for _ in range(2 if word == 'map' else 1)])


def fields(t):
    """The cases of a type: (name, field types)."""
    if t[0] == 'opt':
        return [('Some', [t[1]]), ('None', [])]
    if t[0] == 'res':
        return [('Ok', [t[1]]), ('Err', ['int', ('seq', 'int')])]
    return [(name, [ft for _, ft in fs]) for name, fs in t[1]]


def a_value(r, t):
    if t == 'int':
        return r.choice(SMALL)
    if t == 'bool':
        return r.random() < 0.5
    if t[0] == 'seq':
        return [a_value(r, t[1]) for _ in range(r.randrange(4))]
    if t[0] == 'map':
        out = []
        for _ in range(r.randrange(4)):
            out = map_put(t, out, a_value(r, t[1]), a_value(r, t[2]))
        return out
    cases = fields(t)
    i = r.randrange(len(cases))
    return (i, *[a_value(r, ft) for ft in cases[i][1]])


def cmp(t, a, b):
    """The order of compare, written from the specification."""
    if t in ('int', 'bool'):
        return (a > b) - (a < b)
    if t[0] in ('seq', 'map'):
        for x, y in zip(a, b):
            c = cmp(t[1], x, y) if t[0] == 'seq' else cmp(t[1], x[0], y[0]) or cmp(t[2], x[1], y[1])
            if c:
                return c
        return cmp('int', len(a), len(b))
    if a[0] != b[0]:
        return cmp('int', a[0], b[0])
    return next((c for ft, x, y in zip(fields(t)[a[0]][1], a[1:], b[1:]) if (c := cmp(ft, x, y))), 0)


def map_put(t, m, k, v):
    return sorted(map_del(t, m, k) + [[k, v]], key=cmp_to_key(lambda x, y: cmp(t[1], x[0], y[0])))


def map_del(t, m, k):
    return [p for p in m if cmp(t[1], p[0], k)]


def text(t):
    if isinstance(t, str) or t == P:
        return 'P' if t == P else t
    return 'seq' if t == ('seq', 'int') else f"({t[0]} {' '.join(map(text, t[1:]))})"


def source(r, t, v):
    """An expression that makes the value v."""
    if t in ('int', 'bool'):
        return str(v).lower()
    if t[0] in ('seq', 'map'):
        out = '""' if t == ('seq', 'int') else f'(empty {text(t)})'
        for x in v if t[0] == 'seq' else r.sample(v, len(v)):
            out = f'(push {out} {source(r, t[1], x)})' if t[0] == 'seq' else f'(mput {out} {source(r, t[1], x[0])} {source(r, t[2], x[1])})'
        return out
    name, types = fields(t)[v[0]]
    parts = [source(r, ft, x) for ft, x in zip(types, v[1:])]
    if name == 'Err':
        return f'(Err {text(t[1])} (Fault (code {parts[0]}) (what {parts[1]})))'
    if name == 'None':
        return f'(None {text(t[1])})'
    if t == P:
        parts = [f'({f} {p})' for (f, _), p in zip(P[1][v[0]][1], parts)]
    return '(' + ' '.join([name] + parts) + ')'


def run(body, want):
    src = f'{DECLS}(fn main () int (ensures true) {body})'
    got = ref.outcome(src)
    if got[0] != want:
        sys.exit(f'DIFFERENT: expected {want}, got {got}\n{src}')


def compares(r):
    t = a_type(r, 3)
    a = a_value(r, t)
    b = a_value(r, t) if r.random() < 0.7 else a
    run(f'(compare {source(r, t, a)} {source(r, t, b)})', f'value {cmp(t, a, b)}')


def muldivs(r):
    near = [ref.MIN, ref.MIN + 1, ref.MAX, ref.MAX - 1, *range(-7, 8)]
    a, b, c = [r.choice(near) if r.random() < 0.7 else r.randint(ref.MIN, ref.MAX) for _ in range(3)]
    if r.random() < 0.3:   # ties
        a, b, c = r.choice([-1, 1]) * (2 * r.randrange(2 ** 31) + 1), r.randrange(1, 2 ** 31), 0
        b, c = b, 2 * b * r.choice([-1, 1])
    mode = r.choice(ref.ROUNDS)
    want = 'stop'
    if c:
        q = Fraction(a * b, c)
        half = Fraction(1, 2)
        n = {'down': math.trunc(q), 'up': math.ceil(abs(q)) * (1 if q > 0 else -1),
             'half_up': math.floor(abs(q) + half) * (1 if q > 0 else -1), 'half_even': round(q)}[mode]
        want = f'value {n}' if ref.MIN <= n <= ref.MAX else 'stop'
    run(f'(muldiv {a} {b} {c} {mode})', want)


def versions(r):
    """One program that makes many values from each other, then checks every one of them, old and new."""
    kind = r.choice(['seq', 'map'])
    t = ('seq', r.choice(['int', 'bool', P])) if kind == 'seq' else ('map', r.choice(['int', ('seq', 'int'), P]), 'int')
    made = [a_value(r, t)]
    lets = [('v0', source(r, t, made[0]))]
    for i in range(1, 16):
        j = i - 1 if r.random() < 0.6 else r.randrange(i)
        old, e = made[j], a_value(r, t[1])
        s = source(r, t[1], e)
        if kind == 'seq' and old and r.random() < 0.6:
            at = r.randrange(len(old))
            made.append(old[:at] + [e] + old[at + 1:])
            lets.append((f'v{i}', f'(set v{j} {at} {s})'))
        elif kind == 'seq':
            made.append(old + [e])
            lets.append((f'v{i}', f'(push v{j} {s})'))
        elif r.random() < 0.3:
            made.append(map_del(t, old, e))
            lets.append((f'v{i}', f'(mdel v{j} {s})'))
        else:
            made.append(map_put(t, old, e, i))
            lets.append((f'v{i}', f'(mput v{j} {s} {i})'))
    bad = '0'
    for i, v in enumerate(made):
        same = f'(and (= (len v{i}) {len(v)}) (= (compare v{i} {source(r, t, v)}) 0))'
        for n, x in enumerate(v):
            y, yt = (x, t[1]) if kind == 'seq' else (x[1], 'int')
            same = f'(and {same} (= (compare (at v{i} {n}) {source(r, yt, y)}) 0))'
            if kind == 'map':
                same = f'(and {same} (= (compare (mkey v{i} {n}) {source(r, t[1], x[0])}) 0))'
        if kind == 'map':
            k = a_value(r, t[1])
            found = [p[1] for p in v if not cmp(t[1], p[0], k)]
            same = f'(and {same} (= (match (mget v{i} {source(r, t[1], k)}) ((Some x) x) ((None) -1)) {found[0] if found else -1}))'
        bad = f'(if {same} {bad} {i + 1})'
    for name, e in reversed(lets):
        bad = f'(let {name} {e} {bad})'
    run(bad, 'value 0')


def large(r, steps):
    """The storage of the runner itself, with sizes that programs of the test above do not reach.
    One change in 20 is made to an older value; the newest value stays last and keeps growing."""
    rows, maps = [(ref.Seq(ref.Box(ref.array('q')), 0), [])], [(ref.Map(), {})]

    def add(made, change):
        if r.random() < 0.95:
            made.append(change(*made[-1]))
        else:
            made.insert(-1, change(*r.choice(made)))
        if len(made) > 400:   # keep the first and the newest to check at the end
            del made[1]

    def change_row(s, plain):
        e = r.randint(ref.MIN, ref.MAX)
        if plain and r.random() < 0.5:
            i = r.randrange(len(plain))
            return s.set(i, e), plain[:i] + [e] + plain[i + 1:]
        return s.push(e), plain + [e]

    def change_map(m, plain):
        k, e = r.randrange(1500), r.randint(ref.MIN, ref.MAX)
        if r.random() < 0.2:
            return m.delete(k), {x: y for x, y in plain.items() if x != k}
        return m.put(k, e), {**plain, k: e}
    for _ in range(steps):
        add(rows, change_row)
        add(maps, change_map)
    if len(maps[-1][0].chunks) < 2:
        sys.exit('the map stayed too small to test')
    for s, plain in rows:
        if list(s.items()) != plain or [s.at(i) for i in range(s.n)] != plain:
            sys.exit('DIFFERENT: a row')
    for m, plain in maps:
        if [m.pair(i) for i in range(m.n)] != sorted(plain.items()) or any(m.get(k).vals != ([plain[k]] if k in plain else []) for k in range(1500)):
            sys.exit('DIFFERENT: a map')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--count', type=int, default=3000)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    for _ in range(args.count):
        compares(rng)
        muldivs(rng)
    for _ in range(args.count // 10):
        versions(rng)
    large(rng, max(args.count, 1000))
    print(f'{args.count} compare, {args.count} muldiv, {args.count // 10} programs of 15 changes to rows and maps, '
          f'{max(args.count, 1000)} changes to one large row and map: no difference')
