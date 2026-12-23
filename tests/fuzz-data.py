#!/usr/bin/env python3
"""Random programs with data, opt, res, map, rows, compare, muldiv, const, try, match and several files: what a compiled
compiler makes of them must agree with ref.py. Every third program is damaged by one random edit.
With --par every main has a par with values of a random type, compared with the loop that pushes the same values.
With --form every program has its steps in a row, try as a step of loops, fields and arms in a random order, and and or with
several parts, reserved words and names of functions as local names, and ) left over; many have rows written directly, also as
constants, and a main that takes raw, which check opens as a step of blocks and loops and as one expression.
With --ways conditions are and, or, not and let in each other, whose boxes are made on some ways only.
With --form or --ways many an if has several ways.
Usage: fuzz-data.py EXE [--seed N] [--count N] [--par] [--form] [--ways] [--core DIR]   Exit 1 when a program disagrees."""
import argparse, os, random, re, subprocess, sys, tempfile, time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
p = argparse.ArgumentParser()
p.add_argument('exe'); p.add_argument('--seed', type=int, default=1); p.add_argument('--count', type=int, default=1500)
p.add_argument('--core', default=HOME + '/core'); p.add_argument('--par', action='store_true'); p.add_argument('--form', action='store_true')
p.add_argument('--ways', action='store_true')
A = p.parse_args()
sys.path[:0] = [A.core, HOME + '/tests']
import ref
if A.form: import form

# FINAL of loop, and the rule that a name for a res must be used, came to ref.py together
NEW = ref.outcome('(fn main () int (ensures true) (loop i 0 1 ((a 1)) (next i) (+ a 1)))')[0] == 'value 2'
INTS = [0, 1, -1, 2, 3, 5, 7, 10, 255, 256, 4095, 4096, -4096, 65536, 2**31, 2**62, 2**63 - 1, -2**63]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.types = [('Fault', [('Fault', [('code', 'int'), ('what', 'seq')])], None)]   # name, cases, file
        self.fns, self.consts = [], []
        self.file, self.uses = None, set()

    def name(self, x='v'):
        self.n += 1
        return f'{x}{self.n}'

    def far(self, name, file):   # a name as the current file must write it
        if file == self.file or name == 'Fault':
            return name
        self.uses.add(file)
        return f'{file}.{name}'

    def type(self, depth=2):
        r = self.r
        k = r.randrange(9 if depth else 4)
        if k < 2: return 'int'
        if k == 2: return 'bool'
        if k == 3: return 'seq'
        if k < 6: return ('data', r.randrange(len(self.types)))
        t = self.type(depth - 1)
        if r.random() < .3: return ('map', r.choice(['int', 'int', 'seq', t]), self.type(depth - 1))
        k = r.choice(['opt', 'res', 'seq'])
        return 'seq' if (k, t) == ('seq', 'int') else (k, t)

    def show(self, t):
        if isinstance(t, str): return t
        if t[0] == 'data': return self.far(self.types[t[1]][0], self.types[t[1]][2])
        return f'({" ".join([t[0]] + [self.show(y) for y in t[1:]])})'

    def cases(self, t):
        if t[0] == 'data':
            d = self.types[t[1]]
            return [(self.far(c, d[2]), [f for _, f in fs]) for c, fs in d[1]]
        return [('Some', [t[1]]), ('None', [])] if t[0] == 'opt' else [('Ok', [t[1]]), ('Err', [('data', 0)])]

    def leaf(self, t, env):
        r = self.r
        near = [n for n, y in env if y == t]
        if near and r.random() < .8: return r.choice(near)
        if t == 'raw': return r.choice(near)   # only main makes one
        if t in ('int', 'bool', 'seq') or A.form and t[0] == 'seq':
            c = [(n, f) for n, y, f in self.consts if y == t]
            if c and r.random() < .3: return self.far(*r.choice(c))
        if t == 'int': return hex(r.randrange(1 << r.randrange(1, 63))) if r.random() < .2 else str(r.choice(INTS) if r.random() < .1 else r.randrange(-9, 10))
        if t == 'bool': return r.choice(['true', 'false'])
        if t == 'seq': return r.choice(['""', '"a"', '"ab"', '"ก"', '"\\ff\\00"', '"abc"'])
        if t[0] == 'data':
            d = self.types[t[1]]
            c, fs = r.choice(d[1])
            return '(' + ' '.join([self.far(c, d[2])] + [f'({f} {self.leaf(y, env)})' for f, y in fs]) + ')'
        if A.form and t[0] == 'seq' and r.random() < .4: return self.row(t, lambda y: self.leaf(y, env))
        if t[0] == 'seq': return f'(empty {self.show(t)})' if r.random() < .4 else f'(push (empty {self.show(t)}) {self.leaf(t[1], env)})'
        if t[0] == 'map':
            out = f'(empty {self.show(t)})'
            for _ in range(r.choice([0, 1, 1, 2, 4])): out = f'(mput {out} {self.leaf(t[1], env)} {self.leaf(t[2], env)})'
            return out
        if t[0] == 'opt': return f'(None {self.show(t[1])})' if r.random() < .3 else f'(Some {self.leaf(t[1], env)})'
        return f'(Err {self.show(t[1])} {self.leaf(("data", 0), env)})' if r.random() < .3 else f'(Ok {self.leaf(t[1], env)})'

    def row(self, t, e):   # written directly
        y = 'int' if t == 'seq' else t[1]
        return '(' + ' '.join(['seq', self.show(y)] + [e(y) for _ in range(self.r.choice([0, 1, 1, 2, 3, 5]))]) + ')'

    def literal(self, t):
        return self.leaf(t, []) if isinstance(t, str) and (t != 'seq' or self.r.random() < .6) else self.row(t, self.literal)

    def opened(self, env, d):   # a check without its two values, and what its condition and the good value see
        inner = list(env); x = self.leaf('raw', env); n = self.bind('seq', inner)
        c = self.expr('bool', inner, d) if self.r.random() < .4 else f'({self.r.choice(["<", ">", "!="])} (len {n}) {self.r.randrange(5)})'
        return f'(check {n} {x} {c}', inner

    def bind(self, t, env, x='v'):
        n = self.name(x)
        env.append((n, t))
        return n

    def use(self, new, env, t, d, out=''):   # the body in which every new name for a res is used
        out = out or self.expr(t, env, d)
        for n, y in new:
            if y[0] == 'res' and not re.search(rf'\b{n}\b', out):
                out = f'(if (= (compare {n} {n}) 0) {out} {self.leaf(t, [])})'
        return out

    def change(self, p, t, env, d):   # what stands in place p, of type t, changed inside: rows in fields, in rows, in maps
        r = self.r
        if d <= 0 or isinstance(t, str) and t != 'seq' or t[0] == 'res': return p if r.random() < .4 else self.leaf(t, env) if t != 'int' else f'(bxor {p} {r.randrange(9)})'
        if t == 'seq' or t[0] == 'seq':
            y = 'int' if t == 'seq' else t[1]
            i = r.choice([f'(- (len {p}) 1)', '0', '0', f'(- (len {p}) {r.randrange(1, 4)})'])
            j = i if r.random() < .7 else r.choice(['0', '1', f'(- (len {p}) 1)'])   # sometimes the change of another place
            x = self.change(f'(at {p} {j})', y, env, d - 1) if r.random() < .8 else self.leaf(y, env)
            k = r.randrange(8)
            if k == 0: return f'(push {p} {self.leaf(y, env)})'
            if k == 1: return f'(set {p} {i} {x})'
            if k == 2: return f'(if (> (len {p}) 1) (set {p} 1 {self.change(f"(at {p} 0)", y, env, d - 1)}) {p})'   # one row in two places
            return f'(if (> (len {p}) 0) (set {p} {i} {x}) (push {p} {self.leaf(y, env)}))'
        if t[0] == 'map':
            k, n = self.leaf(t[1], env), self.name()
            x = self.change(n, t[2], env, d - 1)
            other = r.choice([p, f'(mput {p} {k} {self.leaf(t[2], env)})'])
            if t[2][0] == 'res' and n not in x: x = n
            m = p if r.random() < .9 else f'(mdel {p} {k})'
            return f'(match (mget {p} {k}) ((Some {n}) (mput {m} {k} {x})) ((None) {other}))'
        if t[0] == 'opt':
            n = self.name()
            return f'(match {p} ((Some {n}) (Some {n if t[1][0] == "res" else self.change(n, t[1], env, d - 1)})) ((None) (None {self.show(t[1])})))'
        name, cases, file = self.types[t[1]]
        if not cases[0][1] and len(cases) == 1: return p
        if len(cases) > 1:   # the same case again, some of its fields changed
            out = f'(match {p}'
            for c, fs in cases:
                ns, c = [self.name() for _ in fs], self.far(c, file)
                out += f' (({" ".join([c] + ns)}) (' + ' '.join([c] + [f'({f} {n if y[0] == "res" or r.random() < .5 else self.change(n, y, env, d - 1)})' for n, (f, y) in zip(ns, fs)]) + '))'
            return out + ')'
        if file: self.far('', file)
        fs, out = cases[0][1], {}
        for f, y in fs:
            if r.random() < .6:
                from_, _ = r.choice([g for g in fs if g[1] == y] + [(f, y)] * 3)
                out[f] = self.change(f'(get {p} {from_})', y, env, d - 1)
        if not out: out[fs[0][0]] = f'(get {p} {fs[0][0]})'
        if r.random() < .7: return f'(with {p} ' + ' '.join(f'({f} {x})' for f, x in out.items()) + ')'
        return '(' + ' '.join([self.far(cases[0][0], file)] + [f'({f} {out.get(f, f"(get {p} {f})")})' for f, _ in fs]) + ')'

    def promise(self, env):   # an ensures that reads fields of parameters which the body may have changed
        r, out = self.r, []
        for n, t in env:
            if t[0] != 'data' or r.random() < .3: continue
            _, cases, file = self.types[t[1]]
            if len(cases) > 1:
                arms = ''
                for c, fs in cases:
                    k = r.choice([i for i, (_, y) in enumerate(fs) if y in ('int', 'seq')] or [-1])
                    x = self.name()
                    arms += f' (({" ".join([self.far(c, file)] + [x if i == k else "_" for i in range(len(fs))])}) ' + ('true' if k < 0 else f'(!= (band {x if fs[k][1] == "int" else f"(len {x})"} 7) {r.randrange(8)})') + ')'
                out.append(f'(match {n}{arms})')
                continue
            for f, y in cases[0][1]:
                if r.random() < .5 or y not in ('int', 'seq'): continue
                if file: self.far('', file)
                out.append(f'(!= (band (get {n} {f}) 7) {r.randrange(8)})' if y == 'int' else r.choice([f'(!= (len (get {n} {f})) {r.randrange(9)})'] * 3 + [f'(= (compare (get {n} {f}) (get {n} {f})) 0)']))
        p = 'true'
        for x in out: p = x if p == 'true' else f'(and {p} {x})'
        return p

    def changed(self, t, env, d):
        r, inner = self.r, list(env)
        v = self.expr(t, env, d - 1); a = self.bind(t, inner)
        k = r.randrange(4)
        if k == 0: return f'(loop {self.name("i")} 0 {r.randrange(5)} (({a} {v})) (next {self.change(a, t, inner, 3)}))'
        c = self.name()
        after = r.choice([c, f'(if (> (compare {a} {c}) {r.choice(["0", "-1"])}) {a} {c})', self.change(c, t, inner + [(c, t)], 2)])
        return f'(let {a} {v} (let {c} {self.change(a, t, inner, 3)} {after}))'

    def more_ways(self, e, t):   # of an if, behind its first
        return ''.join(f'{e("bool", 2)} {e(t, 2)} ' for _ in range(self.r.choice([0, 0, 1, 1, 2, 4]))) if A.form or A.ways else ''

    def expr(self, t, env, d):
        r = self.r
        if d <= 0 or t == 'raw': return self.leaf(t, env)
        if A.form and any(y == 'raw' for _, y in env) and r.random() < .15:
            head, inner = self.opened(env, d - 2)
            return f'{head} {self.expr(t, inner, d - 1)} {self.expr(t, env, d - 1)})'
        if A.form and (t == 'seq' or t[0] == 'seq') and r.random() < .15: return self.row(t, lambda y: self.expr(y, env, d - 2))
        if (t == 'seq' or t[0] in ('seq', 'map', 'opt', 'data')) and r.random() < .25: return self.changed(t, env, d)
        if A.par and (t == 'seq' or t[0] == 'seq') and r.random() < .3: return self.par('int' if t == 'seq' else t[1], env, d - 1)[0]
        e = lambda y, k=1: self.expr(y, env, d - k)
        if A.ways and t == 'bool' and r.random() < .7: return self.cond(env, r.randint(1, min(d, 4)))
        if A.ways and r.random() < .25: return f'(if {self.cond(env, r.randint(1, min(d, 4)))} {e(t)} {self.more_ways(e, t)}{e(t)})'
        k = r.randrange(16)
        if k == 0: return f'(if {e("bool")} {e(t)} {self.more_ways(e, t)}{e(t)})'
        if k == 1:
            y = self.type()
            inner = list(env); v = e(y); n = self.bind(y, inner)
            return f'(let {n} {v} {self.use([(n, y)], inner, t, d - 1)})'
        if k in (2, 3):
            y = self.type(1)
            if isinstance(y, str): y = r.choice([('data', r.randrange(len(self.types))), ('opt', y), ('res', y)])
            if y[0] in ('seq', 'map'): y = ('opt', y)
            out = f'(match {e(y)}'
            for c, fs in self.cases(y):
                inner, new, names = list(env), [], []
                for f in fs:
                    if r.random() < .3: names.append('_')
                    else: names.append(self.bind(f, inner)); new.append((names[-1], f))
                out += f' (({" ".join([c] + names)}) {self.use(new, inner, t, d - 1)})'
            return out + ')'
        if k in (4, 5):
            fs = [f for f in self.fns if f[2] == t and ('raw' not in f[1] or any(y == 'raw' for _, y in env))]
            if fs:
                f = r.choice(fs)
                return '(' + ' '.join([self.far(f[0], f[3])] + [e(y, 2) for y in f[1]]) + ')'
        if k == 6:
            found = [(i, j) for i, (_, cs, _) in enumerate(self.types) if len(cs) == 1 for j, (_, y) in enumerate(cs[0][1]) if y == t]
            if found:
                i, j = r.choice(found)
                if self.types[i][2]: self.far('', self.types[i][2])
                return f'(get {e(("data", i))} {self.types[i][1][0][1][j][0]})'
        if k == 7:
            y, inner = 'seq' if t == 'int' else ('seq', t), list(env)
            if r.random() < .4: y = r.choice([('map', t, self.type(1)), ('map', r.choice(['int', 'seq']), t)])
            v = e(y)
            if y[0] == 'map' and y[1] == t:
                n = self.bind(y, inner)
                return f'(let {n} {v} (if (> (len {n}) 0) (mkey {n} (- (len {n}) 1)) {self.expr(t, inner, d - 2)}))'
            if r.random() < .1: return f'(at {v} {r.choice(["0", "1", e("int")])})'
            n = self.bind(y, inner)
            return f'(let {n} {v} (if (> (len {n}) 1) (at {n} (- (len {n}) {r.choice("12")})) {self.expr(t, inner, d - 2)}))'
        if k == 8:
            inner, v, a, b = list(env), self.name('i'), self.name('a'), self.name('b')
            y = self.type(1)
            acc = [(a, t), (b, y)]
            head = f'(loop {v} 0 {r.randrange(4)} (({a} {e(t)}) ({b} {e(y)})) '
            inner += acc + [(v, 'int')]
            lead = opens = ''
            if A.form and any(y == 'raw' for _, y in env) and r.random() < .5:
                opens, now = self.opened(inner, d - 3)
                opens += f' {self.expr(t, inner, d - 2)}) '
                inner = now
            if A.form and t[0] == 'res' and r.random() < .7:   # Err leaves the loop, with whatever is in hand
                z = self.type(0)
                lead = self.expr(('res', z), inner, d - 2)
                n = self.name()
                lead = f'(try {n} {lead}'
                inner.append((n, z))
            done = r.random() < .4
            step = f'(next {self.expr(t, inner, d - 2)} {self.expr(y, inner, d - 2)})'
            if done: step = f'(done {self.expr("bool", inner, d - 2)} {self.expr(t, inner, d - 2)} {step})'
            if lead: step = f'{lead} {step})'
            for n, z in acc:
                if z[0] == 'res' and not re.search(rf'\b{n}\b', step):
                    step = f'(let {self.name("u")} (compare {n} {n}) {step})'
            step = opens + step
            end = f' {self.expr(t, env + acc, d - 2)}' if NEW and r.random() < .4 else ''
            return head + step + ('' if end.strip() == a else end) + ')'
        if t == 'int':
            if k < 11:
                y = self.type()
                return f'(compare {e(y)} {e(y)})'
            if k < 13: return f'(muldiv {e("int")} {e("int")} {e("int") if r.random() < .2 else r.choice([1, 2, 3, -2, 5, 7, 2**62, -2**63])} {r.choice(["down", "up", "half_up", "half_even"])})'
            if k == 13: return f'(len {e(r.choice(["seq", ("seq", "bool"), ("seq", "seq"), ("seq", ("data", 0)), ("map", "int", self.type(1)), ("map", "seq", "int")]))})'
            return f'({r.choice(["+", "-", "band", "bxor", "bor"])} {e("int")} {e("int")})' if r.random() < .85 else f'({r.choice("*/%")} {e("int")} {e("int")})'
        if t == 'bool':
            if k < 14: return f'({r.choice(["<", "<=", ">", ">=", "=", "!="])} {e("int")} {e("int")})'
            return f'({r.choice(["and", "or"])} {e("bool")} {e("bool")})' if k == 14 else f'(not {e("bool")})'
        if t == 'seq' or t[0] == 'seq':
            y = 'int' if t == 'seq' else t[1]
            if r.random() < .5:   # a row that an older name still holds, changed once or in a loop
                inner = list(env); v = e(t); n = self.bind(t, inner)
                i, b = self.name('i'), self.name('b')
                new = self.leaf(y, inner)
                m = f'(if (> (len {n}) 0) (set {n} (- (len {n}) 1) {new}) {n})' if r.random() < .5 else \
                    f'(loop {i} 0 (- (len {n}) 1) (({b} {n})) (next (set {b} {i} {new})))'
                c = self.bind(t, inner)
                both = f'(if (> (compare {n} {c}) {r.choice(["0", "-1"])}) {n} {c})'
                return f'(let {n} {v} (let {c} {m} {r.choice([both, self.expr(t, inner, d - 2)])}))'
            return f'(set (push {e(t)} {self.leaf(y, env)}) {r.choice(["0", "0", "0", e("int")])} {e(y)})' if k < 12 else f'(push {e(t)} {e(y)})'
        if t[0] == 'data' and len(self.types[t[1]][1]) == 1 and self.types[t[1]][1][0][1] and k < 13:
            if self.types[t[1]][2]: self.far('', self.types[t[1]][2])
            fs = [f for f in self.types[t[1]][1][0][1] if r.random() < .5] or self.types[t[1]][1][0][1][:1]
            return f'(with {e(t)} ' + ' '.join(f'({f} {e(y)})' for f, y in fs) + ')'
        if t[0] == 'data':
            d2 = self.types[t[1]]
            c, fs = r.choice(d2[1])
            return '(' + ' '.join([self.far(c, d2[2])] + [f'({f} {e(y)})' for f, y in fs]) + ')'
        if t[0] == 'res' and k < 13:
            y = self.type(1)
            inner = list(env); v = e(('res', y)); n = self.bind(y, inner)
            return f'(try {n} {v} {self.use([(n, y)], inner, t, d - 1)})'
        if t[0] == 'map':
            if k < 9: return f'(mput {e(t)} {e(t[1])} {e(t[2])})'
            if k < 13: return f'(mdel {e(t)} {e(t[1])})'
            i, a = self.name('i'), self.name('a')   # many keys in one map, some of them taken out again
            key = f'(% (* {i} {r.choice([3, 7, 11])}) {r.choice([5, 13, 64])})'
            key = key if t[1] == 'int' else f'(push "" {key})' if t[1] == 'seq' else self.leaf(t[1], env)
            put = f'(mput {a} {key} {self.leaf(t[2], env)})'
            return f'(loop {i} 1 {r.choice([3, 20, 40])} (({a} {e(t)})) (next (if (= (% {i} 3) 2) (mdel {a} {key}) {put})))'
        if t[0] == 'opt':
            if r.random() < .5:
                y = r.choice(['int', 'seq', self.type(1)])
                return f'(mget {e(("map", y, t[1]))} {e(y)})'
            return f'(Some {e(t[1])})'
        return f'(Ok {e(t[1])})'

    def cond(self, env, d, near=()):   # and, or, not and let in each other; what a let holds is often asked behind another part only
        r = self.r
        if d <= 0 or r.random() < .1:
            if near and r.random() < .8:
                n, y = r.choice(near)
                if y[0] in ('seq', 'map') or y == 'seq': return f'({r.choice([">", "=", "<"])} (len {n}) {r.randrange(3)})'
                return f'({r.choice(["=", "!=", "<"])} (compare {n} {self.leaf(y, env)}) 0)'
            return self.leaf('bool', env) if r.random() < .3 else f'({r.choice(["<", "=", "!=", ">="])} {self.leaf("int", env)} {self.leaf("int", env)})'
        k = r.randrange(10)
        if k < 4: return f'({r.choice(["and", "or"])} {self.cond(env, d - 1, near)} {self.cond(env, d - 1, near)})'
        if k < 5: return f'(not {self.cond(env, d - 1, near)})'
        if k < 6: return self.expr('bool', env, min(d - 1, 2))
        y = self.type()
        while y in ('int', 'bool'): y = self.type()
        inner = list(env); v = self.expr(y, env, min(d - 1, 2)); n = self.bind(y, inner)
        first, last = self.cond(inner, d - 2, near), self.cond(inner, d - 1, [*near, (n, y)])
        body = f'({r.choice(["and", "or"])} {first} {last})' if r.random() < .7 else last
        if y[0] == 'res' and not re.search(rf'\b{n}\b', body): body = f'(if (= (compare {n} {n}) 0) {body} true)'
        return f'(let {n} {v} {body})'

    def par(self, t, env, d):   # its text, and the text of the loop that means the same
        r = self.r
        lo = r.choice([2**63 - 6, -2**63]) if r.random() < .05 else r.randrange(-9, 10)
        hi = min(lo + r.choice([-1, 0, 1, 2, 3, 5, 9, 40, 200]), 2**63 - 1) if lo > -2**63 else lo + r.randrange(9)
        inner = list(env); i = self.bind('int', inner, 'i')
        e = self.expr(t, inner, d)
        for _ in range(r.choice([0, 0, 0, 1, 2])):   # one NAME that stops
            e = f'(let {self.name()} (% 7 (- {i} {r.randint(lo, max(lo, hi))})) {e})'
        out, row = self.name('o'), self.show('seq' if t == 'int' else ('seq', t))
        start = '""' if t == 'int' else f'(empty {row})'
        return f'(par {i} {lo} {hi} {e})', f'(loop {i} {lo} {hi} (({out} {start})) (next (push {out} {e})))'

    def main(self):
        if not A.par: return self.expr('int', [], 5)
        a, b = self.name('a'), self.name('b')
        one, two = self.par(self.type(), [], self.r.randrange(4))
        return f'(let {a} {one} (let {b} {two} (if (= (compare {a} {b}) 0) (+ (len {a}) {self.leaf("int", [])}) (- 0 777))))'

    def requires(self, env):
        r = self.r
        if A.ways and r.random() < .3: return f' (requires (or {self.cond(env, 3)} {r.choice(["true", "true", self.leaf("bool", env)])}))'
        return f' (requires {self.expr("bool", env, 1) if r.random() < .1 else "(!= " + self.leaf("int", env) + " 77)"})' if r.random() < .3 else ''

    def module(self, last):
        r, out, names = self.r, [], []
        for _ in range(r.randrange(1, 4)):
            name, cases = self.name('T'), []
            text = f'(data {name}'
            single = r.random() < .5
            for i in range(1 if single else r.randrange(2, 5)):
                c = name if single and r.random() < .5 else self.name('C')
                fs = [(self.name('f'), self.type()) for _ in range(r.randrange(5) if r.random() < .9 else 10)]
                text += f'\n  ({c}' + ''.join(f' ({f} {self.show(y)})' for f, y in fs) + self.requires(fs) + ')'
                cases.append((c, fs))
            out.append(text + ')')
            self.types.append((name, cases, self.file)); names.append(name)
        for _ in range(r.randrange(3)):
            y = r.choice(['int', 'bool', 'seq'] + [('seq', 'bool'), ('seq', 'seq'), ('seq', ('seq', 'seq'))] * A.form)
            held, self.consts = self.consts, []
            v = self.literal(y) if A.form else self.leaf(y, [])
            self.consts = held + [(self.name('K'), y, self.file)]
            names.append(self.consts[-1][0]); out.append(f'(const {names[-1]} {v})')
        for _ in range(r.randrange(1, 4)):
            env, y = [], self.type()
            for _ in range(r.randrange(4) if r.random() < .9 else 11): self.bind(self.type(), env, 'p')
            if A.form and r.random() < .3: self.bind('raw', env, 'p')
            one = [(n, z) for n, z in env if z[0] == 'data']
            part = r.choice(one) if one and r.random() < .5 else None   # changes parts of a parameter, not on every way
            if part: y = part[1]
            head = f'(fn {{}} ({" ".join(f"({n} {self.show(z)})" for n, z in env)}) {self.show(y)}{self.requires(env)} (ensures {f"(or {self.cond(env, 3)} true)" if A.ways and r.random() < .3 else self.promise(env)})\n  '
            body = ''
            if part:
                ways = [self.change(part[0], y, env, 3) for _ in range(3)]
                body = f'(if {self.leaf("bool", env)} {ways[0]} (if {self.leaf("bool", env)} {ways[1]} {ways[2]}))'
            body = self.use(env, env, y, 3, body)
            self.fns.append((self.name('g'), [z for _, z in env], y, self.file)); names.append(self.fns[-1][0])
            out.append(head.format(names[-1]) + body + ')')
        if last and A.form and r.random() < .5:
            x, a = self.name('p'), self.name()
            steps = ''.join(self.opened([(x, 'raw')], 1)[0] + r.choice([' (refuse "no"))\n  ', ' "else")\n  ']) for _ in range(r.randrange(3)))
            out.append(f'(fn main (({x} raw)) seq (ensures true)\n  {steps}(let {a} {self.expr("int", [(x, "raw")], 5)})\n  (push "" (band {a} 255)))')
        elif last: out.append(f'(fn main () int (ensures true)\n  {self.main()})')
        return out, names

    def program(self):
        files = self.r.choice([0, 0, 2, 3])
        if not files: return '\n'.join(self.module(True)[0]) + '\n'
        out = ''
        for i in range(files):
            self.file, self.uses = f'm{i}', set()
            body, names = self.module(i == files - 1)
            out += f'(file m{i})\n' + ''.join(f'(use {u})\n' for u in sorted(self.uses)) + f'(export {" ".join(names)})\n' + '\n'.join(body) + '\n'
        return out


WORDS = 'let loop next if and or not int bool seq raw len at push done check refuse data get with match map opt res set const try use export file files clock store do test par fn'.split()


def reformed(src, r):
    forms = ref.read(form.flatten(src))
    names = sorted({x for f in forms for x in leaves(f) if re.fullmatch(r'[vpiabuof][0-9]+', x)})
    free = WORDS + [x for f in forms for x in f[1:2] if re.fullmatch(r'[gTC][0-9]+', x)]
    new = dict(zip(r.sample(names, min(len(names), r.randrange(6))), r.sample(free, len(free))))

    def go(x):
        if isinstance(x, str): return new.get(x, x)
        x, h = [go(y) for y in x], ref.head(x)
        if h in ('and', 'or') and ref.head(x[2]) == h: x = x[:2] + x[2][1:]
        if h == 'if' and ref.head(x[-1]) == h and r.random() < .7: x = x[:-1] + x[-1][1:]
        k = 2 if h in ('with', 'match') else 1 if re.search(r'(^|\.)[CT][0-9]+$', h) and all(isinstance(y, list) and len(y) == 2 and isinstance(y[0], str) for y in x[1:]) else 0
        return x[:k] + r.sample(x[k:], len(x) - k) if k else x
    out = ''
    for f in forms:
        if f[0] == 'data':   # its fields stay in order: what is written later refers to earlier ones only by name
            f = f[:2] + [[c[0]] + [[new.get(p[0], p[0])] + (p[1:] if p[0] != 'requires' else [go(p[1])]) for p in c[1:]] for c in f[2:]]
        elif f[0] not in ('file', 'use', 'export'): f = f[:2] + ([[[new.get(p[0], p[0]), p[1]] for p in f[2]], f[3]] + [go(y) for y in f[4:]] if f[0] == 'fn' else f[2:])
        out += ref.show(f) + (')' * r.choice([0, 0, 0, 1, 3]) if f[0] != 'file' else '') + '\n'
    return out


def new_forms(x):   # how many check steps, rows written directly, and ifs of several ways a program has
    if isinstance(x, str): return Counter()
    n = Counter({'check steps': ref.head(x) == 'check' and len(x) == 5, 'rows': ref.head(x) == 'seq' and len(x) > 2, 'ifs of several ways': ref.head(x) == 'if' and len(x) > 4, 'constant rows': ref.head(x) == 'const' and ref.head(x[2]) == 'seq' if len(x) > 2 else 0})
    return sum(map(new_forms, x), n)


def leaves(x):
    return [x] if isinstance(x, str) else [z for y in x for z in leaves(y)]


def damaged(src, r):
    words = [m.span() for m in re.finditer(r'"[^"]*"|[()]|[^\s()"]+', src)]
    a, b = r.choice(words)
    c, d = r.choice(words)
    k = r.randrange(4)
    return src[:a] + ('' if k == 0 else src[c:d] if k < 3 else r.choice(['int', 'match', '_', '0', 'Fault', '(None int)', 'get'])) + src[b:]


def one(seed):
    g = Gen(seed)
    src = g.program()
    if A.form: src = reformed(src, g.r)
    if seed % 3 == 0: src = damaged(src, g.r)
    ref.LATE[:] = [time.monotonic() + 20]
    data = g.r.randbytes(g.r.randrange(6))
    want = ref.outcome(src, lambda: data)
    want = f'{want[0]} {want[1]}' if want[0] in ('output', 'refuse') else want[0] + ('\n' + ref.told(want).strip() if want[0] == 'stop' else '')
    made = subprocess.run([A.exe], input=src.encode(), capture_output=True, timeout=60)
    if made.returncode: got = made.stderr.decode()
    else:
        with tempfile.TemporaryDirectory() as tmp:
            exe = tmp + '/p'
            with open(exe, 'wb') as f: f.write(made.stdout)
            os.chmod(exe, 0o755)
            run = subprocess.run([exe], input=data, capture_output=True, timeout=60)
            got = f'output {run.stdout}' if want[:6] == 'output' and not run.returncode else f'refuse {run.stderr}' if want[:6] == 'refuse' and run.returncode == 2 else (run.stdout + run.stderr).decode('utf-8', 'replace').strip() + ('' if run.returncode in (0, 1) else f' exit {run.returncode}')
    if not NEW and got == 'reject' and seed % 3 == 0 and '(res ' in src:   # an edit may have left a res unused
        want = got
    if want.startswith('limit') and time.monotonic() > ref.LATE[0]:   # ref.py needs too long: no answer to compare with
        return 'slow', seed, want, got, src
    if got == 'limit':   # a function or a program too big for the compiler: allowed, but it must stay rare
        return 'limit', seed, want, got, src
    return want.split()[0] + (' undamaged' if want == 'reject' and seed % 3 else '') if want == got else 'mismatch', seed, want, got, src


if __name__ == '__main__':
    total, bad, new = Counter(), [], Counter()
    with ProcessPoolExecutor(3) as pool:
        for r in pool.map(one, range(A.seed * 1000000, A.seed * 1000000 + A.count), chunksize=20):
            total[r[0]] += 1
            if (A.form or A.ways) and r[0] in ('value', 'output', 'refuse', 'stop'): new += new_forms(ref.read(r[4]))
            if r[0] == 'mismatch': bad.append(r)
            if r[0] == 'slow': print(f"slow {r[1]}: ref.py needs more than 20 s, compiled={r[3]!r}")
    print(f'fuzz-data seed={A.seed} count={A.count}: {dict(sorted(total.items()))}' + (f' new forms in those that run: {dict(new)}' if new else ''))
    for _, seed, want, got, src in sorted(bad, key=lambda x: len(x[4]))[:5]:
        print(f'mismatch {seed}: ref={want!r} compiled={got!r}\n{src}')
    sys.exit(bool(bad) or (total['limit'] + total['slow']) * 50 > A.count)
