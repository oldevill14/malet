"""Is every word of compiler/assemble.mlt the instruction that was written? Read back by llvm-objdump, a reader only.

Usage: tests/runtime-words.py ASSEMBLER [SEED]
1. runtime.asm, both variants, each kind of main.  2. every form of the assembler with random and extreme operands.
3. operands just out of range, wrong names and wrong blocks are refused with the number of the line.
"""
import random, re, struct, subprocess, sys, tempfile

exe = sys.argv[1]
rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
ENTRY, TABLE, ALL = 1000, 70000, (1 << 64) - 1


def assemble(text):
    r = subprocess.run([exe], input=text.encode(), capture_output=True)
    return r.returncode, r.stdout.decode(), r.stderr.decode()


def words(out, name, env):
    """The function NAME of the output, worked out as compiler.mlt does."""
    toks = re.findall(r'"[^"]*"|[()]|[^\s()"]+', out[out.index('(fn ' + name + ' '):])
    pos = 0

    def read():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != '(':
            return t
        row = []
        while toks[pos] != ')':
            row.append(read())
        pos += 1
        return row

    def value(e):
        if isinstance(e, str):
            return [int(x, 16) for x in e[1:-1].split()] if e[0] == '"' else env[e] if e in env else int(e)
        if e[0] == 'if':
            return value(e[2] if value(e[1]) else e[3])
        a = [value(x) for x in e[1:]]
        if e[0] == 'emit':
            return a[0] + a[1][:-1] + [a[1][-1] + a[2]]
        return {'far': lambda: (a[1] - a[0]) & 0x3ffffff, 'shl': lambda: a[0] << a[1], 'shr': lambda: a[0] >> a[1],
                'band': lambda: a[0] & a[1]}[e[0]]()
    form = read()
    got = value(form[-1])
    assert form[4][1] == ['=', ['len', 'result'], ['+', ['len', 'out'], str(len(got) - len(env['out']))] if name.startswith(('acts_', 'serves_')) else str(len(got))], form[4]
    return got


def read_back(ws):
    n, at = 4 * len(ws), 184
    b = struct.pack('<8I', 0xfeedfacf, 0x100000c, 0, 1, 1, 152, 0, 0)
    b += struct.pack('<II16sQQQQiiII', 0x19, 152, b'', 0, n, at, n, 7, 7, 1, 0)
    b += struct.pack('<16s16sQQ8I', b'__text', b'__TEXT', 0, n, at, 2, 0, 0, 0x80000400, 0, 0, 0)
    with tempfile.NamedTemporaryFile(suffix='.o') as f:
        f.write(b + struct.pack('<%dI' % len(ws), *ws))
        f.flush()
        o = subprocess.run(['xcrun', 'llvm-objdump', '-dz', '--no-show-raw-insn', f.name], text=True, capture_output=True, check=True).stdout
    lines = [l.split(':', 1)[1] for l in o.splitlines() if re.match(r'\s*[0-9a-f]+:', l)]
    assert len(lines) == len(ws)
    return [tokens(re.sub(r'<.*>', '', l).replace('#', '').replace('\t', ' ')) for l in lines]


def tokens(line):
    return re.findall(r'"[^"]*"|[\[\]!]|[^\s,\[\]!]+', re.sub(r'("[^"]*")|;.*', lambda m: m[1] or '', line))


def plain(t, read=False):
    """One spelling for what the chip does; places become words."""
    op, a = t[0], []
    for x in t[1:]:
        a.append(int(x, 0) if re.fullmatch(r'-?(0x[0-9a-f]+|\d+)', x) else x)
    if read and re.fullmatch(r'b|bl|b\..*|cbn?z|tbn?z|adr', op):
        assert a[-1] % 4 == 0
        a[-1] //= 4
    if op in ('movz', 'movn') or op == 'mov' and isinstance(a[1], int):
        v = a[1] << (a[3] if len(a) > 2 else 0)
        op, a = 'mov', [a[0], (~v if op == 'movn' else v) & ALL]
    if op == 'orr' and a[1] == 'xzr':
        op, a = 'mov', [a[0], a[2] & ALL]
    if op in ('and', 'ands', 'orr', 'tst') and isinstance(a[-1], int):
        a[-1] &= ALL
    if op == 'lsl' and a[2] == 0:
        op = 'lsr'
    if a[-2:] == ['lsl', 0]:
        a = a[:-2]
    if op == 'add' and a[1:] == ['sp', 0]:
        op, a = 'mov', [a[0], 'sp']
    if op in ('tbz', 'tbnz'):
        a[0] = a[0][1:]
    if op == 'ret' and a == ['x30']:
        a = []
    for i in range(len(a) - 1):
        if a[i] == 0 and a[i + 1] == ']':
            a = a[:i] + a[i + 1:]
            break
    return [op] + a


def written(text, checked, env):
    """What each word should be, from the source alone: (line, instruction) or (line, number)."""
    rows, names, start, arms, fits, cut = [], {}, 0, [], [], {}
    for n, line in enumerate(text.split('\n'), 1):
        if line[:1] == ('-' if checked else '+'):
            continue
        t = tokens(line[1:] if line[:1] in ('+', '-') else line)
        if not t or t[0] == 'place':
            continue
        if t[0] == 'only':
            cut[t[1]] = len(rows)
        elif t[0] == 'const':
            names[t[1]] = t[2]
        elif t[0] in ('when', 'otherwise', 'end'):
            if fits:
                arms.append(rows[start:])
                rows = rows[:start]
            start = len(rows)
            if t[0] == 'end':
                rows += arms[fits.index(True)]
                arms, fits = [], []
            else:
                fits.append(t[0] == 'otherwise' or env[t[1]])
        elif len(t) == 1 and t[0].endswith(':'):
            names[t[0][:-1]] = len(rows)
        elif t[0] == 'word':
            rows.append((n, int(t[1], 0)))
        elif t[0] == 'text':
            b = re.sub(rb'\\(..)', lambda m: bytes([int(m[1], 16)]), t[1][1:-1].encode())
            b += bytes(-len(b) % 4)
            rows += [(n, w) for w in struct.unpack('<%dI' % (len(b) // 4), b)]
        else:
            rows.append((n, t))
    out = []
    for n, t in rows[:next((cut[k] for k in ('acts', 'serves') if k in cut and not env[k]), None)]:
        if isinstance(t, int):
            out.append((n, t))
            continue
        if t[-1] == '?takes':
            t = t[:-1] if env['takes'] else ['nop']
        if '?takes' in t:
            t = t[:2] + [t[3] if env['takes'] else t[4]]
        holes = {'?entry': env['entry'], '?table_low': env['table'] & 65535, '?table_high': env['table'] >> 16}
        t = [str(holes.get(x, names.get(x, x))) for x in t if x != '?far']
        out.append((n, plain(t)))
    return out


def compare(text, name):
    rc, out, err = assemble(text)
    assert rc == 0, err
    seen = 0
    for checked in (False, True):
        for takes, acts, is_bool, serves in ((False, False, False, False), (False, False, True, False), (True, False, False, False), (False, True, False, False), (False, True, False, True)):
            env = {'takes': takes, 'acts': acts, 'is_bool': is_bool, 'serves': serves, 'entry': ENTRY, 'table': TABLE}
            got = words(out, 'runtime_checked' if checked else 'runtime_plain', env)
            if acts and '(fn acts_' in out:
                got = words(out, 'acts_checked' if checked else 'acts_plain', {**env, 'out': got})
            if serves and '(fn serves_' in out:
                got = words(out, 'serves_checked' if checked else 'serves_plain', {**env, 'out': got})
            want = written(text, checked, env)
            assert len(got) == len(want), (len(got), len(want))
            for place, (w, back, (line, x)) in enumerate(zip(got, read_back(got), want)):
                assert (w if isinstance(x, int) else plain(back, True)) == x, f'{name} line {line}, word {place} = {w:08x}: want {x}, is {back}'
                seen += 1
    print(f'{name}: {seen} words read back as written')


source = open('compiler/runtime.asm').read()
compare(source, 'runtime.asm')

# The numbers each form may take, written here from the description of the chip: a range (from, to, step) or a list.
IMM16, IMM12, BIT, NINE = (0, 65535, 1), (0, 4095, 1), (0, 63, 1), (-256, 255, 1)
MASKS = [1, 3, 15, 255, 0x7777777777777777, -2, 0x5555555555555555, 0xffffffff, 0x7fffffffffffffff, 0x3ff0, 0xff00ff00ff00ff, 1 << 62]
NUMBERS = {
    'mov x n': [IMM16], 'mov w n': [IMM16], 'movz x n lsl n': [IMM16, [0, 16, 32, 48]], 'movn x n': [IMM16],
    'add x x n': [IMM12], 'add w w n': [IMM12], 'add x sp n': [IMM12], 'add x x x lsl n': [BIT], 'sub x x n': [IMM12],
    'sub w w n': [IMM12], 'sub sp sp n': [IMM12], 'subs w w n': [IMM12], 'cmp x n': [IMM12], 'cmp w n': [IMM12],
    'cmp x x lsr n': [BIT], 'tst x n': [MASKS], 'and w w n': [[1, 255, 0x7fffffff, 0x3ff0, 0x0f0f0f0f, 0x80000001]],
    'ands x x n': [MASKS], 'orr x x n': [MASKS], 'orr x xzr n': [MASKS], 'orr x x x lsl n': [BIT],
    'bfxil x x n n': [[0], (1, 64, 1)], 'lsl x x n': [BIT], 'lsr x x n': [BIT], 'lsr w w n': [(0, 31, 1)],
    'mov x ?takes n n': [IMM16, IMM16], 'movk x ?table_high lsl n': [[16]], 'svc n': [IMM16],
    'tbz x n l': [BIT], 'tbnz w n l': [(0, 31, 1)], 'ldr x [ sp n ]': [(0, 32760, 8)], 'str x [ sp n ]': [(0, 32760, 8)],
    'ldr x [ x x lsl n ]': [[3]], 'ldr x [ x w uxtw n ]': [[3]], 'str x [ x x lsl n ]': [[3]],
    'ldr x [ x ] n': [NINE], 'ldr w [ x ] n': [NINE], 'ldr x [ sp ] n': [NINE], 'ldur x [ x n ]': [NINE],
    'ldur w [ x n ]': [NINE], 'str x [ x ] n': [NINE], 'str x [ sp n ] !': [NINE], 'str w [ x n ] !': [NINE],
    'strh w [ x n ] !': [NINE], 'strb w [ x n ] !': [NINE], 'stur x [ x n ]': [NINE], 'stur w [ x n ]': [NINE],
    'ldrh w [ x n ]': [(0, 8190, 2)], 'ldp x x [ sp n ]': [(-512, 504, 8)], 'ldp x x [ sp ] n': [(-512, 504, 8)],
    'stp x x [ sp n ]': [(-512, 504, 8)], 'stp x x [ sp n ] !': [(-512, 504, 8)], 'ldp w w [ x n ]': [(-256, 252, 4)],
}
forms = [m[1] for m in re.finditer(r'^    "(\S[^"]*) = 0x[0-9a-f]{8} \S+"\)', open('compiler/assemble.mlt').read(), re.M)]
assert len(forms) > 80 and len(set(forms)) == len(forms)


def shown(n):
    return hex(n) if n > 65535 else str(n)


def line_of(form, ns, label='here'):
    regs = rnd.sample([0, 30] + rnd.sample(range(1, 30), 6), 6)
    ns = list(ns)
    return ' '.join(x + str(regs.pop()) if x in ('x', 'w') else shown(ns.pop(0)) if x == 'n' else label if x == 'l' else x for x in form.split())


used = set()
consts = dict(re.findall(r'^const (\w+) (\S+)', source, re.M))
for line in source.split('\n'):
    t = tokens(line.lstrip('+-'))
    if t and t[0] not in ('const', 'place', 'when', 'otherwise', 'end', 'only', 'text', 'word') and not t[0].endswith(':'):
        if t[-1] == '?takes':
            t = t[:-1]
        used.add(' '.join([t[0]] + [x if x in 'sp wzr xzr lsl lsr uxtw lt hi [ ] !'.split() or x[0] == '?' else x[0] if re.fullmatch(r'[xw]\d+', x)
                                    else 'n' if x in consts or re.match(r'-?\d', x) else 'l' for x in t[1:]]))
assert used == set(forms), used ^ set(forms)

rows, bad = ['back:'], []
for form in forms:
    allowed = NUMBERS.get(form, [])
    assert len(allowed) == form.split().count('n'), form
    good = [r if isinstance(r, list) else [r[0], r[1], r[0] + r[2], r[1] - r[2]] for r in allowed]
    for _ in range(12):
        ns = [rnd.choice(g + ([] if isinstance(r, list) else [rnd.randrange(r[0], r[1] + 1, r[2])] * 4)) for g, r in zip(good, allowed)]
        rows.append(line_of(form, ns, rnd.choice(['back', 'ahead'])))
        if _ % 4 == 0 and form not in ('mov x ?takes n n', 'movz x ?table_low', 'movk x ?table_high lsl n', 'bl ?entry', 'bl ?far l'):
            rows.append(rows[-1] + ' ?takes')
    for i, r in enumerate(allowed):
        for v in ([r[0] - r[2], r[1] + r[2]] + ([r[0] + 1] if r[2] > 1 else []) if isinstance(r, tuple) else [0, -1, 5, 0x1234] + [0x100000001] * (form[:3] == 'and' and form[3] == ' ') if 255 in r else [1, 64]):
            bad.append(line_of(form, [v if j == i else g[0] for j, g in enumerate(good)]))
rows += ['ahead:', 'word 0xffffffff', 'text "a\\22;,\\5c\\00b"']
compare('\n'.join(rows), f'{len(forms)} forms')
far = 'text "' + 'x' * (4 * 8190)
compare('low:\n' + far + '"\nword 1\ntbz x1, 3, low\ntbz x1, 33, high\n' + far + '"\nhigh:\nnop', 'the longest tbz but one')
compare('low:\n' + far + 'xxxxxxxx"\ntbz x1, 3, low\ntbz x1, 33, high\n' + far + '"\nhigh:\nnop', 'the longest tbz')
bad += ['tbz x1, 3, up_far', 'mov x31, 1', 'mov x01, 1', 'mov x1', 'mov x1, 1, 2', 'mov x1, nowhere', 'add x1, x2, "a"', 'word 0x100000000', 'word -1', 'text "a\\0g"',
        'text "a', 'frobnicate x1', 'here:', 'const here 5', 'const N', 'const N x', 'place X here 7', 'place X nowhere 0', 'when it_rains', 'otherwise', 'end',
        'str x1, [x2, x3, lsl 2]', 'mov x1, 99999999999999999999', 'mov x1, 0xffffffffffffffffff', 'mov x1, ?takes 1 2 ?takes', 'mov x1, ?what', '?takes', '[']
for line in bad:
    text = 'here:\nword 1\n' + line + '\n' + far + 'xxxxxxxxxxxx"\nup_far:\nnop\n'
    rc, out, err = assemble(text)
    assert rc == 2 and out == '' and err.startswith('line 3: '), (line, rc, out[:80], err)
for text, line in (('when takes\nnop\notherwise\nnop\nnop\nend\n', 6), ('when takes\nnop\n', 3), ('when takes\nbl ?entry\nnop\nend\n', 3),
                   ('when takes\nnop\notherwise\nnop\nwhen is_bool\nnop\nend', 5), ('+ nop 1', 1), ('nop\n- nop 1', 2),
                   ('nop\nonly takes', 2), ('nop\nonly acts\nnop\nonly acts', 4), ('nop\nonly acts\nbl ?entry', 3), ('when acts\nnop\nonly acts', 3)):
    rc, out, err = assemble(text)
    assert rc == 2 and err.startswith(f'line {line}: '), (text, rc, err)
print(f'{len(bad) + 10} wrong lines refused with their number')
