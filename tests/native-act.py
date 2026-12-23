"""Programs whose main has files, store, clock, random, net or term (docs/03-core-spec.md, 12.1-12.4 and 12.8), as executables.

Usage: tests/native-act.py COMPILER [checking] [PART ...]     COMPILER: a compiled compiler/compiler.mlt; checking: its checking variant
Each program runs under ref.py and as an executable in two equal folders. Exit code, stdout, stderr (after a stop its first
three lines, without the calls that led there) and what is in the folders must agree, and the codes must be those written here from the spec. The journals (--log and
store) must agree in every byte but the time and the checksum over it; those are checked by themselves.
"""
import ctypes, os, pty, random, select, re, resource, shutil, signal, socket, stat, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMPILER, PARTS = os.path.abspath(sys.argv[1]), [a for a in sys.argv[2:] if a != 'checking']
CHECKING = 'checking' in sys.argv   # such programs never use storage again, so theirs grows
REF = os.path.join(HOME, 'core', 'ref.py')
TMP = os.path.realpath(tempfile.mkdtemp())
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
sys.path[:0] = [os.path.join(HOME, 'core'), os.path.join(HOME, 'tests')]
import far, real
BEGAN = real.now()
bad, count, lock = [], 0, threading.Lock()


def check(ok, name, *why):
    global count
    with lock:
        count += 1
        if not ok:
            bad.append(name)
            print('FAIL', name, *(repr(w)[:600] for w in why), flush=True)


def run(cmd, **more):
    r = subprocess.run(cmd, **{'stdin': subprocess.DEVNULL, 'timeout': 300, **more}, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return r.returncode, r.stdout, r.stderr


def compiled(name, text):
    """The program as a file and as an executable. An actor of main may not be empty, so the texts it brings start with x."""
    src, exe = os.path.join(TMP, name + '.mlt'), os.path.join(TMP, name)
    data = text if isinstance(text, bytes) else (SHARED + text).encode()
    open(src, 'wb').write(data)
    rc, out, err = run([COMPILER], stdin=None, input=data)
    assert rc == 0, (name, err[:200], run([sys.executable, REF, src])[1].decode())
    open(exe, 'wb').write(out)
    os.chmod(exe, 0o755)
    return src, exe


SHARED = '''(fn rest ((who actor)) seq (ensures true) (let s (get who name) (loop i 1 (- (len s) 1) ((o "")) (next (push o (at s i))))))
(fn told ((f Fault)) (res int) (ensures true) (Err int (Fault (code 100) (what (loop i 0 (- (len (get f what)) 1) ((o (push (push "E" (+ 48 (get f code))) 32))) (next (push o (at (get f what) i))))))))
(fn say ((s seq)) (res int) (ensures true) (Err int (Fault (code 100) (what (push s 46)))))
(fn number ((n int)) seq (ensures true) (loop k 0 9 ((o "") (d 1000000000)) (next (push o (+ 48 (% (/ n d) 10))) (if (= d 1) 1 (/ d 10)))))
'''
READ = '''(fn main ((disk files) (p actor)) (res int) (ensures true)
  (match (do disk read (rest p)) ((Ok r) (check s r true (say s) (say "?"))) ((Err f) (told f))))'''
LIST = '''(fn main ((disk files) (p actor)) (res int) (ensures true)
  (match (do disk list (rest p))
    ((Ok all) (say (loop i 0 (- (len all) 1) ((o (number (len all)))) (next (let name (at all i) (loop j 0 (- (len name) 1) ((q (push o 124))) (next (push q (at name j))))))))) ((Err f) (told f))))'''
CHANGE = '''(fn main ((disk files) (p actor) (d actor)) (res int) (ensures true)
  (match (do disk VERB p (rest p) (rest d)) ((Ok n) (say (number n))) ((Err f) (told f))))'''
NARROW = '''(const INNER "in/")
(fn all ((disk files) (who actor) (p seq)) (res int) (ensures true)
  (try a (do disk list "")
    (try made (do disk create who p "made")
      (try b (do (narrow disk "x/y/") read p)
        (check s b true (say (loop i 0 (- (len a) 1) ((o s)) (next (loop j 0 (- (len (at a i)) 1) ((q o)) (next (push q (at (at a i) j))))))) (say "?"))))))
(fn main ((disk files) (p actor)) (res int) (ensures true)
  (match (all (narrow (narrow disk INNER) "deep/") p (rest p)) ((Ok n) (Ok n)) ((Err f) (told f))))'''


def tree(box):
    """The folder for the ordinary and hostile paths, and what lies beside it."""
    os.makedirs(box + '/in/deep/x/y')
    out = os.path.dirname(box) + '/outside'
    os.mkdir(out)
    for name, data in {'a.txt': b'hello\n', 'empty': b'', 'all': bytes(range(256)) * 3, 'in/b.txt': b'b', 'Case.txt': b'case', 'ไทย.txt': 'สวัสดี'.encode(),
                       '65535': b'q' * 65535, '65536': b'r' * 65536, '65537': b's' * 65537, 'big': bytes(i * 7 % 251 for i in range(200001)),
                       'in/deep/x/y/k': b'kk', 'n' * 255: b'long', '-dash': b'd', 'a b': b'space', 'wide': b'w' * 9}.items():
        open(f'{box}/{name}', 'wb').write(data)
    open(out + '/secret', 'w').write('SECRET')
    os.mkdir(box + '/ไทย')
    os.mkdir(box + '/void')
    for name, to in {'to_file': 'a.txt', 'to_folder': 'in', 'to_out': '../outside/secret', 'to_outside': '../outside', 'to_nothing': 'nowhere', 'in/up': '..'}.items():
        os.symlink(to, f'{box}/{name}')
    os.mkfifo(box + '/pipe')
    short = f'{TMP}/s{threading.get_ident()}'   # a socket takes only a short path
    s = socket.socket(socket.AF_UNIX)
    s.bind(short)
    s.close()
    os.rename(short, box + '/sock')
    os.mkdir(box + '/closed')
    os.mkdir(box + '/names')   # may be listed, not entered
    open(box + '/names/in', 'w').write('1')
    os.mkdir(box + '/enter')   # may be entered, not listed
    open(box + '/enter/in', 'w').write('1')
    os.mkdir(box + '/fixed')   # may not be changed
    open(box + '/fixed/in', 'w').write('1')
    open(box + '/hidden', 'w').write('1')
    os.chmod(box + '/a.txt', 0o640)
    for name, mode in {'wide': 0o777, 'hidden': 0, 'closed': 0, 'names': 0o444, 'enter': 0o111, 'fixed': 0o555}.items():
        os.chmod(f'{box}/{name}', mode)


def untimed(data):
    """The bytes of a sound journal without its times and the checksums over them; other bytes as they are."""
    try:
        entries, end = real.entries_of(data)
    except real.Damaged:
        return data
    data, pos = bytearray(data), 8
    times = iter(e[2] for e in entries)
    while pos < end:
        at, pos = pos + 12, pos + 20 + int.from_bytes(data[pos:pos + 8], 'little')
        while at < pos - 8:
            size, t = int.from_bytes(data[at:at + 8], 'little'), next(times)
            if t != 1000:   # the time in the journals that are written here
                assert BEGAN <= t <= real.now(), t
                data[at + 16:at + 24], data[at + size - 4:at + size] = b'the time', b'crc!'
            at += size
    return bytes(data)


def seen(folder):
    """Every name below the folder with its kind, mode and content or target."""
    got = {}
    for at, folders, files in os.walk(folder):
        for name in folders + files:
            p = os.path.join(at, name)
            st = os.lstat(p)
            if stat.S_ISDIR(st.st_mode) and os.geteuid():
                os.chmod(p, 0o700)   # to look inside; the mode was read before
            if stat.S_ISREG(st.st_mode):
                os.chmod(p, 0o600)
            got[os.path.relpath(p, folder)] = (oct(st.st_mode), os.readlink(p).replace(folder, '@') if stat.S_ISLNK(st.st_mode) else untimed(open(p, 'rb').read()) if stat.S_ISREG(st.st_mode) else '')
    return got


def set_around(prog, ref, own):
    """Section 11: when a set and an at in its new value ask the same bound of the same row, an executable may name the set."""
    a, b = (re.fullmatch(rb'stop\nwhat: index-outside\nwhere: (\d+):(\d+)( .*)', e) for e in (ref, own))
    if not a or not b or a[3] != b[3]:
        return False
    text = open(prog[0], encoding='utf-8').read()
    inner, outer = (sum(len(x) for x in text.splitlines(True)[:int(m[1]) - 1]) + int(m[2]) - 1 for m in (a, b))
    depth, quoted = 0, False
    for end in range(outer, len(text)):
        quoted ^= text[end] == '"'
        depth += 0 if quoted else (text[end] == '(') - (text[end] == ')')
        if depth == 0:
            break
    return text.startswith('(set ', outer) and text.startswith('(at ', inner) and outer < inner < end


def both(name, prog, args, make=tree, want=None, log_args=('--log', '@/../log'), plain=False, shut='', set_may=False, **more):
    """Run it twice, in equal folders; @ in an argument is the folder, unless plain. want: the exit code and what stderr starts with. shut: the descriptors closed from the start."""
    top = tempfile.mkdtemp(dir=TMP)
    res = []
    for kind in ('ref', 'exe'):
        d = os.path.join(top, kind)
        os.mkdir(d)
        make(d + '/box')
        grants = [x for a in args for x in ('--grant', a if plain else a.replace('@', d + '/box') if isinstance(a, str) else a.replace(b'@', (d + '/box').encode()))]
        log = [a.replace('@', d + '/box') for a in log_args]
        cmd = [sys.executable, REF, *grants, *log, prog[0]] if kind == 'ref' else [prog[1], *grants, *log]
        rc, out, err = run(['sh', '-c', 'exec "$@" ' + ' '.join(f'{x}>&-' for x in shut), 'sh', *cmd] if shut else cmd, **more)
        if rc == 1:
            err = re.sub(b', called from .*', b'', b'\n'.join(err.split(b'\n')[:3]))
        res.append((rc, out, err.replace(d.encode(), b'@'), seen(d)))
    if set_may and res[0][2] != res[1][2] and set_around(prog, res[0][2], res[1][2]):
        print(f'  {name}: the place is the set around the at')
        res[1] = (*res[1][:2], res[0][2], res[1][3])
    check(res[0] == res[1], name, *[(a, b) for a, b in zip(*res) if a != b])
    if want is not None:
        check(res[0][0] == want[0] and res[0][2].startswith(want[1]), name + ' (what the spec says)', want, res[0][:3])
    shutil.rmtree(top, ignore_errors=True)


pool = ThreadPoolExecutor(3)


def every(jobs):
    for f in [pool.submit(both, *j[:4], **(j[4] if len(j) > 4 else {})) if len(j) > 3 else pool.submit(both, *j) for j in jobs]:
        f.result()


E1, E2, E3 = (2, b'E1 not found'), (2, b'E2 already there'), (2, b'E3 not allowed')
WRONG = [b'', b'.', b'..', b'../outside/secret', b'in/../a.txt', b'in/..', b'./a.txt', b'/a.txt', b'a.txt/', b'in//b.txt', b'/', b'a\\b', b'a:b', b'a\nb', b'\x7f', b'\x1f',
         b'\xff', b'a\xc3', b'\xc0\xaf', b'\xed\xa0\x80', b'\xf4\x90\x80\x80', b'\xe0\x80\xaf', b'\x80', b'in/\xe0\xb8', b'\xf5\x80\x80\x80', b'\xc3/a']
LONG = [b'n' * 256, b'in/' + b'n' * 256, b'n' * 3000, b'in/' + b'n' * 256 + b'/x', b'nowhere/' + b'n' * 300, 'ก'.encode() * 256]


def paths():
    read, lst = compiled('read', READ), compiled('list', LIST)
    make, repl = compiled('create', CHANGE.replace('VERB', 'create')), compiled('replace', CHANGE.replace('VERB', 'replace'))
    jobs = []

    def add(kind, prog, path, want, *more):
        jobs.append((f'{kind} {path[:40]!r}', prog, ['disk=@', b'p=x' + path, *more], tree, {'want': want}))
    for p in WRONG + LONG:
        for kind, prog, more in (('read', read, ()), ('list', lst, ()), ('create', make, (b'd=xnew',)), ('replace', repl, (b'd=xnew',))):
            if kind != 'list' or p:
                add(kind, prog, p, E3, *more)
    good = {b'a.txt': b'hello\n.', b'empty': b'.', b'all': bytes(range(256)) * 3 + b'.', b'in/b.txt': b'b.', 'ไทย.txt'.encode(): 'สวัสดี.'.encode(), b'-dash': b'd.',
            b'a b': b'space.', b'n' * 255: b'long.', b'in/deep/x/y/k': b'kk.', b'65535': b'q' * 65535 + b'.', b'65536': b'r' * 65536 + b'.', b'65537': b's' * 65537 + b'.',
            b'big': bytes(i * 7 % 251 for i in range(200001)) + b'.', b'fixed/in': b'1.'}
    nothing = [b'nowhere', b'nowhere/x', b'in', b'void', b'a.txt/x', b'case.txt', b'CASE.TXT', b'IN/b.txt', b'in/B.txt', b'n' * 254, b'names/none', 'ไทย'.encode(), b'...', b'%2e%2e', b'..a']
    closed = [b'to_file', b'to_folder', b'to_folder/b.txt', b'to_out', b'to_outside/secret', b'to_nothing', b'in/up/a.txt', b'in/up', b'pipe', b'sock', b'hidden', b'closed/x', b'names/in', b'enter/in']
    for p, data in good.items():
        add('read', read, p, (2, data))
        if p not in (b'fixed/in', ):
            add('replace', repl, p, (2, b'0000000003.'), b'd=xnew')
        add('create', make, p, E2, b'd=xnew')
    add('replace', repl, b'fixed/in', E3, b'd=xnew')
    add('replace', repl, b'wide', (2, b'0000000003.'), b'd=xnew')
    for p in nothing:
        add('read', read, p, E1)
        add('replace', repl, p, E1, b'd=xnew')
    for p in closed:
        add('read', read, p, E3)
        add('list', lst, p, E3 if p not in (b'hidden', b'pipe', b'sock') else E1)
        if p != b'hidden':
            add('replace', repl, p, E3, b'd=xnew')
        add('create', make, p, E2 if p in (b'pipe', b'sock', b'hidden') else E3, b'd=xnew')
    # hidden: only its folder is needed for a new file in its place
    add('replace', repl, b'hidden', (2, b'0000000003.'), b'd=xnew')
    for p, want in {b'new': 3, b'in/new': 3, b'x/y/z/new': 3, 'ใหม่/ไฟล์'.encode(): 3, b'void/new': 3, b'...': 3, b'.new-': 3, b'm' * 255: 3}.items():
        add('create', make, p, (2, b'%010d.' % want), b'd=xnew')
    for d in (b'', b'\xff\xfe\x01', b'z' * 65536, b'z' * 65537, b'z' * 150000):
        add('create', make, b'made', (2, b'%010d.' % len(d)), b'd=x' + d)
        add('replace', repl, b'big', (2, b'%010d.' % len(d)), b'd=x' + d)
    for p, want in {b'in': E2, b'void': E2, b'a.txt/x': E2, b'a.txt/x/y': E2, b'case.txt': E2, b'IN': E2, b'fixed/new': E3, b'names/x': E3, b'in/b.txt/q': E2}.items():
        add('create', make, p, want, b'd=xnew')
    add('list', lst, b'', (2, b'000000002'))
    for p, want in {b'in': b'0000000002|b.txt|deep/.', b'void': b'0000000000.', 'ไทย'.encode(): b'0000000000.', b'in/deep/x': b'0000000001|y/.', b'fixed': b'0000000001|in.'}.items():
        add('list', lst, p, (2, want))
    for p in (b'nowhere', b'a.txt', b'in/b.txt/x', b'IN', b'void/x'):
        add('list', lst, p, E1)
    narrow = compiled('narrow', NARROW)
    add('narrow', narrow, b'x/y/q', (2, b'E1'))   # list and create below in/deep/, read below in/deep/x/y/
    add('narrow', narrow, b'../b', E3)

    def plain(box):
        tree(box)
        os.makedirs(box + '/in/deep/x/y/x/y')
        open(box + '/in/deep/x/y/new', 'w').write('found ')
    jobs.append(('narrow finds', narrow, ['disk=@', 'p=xnew'], plain, {'want': (2, b'E\x94 found x/.')}))

    def no_root(box):
        tree(box)
        shutil.rmtree(box + '/in/deep')
    jobs.append(('narrow to nothing', narrow, ['disk=@', 'p=xnew'], no_root, {'want': E1}))

    def many(box):
        os.mkdir(box)
        for i in range(3000):
            open(f'{box}/{i * 7919 % 3001}-{"y" * (i % 90)}', 'w').close()
    jobs.append(('list 3000', lst, ['disk=@', 'p=x'], many, {'want': (2, b'0000003000|0-')}))
    jobs.append(('read in 3000', read, ['disk=@', 'p=x7919-none'], many, {'want': E1}))
    every(jobs)


BOTH = '''(note "ก่อน main มีหมายเหตุ")
(fn main ((t clock) (disk files) (r random) (who actor)) (res int) (ensures true) (Ok (do t now)))'''


def grants():
    prog = compiled('four', BOTH)
    ok = ['t=clock', 'disk=@', 'r=random', 'who=mali']
    LIMIT = b'limit\nwhat: grant-'
    cases = [(ok, (0, b'')), (ok[::-1], (0, b'')), (ok[:3] + ['who=\u0e01=b'], (0, b''))]
    cases += [(ok[:i] + ok[i + 1:], (3, LIMIT + b'missing')) for i in range(4)] + [(ok[:1], (3, LIMIT + b'missing'))]
    cases += [(ok + [x], (3, LIMIT + b'unknown')) for x in ('q=1', '=', '', 'T=clock', 't ', 'disk2=@', 'main=x')] + [(['q=1'], (3, LIMIT + b'unknown'))]
    cases += [(ok + [x], (3, LIMIT + b'bad')) for x in ok] + [(ok[:3] + ['who=mali', 'who=mali', 't=clock'], (3, LIMIT + b'bad'))]
    for i, wrong in ((0, ('t', 't=', 't=Clock', 't=clock ', 't=random')), (2, ('r=clock', 'r=')), (3, ('who=', 'who')),
                     (1, ('disk', 'disk=', 'disk=@/a.txt', 'disk=@/nowhere', 'disk=@/to_file', 'disk=@/to_nothing', 'disk=@/closed'))):
        cases += [(ok[:i] + [x] + ok[i + 1:], (3, LIMIT + b'bad')) for x in wrong]
    cases += [(ok[:1] + ['disk=@/to_folder'] + ok[2:], (0, b'')), (['t=x', 'disk=x'], (3, LIMIT + b'missing')), (['t=x', 'z=1'], (3, LIMIT + b'unknown'))]
    every([(f'grants {a}', prog, a, tree, {'want': w}) for a, w in cases])
    # one word instead of two; --log and other options; nothing at all
    rc, out, err = run([prog[1], '--grant=t=clock', '--grant=disk=' + HOME, '--grant', 'r=random', '--grant=who=x', '--log=' + TMP + '/four.log'])
    check((rc, out, err) == (0, b'', b''), '--grant=NAME=VALUE', rc, err)
    for args in (['--grant'], ['x'], ['--tick', '5'], ['--grant', '--grant']):
        rc, out, err = run([prog[1], *args])
        check((rc, out, err[:6]) == (2, b'', b'usage:'), f'usage {args}', rc, out, err)
    rc, out, err = run([prog[1]])
    check((rc, out, err.split(b'\n')[1]) == (3, b'', b'what: grant-missing'), 'no grants', rc, out, err)
    # where main stands: in lines that end with CR LF or CR, and in a program of several files
    text = '(fn main ((t clock)) (res int) (ensures true) (Ok (do t now)))'
    for name, src in {'crlf': f'(note "ก")\r\n\r\n (note "กข") {text}\r\n', 'cr': f'\r\r\n\n\r{text}', 'one': text,
                      'files': f'(file a/b)\n(export f)\n(fn f ((t clock)) int (ensures true) (do t now))\n(file top)\n(use a/b)\n\n  (fn main ((t clock)) (res int) (ensures true) (Ok (b.f t)))\n'}.items():
        p = compiled('where_' + name, src.encode())
        every([(f'where {name}', p, ['t=x'], os.mkdir, {'want': (3, LIMIT + b'bad\nwhere: main at ')}), (f'run {name}', p, ['t=clock'], os.mkdir, {'want': (0, b'')})])


def ends():
    """Ok, Err, stop, limit; names that look like those of the compiler; what is no action of this kind."""
    def go(name, text, args, want, make=os.mkdir):
        every([(name, compiled(name, text), args, make, {'want': want})])
    go('only_actor', '(fn main ((who actor)) (res int) (ensures true) (say (get who name)))', ['who=\u0e01'], (2, 'ก.'.encode()))
    go('empty_what', '(fn main ((who actor)) (res int) (ensures true) (Err int (Fault (code 7) (what ""))))', ['who=x'], (2, b''))
    go('wide_what', '(fn main ((who actor)) (res int) (ensures true) (Err int (Fault (code 7) (what (push "ab" 256)))))', ['who=x'], (1, b'stop'))
    go('stop_after', '(fn main ((d files) (who actor)) (res int) (ensures true) (try n (do d create who "kept" "yes") (Ok (/ n (- n 3)))))', ['d=@', 'who=x'], (1, b'stop'))
    go('ensures', '(fn main ((t clock)) (res int) (ensures (match result ((Ok n) (< n 0)) ((Err _) true))) (Ok (do t now)))', ['t=clock'], (1, b'stop'))
    go('requires', '(fn main ((who actor)) (res int) (requires (= (len (get who name)) 2)) (ensures true) (Ok 1))', ['who=x'], (1, b'stop'))
    for verb, args in {'read': '(push "a" 256)', 'list': '(push "a" -1)', 'create': 'w (push "a" 256) ""', 'replace': 'w ".." (push "" 256)'}.items():
        go('bytes_' + verb, f'(fn main ((d files) (w actor)) (res int) (ensures true) (match (do d {verb} {args}) ((Ok _) (Ok 1)) ((Err f) (told f))))', ['d=@', 'w=x'], (1, b'stop'))
    go('same_names', '''(fn read ((name seq) (code int)) int (ensures true) (+ (len name) code))
(fn create ((now int)) int (ensures true) now)
(fn start ((byte clock) (list files)) (res int) (ensures true) (let bytes (do byte now) (match (do list read "f") ((Ok raw_) (check s raw_ true (say s) (say "?"))) ((Err fault) (Ok (read "x" bytes))))))
(fn main ((now clock) (full files)) (res int) (ensures true) (start now (narrow full "in/")))''', ['now=clock', 'full=@'], (0, b''))
    go('in_map', '''(fn main ((d files) (w actor)) (res int) (ensures true)
  (let m (loop i 0 40 ((m (empty (map seq (res raw))))) (next (mput m (number i) (do d read (number i)))))
    (try n (do d create w "0000000003" "x") (try all (do d list "") (Ok (+ (len m) (+ n (len all))))))))''', ['d=@', 'w=x'], (0, b''))
    # a function that main cannot call may take what no executable has
    go('unused_store', '''(fn put ((s store) (w actor)) (res int) (ensures true) (do s append w "a" "b"))
(fn has ((d files)) bool (ensures true) (match (do d read "a") ((Ok _) true) ((Err _) false)))
(fn main ((r random)) (res int) (ensures true) (Ok (len (do r bytes 3))))''', ['r=random'], (0, b''))
    for name, params in {'gate': '(g gate)', 'gate_too': '(s store) (g gate)', 'gate_net': '(n net) (g gate)'}.items():
        rc, out, err = run([COMPILER], stdin=None, input=f'(fn main ({params}) (res int) (ensures true) (Ok 1))'.encode())
        check((rc, out, err) == (2, b'', b'limit'), f'{name} is a limit of the compiler', rc, out[:9], err)
    # stdin stays as it is
    exe = compiled('stdin', READ)[1]
    os.mkdir(TMP + '/given.d')
    with open(TMP + '/given.d/given', 'w+b') as f:
        f.write(b'data')
        f.seek(0)
        rc, _, err = run([exe, '--grant', 'disk=' + TMP + '/given.d', '--grant', 'p=xgiven', '--log', TMP + '/sl'], stdin=f)
        check((rc, err, os.lseek(f.fileno(), 0, os.SEEK_CUR)) == (2, b'data.', 0), 'stdin is not read', rc, err)
    # nobody reads the message: the exit code stays
    r, w = os.pipe()
    os.close(r)
    rc = subprocess.run([exe, '--grant', 'disk=' + TMP + '/given.d', '--grant', 'p=xgiven', '--log', TMP + '/sl'], stdin=subprocess.DEVNULL, stdout=w, stderr=w).returncode
    os.close(w)
    check(rc == 2, 'lost message', rc)
    # above the limit of a round: ref.py counts 2^27 bytes
    big = os.path.join(TMP, 'huge')
    os.mkdir(big)
    with open(big + '/f', 'wb') as f:
        f.truncate(2 ** 27 + 1)
    for cmd in ([sys.executable, REF, '--grant', 'disk=' + big, '--grant', 'p=xf', '--log', TMP + '/hl', TMP + '/stdin.mlt'], [exe, '--grant', 'disk=' + big, '--grant', 'p=xf', '--log', TMP + '/hl']):
        rc, out, err = run(cmd)
        check((rc, out, err.split(b'\n')[0]) == (3, b'', b'limit'), 'a file above the limit', rc, err[:80])

    # a relative name of a journal means the folder the program is in, also when that folder may not be listed
    prog = compiled('relative', '(fn main ((db store) (w actor)) (res int) (ensures true) (do db append w "a" "b"))')
    for n, cmd in enumerate(([sys.executable, REF], [prog[1]])):
        here = os.path.join(TMP, f'here{n}')
        os.makedirs(here + '/in')
        os.chmod(here, 0o333)
        rc, _, err = run([*cmd, '--grant', 'db=in/j', '--grant', 'w=x', *([prog[0]] if n == 0 else [])], cwd=here)
        os.chmod(here, 0o755)
        check((rc, sorted(os.listdir(here + '/in'))) == (0, ['j', 'j.lock']), 'relative name in a folder that may not be listed', n, rc, err)
    both('par between actions', compiled('parts', '''(fn work ((i int)) int (requires (>= i 0)) (ensures true) (loop k 1 20000 ((x i)) (next (% (+ (* x 31) k) 1000003))))
(fn main ((db store) (d files) (w actor)) (res int) (ensures true)
  (try a (do db append w "run" "start")
    (let parts (par i 0 63 (work i))
      (let sum (loop i 0 63 ((s 0)) (next (+ s (at parts i))))
        (try b (do d create w "sum" (number sum))
          (try c (do db append w "run" (number sum)) (say (number (+ sum (do db size))))))))))'''), ['db=@/../db', 'd=@', 'w=x'], want=(2, b''))


def ordered(r):
    """A program that changes one place of a row, a field or a map, and acts, loops or fails while it makes the new value. The index is often bad."""
    n = [0]

    def new():
        n[0] += 1
        return n[0]

    def act():
        new()
        return r.choice([f'(did disk by "f{n[0]}")', f'(kept db by "e{n[0]}")', f'(match (do disk create by "f{n[0]}" "y") ((Ok _) true) ((Err _) false))',
                         f'(= (match (do db append by "t" "e{n[0]}") ((Ok k) k) ((Err _) 0)) {r.randrange(4)})'])

    def cond(d):
        k = r.randrange(7 if d else 3)
        if k < 2: return act()
        if k == 2: return r.choice(['(= i 1)', '(> (len rs) 1)', 'true', '(= (at (at rs j) 0) 97)', '(= (/ 6 (- i 1)) 2)'])
        if k == 3: return f'(if {cond(d - 1)} {cond(d - 1)} {cond(d - 1)})'
        if k == 6:
            b = f'b{new()}'
            return f'(let {b} {cond(d - 1)} (not {b}))'
        return f'({r.choice(["and", "or"])} {cond(d - 1)} {cond(d - 1)})'

    def value(old, d):   # the new row for the place that holds old
        k = r.randrange(9 if d else 3)
        if k == 0: return r.choice(['""', '"new"', '(at rs j)'])
        if k <= 2: return f'(push {old} {r.choice(["1", "i", "(len rs)"])})'
        if k == 3: return f'(set {old} {r.choice(["0", "1", "i", "9"])} (if {cond(1)} 65 (at {old} {r.choice("01")})))'
        if k == 4:
            x = new()
            return f'(loop k{x} 0 1 ((o{x} {old})) (next (if {cond(1)} (push o{x} k{x}) o{x})))'
        if k == 5:
            w = f'w{new()}'
            return f'(let {w} {old} (if {cond(1)} (push {w} 2) {w}))'
        return f'(if {cond(2)} {value(old, d - 1)} {value(old, d - 1)})'
    kind = r.randrange(5)
    if kind < 3: body = f'(let q (set rs i {value("(at rs i)", 2)}) (+ (len q) (len (at q 0))))'
    elif kind == 3: body = f'(let q (with (Box (all rs) (one "zz")) (one (if {cond(1)} "a" "b")) (all (set rs i {value("(at rs i)", 2)}))) (+ (len (get q all)) (len (get q one))))'
    else: body = f'(let q (mput (mput (empty (map int seq)) 1 "m") (/ 4 (- i 1)) {value("(at rs i)", 2)}) (+ (len q) (mkey q 0)))'
    return f"""(data Box (Box (all (seq seq)) (one seq)))
(fn did ((disk files) (by actor) (n seq)) bool (ensures true) (match (do disk create by n "x") ((Ok _) true) ((Err _) false)))
(fn kept ((db store) (by actor) (n seq)) bool (ensures true) (match (do db append by "t" n) ((Ok _) true) ((Err _) false)))
(fn main ((disk files) (db store) (by actor)) (res int) (ensures true)
  (let i (len "{"x" * r.choice([0, 1, 1, 2, 5])}") (let j (len "{"x" * r.choice([0, 0, 1, 7])}")
    (let rs (loop k 1 {r.randrange(1, 4)} ((all (empty (seq seq)))) (next (push all "ab")))
      (match (do db append by "t" "first") ((Ok _) (Ok {body})) ((Err f) (Err int f)))))))
"""


def order():
    """What a program did before it stopped is there: no stop comes before an action that stands in front of it."""
    r = random.Random(30)

    def one(k, text):
        both(f'order{k}', compiled(f'order{k}', text), ['disk=@', 'db=@/../db', 'by=m'], os.mkdir, set_may=True)
    for f in [pool.submit(one, k, ordered(r)) for k in range(300)]:
        f.result()


def values():
    """clock and random: two runs never agree, so only range, length and spread are looked at."""
    now = compiled('now', '(fn main ((t clock)) (res int) (ensures true) (let a (do t now) (let b (do t now) (if (< b a) (say "back") (say (number (/ a 1000)))))))')
    ms = compiled('ms', '(fn main ((t clock)) (res int) (ensures true) (say (number (% (do t now) 1000))))')
    for exe in (0, 1):
        def cmd(prog, *grants):
            g = [x for a in grants for x in ('--grant', a)]
            return [prog[1], *g] if exe else [sys.executable, REF, *g, prog[0]]
        before = int(time.time())
        rc, _, err = run(cmd(now, 't=clock'))
        check(rc == 2 and before <= int(err[:-1]) <= time.time(), 'clock', before, err)
        if exe:
            some = {run(cmd(ms, 't=clock'))[2] for _ in range(20)}
            check(len(some) > 5 and all(int(x[:-1]) < 1000 for x in some), 'milliseconds', some)
        got = {}
        for n in (-5, 0, 1, 255, 256, 257, 5000):
            p = got.setdefault(n, compiled(f'random{n}'.replace('-', 'm'), f'(fn main ((r random)) (res int) (ensures true) (say (do r bytes {n})))'))
            a, b = run(cmd(p, 'r=random')), run(cmd(p, 'r=random'))
            check(a[0] == b[0] == 2 and len(a[2]) == len(b[2]) == max(n, 0) + 1 and (n < 9 or a != b), f'random {n}', a[0], len(a[2]))
        check(len(set(a[2])) > 240 and len({a[2][i:i + 256] for i in range(0, 4864, 256)}) == 19, 'random has all values, and no part twice')


def steps():
    """check as a step and rows written directly, in programs whose words are read again behind the helpers of the actions."""
    p = compiled('steps', '''(const TABLE (seq (seq seq) (seq seq "a.txt" "in/b.txt") (seq seq) (seq seq "in")))
(const FAR (seq int -5 9223372036854775807 4294967296 7))
(fn opened ((r raw) (n int)) seq (ensures true)
  (check s r (> (len s) n) (seq int 83 (+ 48 n))) (check t r (< (len t) 99) "L") (push t 47))
(fn last ((r raw)) seq (ensures true)
  (loop i 0 (- (len FAR) 1) ((o "")) (check s r (< (len s) i) (seq int (+ 48 i) (at FAR 3))) (next (push o (+ 65 i)))))
(fn main ((disk files) (p actor)) (res int) (ensures true)
  (try r (do disk read (rest p)))
  (let from (loop i 0 (- (len TABLE) 1) ((n (at FAR 0))) (next (+ n (len (at TABLE i))))))
  (check s r (!= (len s) (+ from 1)) (say "one"))
  (try all (do disk list (at (at TABLE 2) 0)))
  (say (loop i 0 3 ((o (last r))) (next (loop j 0 (- (len (opened r i)) 1) ((q o)) (next (push q (at (opened r i) j))))))))''')
    every([(f'steps {x}', p, ['disk=@', f'p=x{x}']) for x in ('a.txt', 'in/b.txt', 'none')])


def loops():
    """Many actions in one run: 40 open files allowed, storage flat, and a folder that turns into a link in between."""
    box = os.path.join(TMP, 'loops')
    tree(box + '/box')
    for i in range(100):
        open(f'{box}/box/void/{i}', 'wb').write(b'%04d' % i * 5000)
    exe = compiled('churn', '''(fn bad ((r (res raw)) (want int)) int (ensures true) (match r ((Ok b) (check s b true (if (= (len s) want) 0 1) 1)) ((Err f) (if (= (get f code) (- 0 want)) 0 1))))
(fn code ((r (res int))) int (ensures true) (match r ((Ok _) 0) ((Err f) (get f code))))
(fn name ((i int)) seq (ensures true) (if (< i 10) (push "" (+ 48 i)) (push (push "" (+ 48 (/ i 10))) (+ 48 (% i 10)))))
(fn main ((d files) (w actor)) (res int) (ensures true)
  (let n (loop i 0 TIMES ((n 0)) (next (+ n (+ (bad (do (narrow d "void/") read (name (% i 100))) 20000) (+ (bad (do d read "to_folder/x") -3) (+ (bad (do d read "in/none") -1) (bad (do d read "in/deep") -1)))))))
    (let m (loop i 0 60 ((q 0)) (next (+ q (+ (- 2 (code (do d create w "in/b.txt" "z"))) (+ (- 1 (code (do d replace w "in/none" "z"))) (+ (- 3 (code (do d create w "to_outside/new" "z")))
          (+ (code (do d replace w "in/b.txt" "z")) (match (do d list "void") ((Ok all) (- 100 (len all))) ((Err _) 1)))))))))
      (say (push (number n) (+ 48 m))))))'''.replace('TIMES', '4000'))[1]
    began = time.time()
    rc, _, err = run(['/bin/sh', '-c', 'ulimit -n 40; exec /usr/bin/time -l "$@"', 'sh', exe, '--grant', f'd={box}/box', '--grant', 'w=x', '--log', f'{box}/log'])
    peak = int(re.search(rb'(\d+)  peak memory footprint', err)[1])
    check(rc == 2 and err.startswith(b'00000000000.') and (CHECKING or peak < 6000000), 'many files', rc, err[:40], peak)
    print(f'16000 reads and 300 changes: {time.time() - began:.1f} s, {peak} bytes at most')

    race = os.path.join(TMP, 'race')
    os.makedirs(race + '/box/d')
    os.mkdir(race + '/outside')
    for d, text in ((race + '/box/d', 'inside'), (race + '/outside', 'SECRET')):
        open(d + '/f', 'w').write(text)
    exe = compiled('racer', '''(fn main ((d files) (w actor)) (res int) (ensures true)
  (loop i 0 ROUNDS ((good 0) (away 0))
    (let r (do d read "d/f")
      (let c (if (= (% i 100) 0) (do d create w (let s "d/n" (loop k 0 6 ((o s) (v i)) (next (push o (+ 48 (% v 10))) (/ v 10)))) "x") (Ok 1))
        (let e (match c ((Ok _) 0) ((Err _) 1))
        (done (match r ((Ok b) (check s b (= (at s 0) 105) false true)) ((Err _) false)) (say "OUT")
          (next (match r ((Ok _) (+ good 1)) ((Err _) good)) (+ away e))))))
    (say (number good))))'''.replace('ROUNDS', '20000'))[1]
    os.symlink('../outside', race + '/link')
    libc, over = ctypes.CDLL(None), []

    def swap():
        while not over:
            assert libc.renamex_np((race + '/box/d').encode(), (race + '/link').encode(), 2) == 0   # RENAME_SWAP: both names stay all the time
    t = threading.Thread(target=swap)
    t.start()
    rc, _, err = run([exe, '--grant', f'd={race}/box', '--grant', 'w=x', '--log', f'{race}/log'])
    over.append(1)
    t.join()
    check(rc == 2 and err[:-1].isdigit() and 100 < int(err[:-1]) < 19901 and os.listdir(race + '/outside') == ['f'], 'a folder swapped for a link', rc, err, os.listdir(race + '/outside'))
    print(f'folder swapped for a link while in use: {int(err[:-1])} of 20001 reads found it, none went outside')


NOTES = '''(fn num ((s seq)) int (ensures true) (loop i 1 (- (len s) 1) ((n 0)) (next (if (= (at s i) 45) n (+ (* n 10) (- (at s i) 48)))) (if (and (> (len s) 1) (= (at s 1) 45)) (- 0 n) n)))
(fn joined ((a seq) (b seq)) seq (ensures true) (loop i 0 (- (len b) 1) ((o (push a 44))) (next (push o (at b i)))))
(fn shown ((o seq) (e Entry)) seq (ensures true) (match e
  ((Added n _ w f t b) (check s b true (joined (joined (joined (joined (joined o (number n)) w) f) t) s) "?"))
  ((Saved n _ w b) (check s b true (joined (joined (joined (push o 83) (number n)) w) s) "?"))
  ((Erased n _ w) (joined (joined (push o 69) (number n)) w))))
(fn read ((db store) (from int) (n int)) (res seq) (ensures true) (try all (do db read from n) (Ok (loop i 0 (- (len all) 1) ((o "<")) (next (shown o (at all i)))))))
(fn told_of ((r (res int))) (res seq) (ensures true) (match r ((Ok n) (Ok (number n))) ((Err f) (Ok (push "E" (+ 48 (get f code)))))))
(fn part ((s seq) (from int)) seq (ensures true) (loop i from (- (len s) 1) ((o "")) (next (push o (at s i)))))
(fn step ((db store) (who actor) (s seq)) (res seq) (ensures true)
  (if (= (at s 0) 97) (told_of (do db append who (if (> (len s) 1) (push "" (at s 1)) "") (part s 2)))
  (if (= (at s 0) 115) (told_of (do db save who (part s 1)))
  (if (= (at s 0) 101) (told_of (do db erase who (num s)))
  (if (= (at s 0) 114) (read db (num s) 1000)
  (if (= (at s 0) 82) (read db (num s) 2)
  (if (= (at s 0) 48) (read db 1 (- (num s) 1))
  (if (= (at s 0) 108) (read db (num s) 9223372036854775807)
  (if (= (at s 0) 98) (told_of (do db append who "big" (loop i 1 (num s) ((o "")) (next (push o (% i 251))))))
  (if (= (at s 0) 119) (told_of (do db append who "a" (push "" 256)))
  (if (= (at s 0) 122) (Ok (number (do db size)))
  (if (= (at s 0) 118) (Ok (number (do db saved)))
    (Ok (number (/ 1 (- (at s 0) 47))))))))))))))))
(fn main ((db store) (by actor) (ops actor) (end actor)) (res int) (ensures (match result ((Ok n) (!= n 9)) ((Err _) true)))
  (let s (get ops name)
    (try o (loop i 0 (len s) ((o (Ok "")) (w ""))
        (let cut (if (= i (len s)) true (= (at s i) 124))
          (next (if (and cut (> (len w) 0)) (try before o (try got (step db by w) (Ok (joined before got)))) o) (if cut "" (push w (at s i))))))
      (if (= (at (get end name) 0) 111) (Ok 1) (if (= (at (get end name) 0) 57) (Ok 9) (say o))))))'''
READ_ALL = 'z|v|r1'


def write(path, data, mode=0o600):
    with open(path, 'wb') as f:
        f.write(data)
    os.chmod(path, mode)


def a_round(first, *entries):
    """The bytes of one round; an entry is (kind, who, ...) as in real.group, without its number and with time 1000."""
    return real.group([(e[0], first + i, 1000, *e[1:]) for i, e in enumerate(entries)])


A, S, X = (lambda t, b=b'milk': ('Added', b'mali', b'main', t, b)), (lambda b: ('Saved', b'mali', b)), ('Erased', b'mali')
OLD = real.HEAD + a_round(1, A(b'one'), S(b'state')) + a_round(3, A(b'two', b''), X, A(b'', bytes(range(256))))
LAST = a_round(6, A('สาม'.encode()), S(b'st'), X)


def journal():
    """store: every verb, what a round keeps, and a journal that both sides take from each other."""
    prog = compiled('notes', NOTES)

    def one(name, ops, end='err', data=None, want=None, args=(), **more):
        def make(box):
            os.mkdir(box)
            if data is not None:
                write(box + '/../db', data)
        both(name, prog, ['db=@/../db', 'by=mali', b'ops=' + (ops if isinstance(ops, bytes) else ops.encode()), 'end=' + end, *args], make, want, **more)
    jobs = []
    for end in ('err', 'ok', '9'):   # 9: the ensures of main is false
        for data in (None, real.HEAD, OLD, OLD + LAST):
            for ops in (READ_ALL, 'anmilk|a|sstate|z|v|r1', 'e1|v|r1', 'e2|r1', 'a1|a2|e1|e1|a3|s4|v|r1', 's1|e1|s2|v|r1|e2|v|z', 'e0|e-1|e9999|e9223372036854775807|z', 'b0|b1|b65536|b70001|z|e2|z',
                        'r-9223372036854775807|r0|r4|r99|R1|R4|R5|00|01|0-5|l1|l5|l99', '/', 'a1|/', 'e1|/', 'a1|w', 'e1|w'):
                stops = '/' in ops or 'w' in ops
                jobs.append((f'{ops} {end} on {data and len(data)}', ops, end, data, (1, b'stop') if stops else {'err': (2, b','), 'ok': (0, b''), '9': (1, b'stop')}[end]))
    for f in [pool.submit(one, *j) for j in jobs]:
        f.result()
    # the same random work by ref.py alone, by the executable alone, and by both in turn
    for seed in range(6):
        rnd = random.Random(seed)
        work = [('|'.join(rnd.choice(['a%c%s' % (rnd.randrange(97, 123), 'x' * rnd.randrange(9)), 's%d' % i, 'e%d' % rnd.randrange(1, 12), 'z', 'v', 'b%d' % rnd.randrange(3000)]) for i in range(rnd.randrange(1, 6))),
                 rnd.choice(['ok', 'ok', 'ok', 'err', '9'])) for _ in range(12)]
        got = []
        for turn in ((0,), (1,), (0, 1), (1, 0)):
            db, seen_ = f'{TMP}/w{seed}-{len(got)}', []
            for i, (ops, end) in enumerate(work):
                g = ['--grant', 'db=' + db, '--grant', 'by=mali', '--grant', 'ops=' + ops, '--grant', 'end=' + end]
                rc, out, err = run([sys.executable, REF, *g, prog[0]] if turn[i % len(turn)] == 0 else [prog[1], *g])
                seen_.append((rc, out, err.split(b'\n')[0], untimed(open(db, 'rb').read())))
            got.append(seen_)
        check(got[0] == got[1] == got[2] == got[3], f'work {seed} by turns')
    # who wrote the do, in one file and in several; the log of changes
    for name, text in {'from': '''(fn deep ((d files) (s store) (w actor)) (res int) (ensures true) (try a (do s append w "t" "b") (do (narrow d "in/") create w "new" "b")))
(fn wide ((x store) (d files) (w actor)) (res int) (ensures true) (try a (deep d x w) (try b (do d replace w "in/new" "") (do x append w "" ""))))
(fn main ((kept store) (the_disk files) (w actor)) (res int) (ensures true) (try a (wide kept the_disk w) (match (do the_disk create w "a.txt" "") ((Ok _) (Ok 1)) ((Err _) (do the_disk replace w "in/none" "")))))''',
                       'from_files': '''(file a/b)\n(export f)\n(fn f ((d files) (s store) (w actor)) (res int) (ensures true) (try a (do s append w "t" "b") (do d create w "in/new" "b")))
(file top)\n(use a/b)\n(fn main ((kept store) (the_disk files) (w actor)) (res int) (ensures true) (try a (b.f the_disk kept w) (try b (do kept append w "t" "") (do the_disk replace w "a.txt" "b"))))\n'''}.items():
        p = compiled(name, text.encode())
        both(name, p, ['kept=@/../db', 'the_disk=@', 'w=ก "x"'], want=(0, b'') if name == 'from_files' else (2, b'not found'))
        both(name + ' again', p, ['kept=@/../db', 'the_disk=@', 'w=x'], lambda box: (tree(box), write(box + '/in/new', b'')), want=(2, b'already there'))
    # a disk that takes no more: the round is dropped whole, and a file is not changed without its entry
    full = {'preexec_fn': lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (3000, 3000))}
    for ops in ('a1|b5000|a2', 'e1|b5000', 'a1|e1|b5000'):
        one('no room ' + ops, ops, 'ok', OLD, (2, b'cut off'), **full)
    one('room', 'a1|e1|b500', 'ok', OLD, (0, b''), **full)
    change = compiled('change', CHANGE.replace('VERB', 'create'))
    more = real.HEAD + a_round(1, A(b'x', b'y' * 2760))   # room for the entry before the change, not for the one after it
    for name, log, want in (('before', real.HEAD + a_round(1, A(b'x', b'y' * 2860)), b'E6 cut off'), ('after', more, b'E6 cut off'), ('none', real.HEAD, b'0000000003.')):
        both('no room in the log ' + name, change, ['disk=@', 'p=xnew', 'd=xnew'], lambda box, log=log: (os.mkdir(box), write(box + '/../log', log)), (2, want), **full)


LOGGED = [   # name, body of main, what stands behind it, whether --log must be given
    ('read', '(try a (do d read "a.txt") (Ok 0))', '', False),
    ('list', '(try a (do (narrow d "in/") list "") (Ok 0))', '', False),
    ('create', '(try a (do d create w "made" "x") (Ok 0))', '', True),
    ('replace', '(try a (do (narrow d "in/") replace w "b.txt" "x") (Ok 0))', '', True),
    ('uncalled', '(Ok 0)', '(fn save ((d files) (w actor)) (res int) (ensures true) (do d create w "made" "x"))', True),
    ('test', '(Ok 0)', '(test writes ((d (fake files (empty (map seq seq))))) (match (do d create (fake actor "me") "made" "x") ((Ok n) (= n 1)) ((Err f) false)))', False)]


def opening():
    """What stands in the way of a journal: names, links, folders, other writers, and what is left of a killed one."""
    prog, files = compiled('notes2', NOTES), compiled('two', '''(fn main ((db store) (d files) (e files) (w actor)) (res int) (ensures true) (do db append w "t" "b"))
(fn never ((d files) (w actor)) (res int) (ensures true) (do d create w "t" "b"))''')   # so that it must be given a log

    def go(name, make, want, db='@/../db', ops='a1|z', **more):
        def made(box):
            os.mkdir(box)
            make(os.path.dirname(box))
        both(name, prog, ['db=' + db, 'by=mali', 'ops=' + ops, 'end=ok'], made, want, **more)
    BAD, DAMAGED = b'limit\nwhat: grant-bad\n', b'limit\nwhat: journal-damaged\n'

    def put(name, data=OLD):
        return lambda d: write(f'{d}/{name}', data)
    go('new', lambda d: None, (0, b''))
    go('left beside', lambda d: (write(d + '/db', OLD), write(d + '/db.rewrite', b'half')), (0, b''))
    go('left beside a damaged one', lambda d: (write(d + '/db', b'x' + OLD), write(d + '/db.rewrite', b'half')), (3, DAMAGED))
    go('left alone', put('db.rewrite'), (3, BAD))
    go('left alone as a link', lambda d: os.symlink('nowhere', d + '/db.rewrite'), (3, BAD))
    go('left is a folder', lambda d: (write(d + '/db', OLD), os.mkdir(d + '/db.rewrite')), (3, BAD))
    go('hard link', lambda d: (write(d + '/db', OLD), os.link(d + '/db', d + '/other')), (3, BAD))
    go('two more names', lambda d: (write(d + '/db', OLD), os.link(d + '/db', d + '/o'), os.link(d + '/db', d + '/p')), (3, BAD))
    go('link', lambda d: (os.mkdir(d + '/far'), write(d + '/far/real', OLD), os.symlink('box/../far/./real', d + '/db')), (0, b''))
    go('link to link', lambda d: (os.mkdir(d + '/far'), write(d + '/real', OLD), os.symlink('../l2', d + '/far/l'), os.symlink(d + '/real', d + '/l2'), os.symlink('far/l', d + '/db')), (0, b''))
    go('link to a new one', lambda d: os.symlink('box/new', d + '/db'), (0, b''))
    go('link to itself', lambda d: os.symlink('db', d + '/db'), (3, BAD))
    go('link in the folder', lambda d: (os.mkdir(d + '/far'), os.symlink('far', d + '/f')), (0, b''), db='@/../f/db')
    go('folder', lambda d: os.mkdir(d + '/db'), (3, BAD))
    go('folder named by its slash', lambda d: os.mkdir(d + '/db'), (3, BAD), db='@/../db/')
    go('new named with a slash', lambda d: None, (0, b''), db='@/..//./db/')
    go('no folder', lambda d: None, (3, BAD), db='@/../none/db')
    go('a file as the folder', put('f'), (3, BAD), db='@/../f/db')
    go('pipe', lambda d: os.mkfifo(d + '/db'), (3, BAD))
    go('closed folder', lambda d: os.mkdir(d + '/c', 0o500), (3, BAD), db='@/../c/db')
    go('closed file', lambda d: write(d + '/db', OLD, 0o400), (3, BAD))
    go('hidden folder', lambda d: os.mkdir(d + '/c', 0), (3, BAD), db='@/../c/db')
    go('lock is a link', lambda d: os.symlink('x', d + '/db.lock'), (3, BAD))
    go('lock is a folder', lambda d: os.mkdir(d + '/db.lock'), (3, BAD))
    for n in (246, 248, 250, 251, 255, 256, 3000):
        go(f'long name {n}', lambda d: None, (0, b'') if n < 248 else (3, BAD), db='@/../' + 'n' * n)
    for n in ('x.rewrite', 'x.lock', 'x.LOCK', 'x.ReWrite', '.lock', 'x.loc\u212a', 'x.lock/'):
        go('named ' + n, lambda d: None, (3, BAD), db='@/../' + n)
    for n in ('rewrite', 'x.lock2', 'xlock', '.rewrit'):
        go('named ' + n, lambda d: None, (0, b''), db='@/../' + n)
    go('link to a lock', lambda d: os.symlink('x.lock', d + '/db'), (3, BAD))
    go('empty', put('db', b''), (3, DAMAGED))
    go('db is empty', lambda d: None, (3, BAD), db='')
    for n, log in {'a log ends in .lock': ['--log', '@/../x.lock'], 'log for nothing': ['--log', '@/../never'], 'log=': ['--log='], 'no log': []}.items():
        go(n, lambda d: None, (3, BAD) if 'lock' in n else (0, b''), log_args=log)
    # the current folder
    for db in ('db', './db', 'box/../db', ''):
        for kind in (0, 1):
            d = tempfile.mkdtemp(dir=TMP)
            os.mkdir(d + '/box')
            rc, _, err = run([*([prog[1]] if kind else [sys.executable, REF]), '--grant', 'db=' + db, '--grant', 'by=mali', '--grant', 'ops=a1', '--grant', 'end=ok', *([] if kind else [prog[0]])], cwd=d)
            check((rc, sorted(os.listdir(d))) == ((0, ['box', 'db', 'db.lock']) if db else (3, ['box'])), f'relative {db} {kind}', rc, err, os.listdir(d))
    # what the program could change itself
    for n, db, log, want in (('fine', '@/../db', '@/../log', (0, b'')), ('store inside', '@/db', '@/../log', BAD), ('log inside', '@/../db', '@/log', BAD), ('both inside', '@/db', '@/log', BAD), ('deep', '@/../db', '@/a/b/log', BAD),
                             ('nowhere inside', '@/none/db', '@/../log', BAD), ('second folder', '@/../db', '@/../two/log', BAD), ('through a link', '@/../db', '@/../l/log', BAD), ('other spelling', '@/../db', '@/../BOX/log', BAD),
                             ('the same', '@/../db', '@/../db', b'limit\nwhat: journal-busy\n'), ('last log', '@/../db', '@/../x', (0, b''))):
        def make(box):
            os.makedirs(box + '/a/b')
            os.mkdir(box + '/../two')
            os.symlink('box', box + '/../l')
        both('inside: ' + n, files, ['db=' + db, 'd=@', 'e=@/../two', 'w=x'], make, want if isinstance(want, tuple) else (3, want), log_args=(['--log', '@/log'] if n == 'last log' else []) + ['--log', log])
    for log in ([], ['--log='], ['--log', '']):
        both(f'no log {log}', files, ['db=@/../db', 'd=@', 'e=@/../two', 'w=x'], os.mkdir, (3, b'limit\nwhat: grant-missing\n'), log_args=log)
        both(f'no log and more {log}', files, ['db=@/../db', 'd=@'], os.mkdir, (3, b'limit\nwhat: grant-missing\n'), log_args=log)
    # only a program that can create or replace must be given a log; without one it leaves none
    for n, body, more, must in LOGGED:
        prog = compiled('logged_' + n, f'(fn main ((d files) (w actor)) (res int) (ensures true) {body})\n{more}')
        for log in ([], ['--log='], ['--log', '@/../log'], ['--log', '@/log'], ['--log', '@/../x.lock']):
            want = (3, BAD) if log[1:] and log[1] != '@/../log' else (3, b'limit\nwhat: grant-missing\n') if must and not log[1:] else (0, b'')
            both(f'log of {n} {log}', prog, ['d=@', 'w=x'], tree, want, log_args=log)
    def later(box):
        os.mkdir(box)
        os.mkdir(box + '/../two', 0)
    both('a folder that does not open', files, ['db=@/../db', 'd=@', 'e=@/../two', 'w=x'], later, (3, BAD))
    # a second writer, of either kind
    for first in (0, 1):
        db = f'{TMP}/busy{first}'
        slow = compiled(f'slow{first}', '(fn main ((db store) (t clock)) (res int) (ensures true) (let from (do t now) (loop i 0 1000000000 ((r (Ok 1))) (done (> (do t now) (+ from 1500)) r (next r)))))')
        g = ['--grant', 'db=' + db, '--grant', 't=clock']
        p = subprocess.Popen([sys.executable, REF, *g, slow[0]] if first == 0 else [slow[1], *g])
        while not os.path.exists(db):
            time.sleep(.01)
        got = [run(c) for c in ([sys.executable, REF, *g, slow[0]], [slow[1], *g])]
        check(got[0] == got[1] and got[0][0] == 3 and got[0][2].startswith(b'limit\nwhat: journal-busy\n'), f'busy {first}', *got)
        check(p.wait() == 0, 'the first writer', p.returncode)


def damage():
    """The last round cut at every byte, zeros after a cut, one byte changed, wrong lengths: the outcome is that of real.entries_of, and a refused file stays as it was."""
    prog = compiled('notes3', NOTES)
    rnd = random.Random(7)
    whole = OLD + LAST

    def one(name, data, cli=False):
        db = f'{TMP}/d{name}'
        write(db, data)
        g = ['--grant', 'db=' + db, '--grant', 'by=mali', '--grant', 'ops=z|v|r1', '--grant', 'end=err']
        got = run([prog[1], *g])
        after = open(db, 'rb').read()
        try:
            entries, end = real.entries_of(data)
            text = b',%010d,%010d,<' % (len(entries), max((e[1] for e in entries if e[0] == 'Saved'), default=0))
            for e in entries:
                text += {'Added': b'', 'Saved': b'S', 'Erased': b'E'}[e[0]] + b',%010d,' % e[1] + b','.join(e[3:])
            want, left = (2, b'', text + b'.'), data[:end]
        except real.Damaged as e:
            want, left = (3, b'', f'limit\nwhat: journal-damaged\nwhere: {db} byte {e.args[0]}\nwhy: {e.args[1]}\nwant: a journal as its writer left it\nfix: a copy of the file from before the damage\n'.encode()), data
        check(got == want and after == left, 'damage ' + name, got, want, len(after), len(left))
        if cli:
            write(db, data)
            check(run([sys.executable, REF, *g, prog[0]]) == got, 'damage by ref.py ' + name)
        os.unlink(db)

    def sealed(size, body=b''):
        s = size.to_bytes(8, 'little', signed=True)
        return s + real.zlib.crc32(s).to_bytes(4, 'little') + body

    def record(size, no, kind, lens, body=b''):
        r = real.RECORD.pack(size, no, 5, kind, *lens) + body
        r += real.zlib.crc32(r).to_bytes(4, 'little')
        return sealed(len(r), r + real.MARK)
    cases = {f'cut{n}': whole[:n] for n in range(len(OLD), len(whole) + 1)}
    cases.update({f'zeros{n}': whole[:n] + bytes(len(whole) - n) for n in range(len(OLD), len(whole), 7)})
    cases.update({f'more{n}': whole + bytes(n) for n in (1, 11, 12, 13, 5000)})
    cases['nomark'] = whole[:-8] + bytes(8)
    cases['nomark2'] = whole[:-8] + bytes(8) + b'x'
    for i, at in enumerate(rnd.sample(range(len(whole)), 200)):
        cases[f'byte{at}'] = whole[:at] + bytes([whole[at] ^ rnd.randrange(1, 256)]) + whole[at + 1:]
    cases.update({f'head{h.decode()}': h + OLD[8:] for h in (b'journal2', b'Journal1', b'journal')})
    big = 2 ** 63 - 1
    cases.update({f'size{n}': OLD + sealed(n, b'abc' * 40) for n in (1, 67, 68, 100, 108, 109, 112, 113, 120, 121, 2 ** 40, big, big - 20, -1, -2 ** 63)})
    for i, (size, no, kind, lens, body) in enumerate([(68, 6, 3, (0, 0, 0, 0), b''), (68, 6, 0, (0, 0, 0, 0), b''), (68, 6, 4, (0, 0, 0, 0), b''), (68, 7, 3, (0, 0, 0, 0), b''), (68, 5, 1, (0, 0, 0, 0), b''),
                                                       (69, 6, 3, (0, 0, 0, 1), b'x'), (69, 6, 3, (0, 1, 0, 0), b'x'), (69, 6, 3, (1, 0, 0, 0), b'x'), (69, 6, 2, (0, 0, 1, 0), b'x'), (69, 6, 2, (0, 0, 0, 1), b'x'),
                                                       (68, 6, 1, (big, big, 1, 1), b''), (68, 6, 1, (-1, 1, 0, 0), b''), (big, 6, 1, (big - 68, 0, 0, 0), b''), (-1, 6, 1, (0, 0, 0, 0), b''), (69, 6, 1, (0, 0, 0, 0), b'x'), (70, 6, 1, (0, 0, 0, 2), b'x')]):
        cases[f'record{i}'] = OLD + record(size, no, kind, lens, body)
    for f in [pool.submit(one, name, data, i % 25 == 0 or name[0] in 'hrs') for i, (name, data) in enumerate(cases.items())]:
        f.result()


def killed():
    """kill -9 in the middle of 100 appends and 100 erases: both sides open what is left, and no round that ended well is missing."""
    prog = compiled('notes4', NOTES)
    rnd = random.Random(time.time_ns())
    ends = lambda by, ops, db: [prog[1], '--grant', 'db=' + db, '--grant', 'by=' + by, '--grant', 'ops=' + ops, '--grant', 'end=' + ('ok' if by != 'x' else 'err')]
    bare = lambda entries: [e[:2] + e[3:] for e in entries]
    for verb in ('append', 'erase'):
        db = f'{TMP}/k-{verb}'
        write(db, OLD)
        now, tries, dead, undone, halves, usual = real.entries_of(OLD)[0], 0, 0, 0, 0, []
        while dead < 100 and tries < 5000:   # a busy machine starts programs slower, so fewer are hit
            tries += 1
            ops = f'a{chr(97 + tries % 26)}{tries}|b{rnd.choice((10, 40000))}' if verb == 'append' else f'a1{tries}|e{len(now) + 1}|b{40000 if tries % 9 == 0 else 1}'
            p = subprocess.Popen(ends(f'k{tries}', ops, db), stderr=subprocess.DEVNULL)
            began = time.time()
            if tries > 10:   # the first ones only show how long it takes
                time.sleep(rnd.random() * sorted(usual)[len(usual) // 2])
                p.kill()
            ended = p.wait() == 0
            if ended:
                usual = usual[-19:] + [time.time() - began] if tries <= 10 else usual
            dead += p.returncode == -9
            halves += os.path.exists(db + '.rewrite')
            look = lambda: run(ends('x', 'z', db))
            first = look() if tries % 2 else None   # opened first by the executable, or by real.py
            j = real.Journal(db)
            got = j.entries
            os.close(j.fd)
            os.close(j.lock)
            for rc, _, err in [first] * bool(first) + [look()]:
                check((rc, err) == (2, b',%010d.' % len(got)), f'opened by the executable {verb} {tries}', rc, err)
            old = bare(now) if verb == 'append' or len(got) == len(now) else [('Erased', e[1], e[3]) if e[0] == 'Saved' else e[:2] + e[3:] for e in now]
            same = [(e[0], e[1]) for e in bare(got)[:len(now)]] == [(e[0], e[1]) for e in old] and (verb == 'erase' or bare(got)[:len(now)] == old)
            whole = len(got) == len(now) + 2
            check(same and (whole or not ended and got == now) and not os.path.exists(db + '.rewrite'), f'killed {verb} {tries}', p.returncode, len(got), len(now))
            undone += p.returncode == -9 and not whole
            now = got
        check(dead == 100, f'100 killed {verb}', dead, tries)
        print(f'{verb}: {tries} programs, {dead} killed before their end: {undone} without their round, {dead - undone} with it whole, {halves} left .rewrite')


def many():
    """10,000 entries: written in one round, read back one at a time and together, with time and memory."""
    fill = compiled('fill', '''(fn main ((db store) (w actor)) (res int) (ensures true) (loop i 1 10000 ((r (Ok 0))) (next (try n r (do db append w "note" (push "the body of a note is some text like this, number " (+ 32 (% i 90))))))))''')
    back = compiled('back', '''(fn main ((db store)) (res int) (ensures true) (try all (do db read 1 10000)
  (let n (loop i 0 (- (len all) 1) ((n 0)) (next (match (at all i) ((Added no _ _ _ _ body) (match (do db read no 1) ((Ok one) (match (at one 0) ((Added k _ _ _ _ b) (check s b true (if (= k no) (+ n (at s (- (len s) 1))) n) n)) ((Saved _ _ _ _) 0) ((Erased _ _ _) 0))) ((Err _) 0))) ((Saved _ _ _ _) 0) ((Erased _ _ _) 0)))) (say (number n)))))''')
    wipe = compiled('wipe', '(fn main ((db store) (w actor)) (res int) (ensures true) (do db erase w 5000))')
    one = compiled('one', '(fn main ((db store) (w actor)) (res int) (ensures true) (do db append w "note" "milk"))')
    db = TMP + '/many'

    def timed(name, prog, *grants, want):
        run([prog[1]])   # the first start of a new executable takes the system long
        began = time.time()
        rc, _, err = run(['/usr/bin/time', '-l', prog[1], *[x for g in ('db=' + db, *grants) for x in ('--grant', g)]])
        took, peak = time.time() - began, int(re.search(rb'(\d+)  peak memory footprint', err)[1])
        check((rc, err[:len(want[1])]) == want, name, rc, err[:60])
        print(f'{name}: {took * 1000:.0f} ms, {peak} bytes at most')
    timed('10000 entries in one round', fill, 'w=x', want=(0, b''))
    total = sum(32 + i % 90 for i in range(1, 10001))
    timed('read back together and one at a time', back, want=(2, b'%010d.' % total))
    timed('one erased of 10000', wipe, 'w=x', want=(0, b''))
    check([e[0] for e in real.entries_of(open(db, 'rb').read())[0]].count('Erased') == 1, 'one erased')
    timed('one more to 10000', one, 'w=x', want=(0, b''))
    os.rename(db, db + '-old')
    took = []
    for _ in range(100):
        began = time.time()
        rc = run([one[1], '--grant', 'db=' + db, '--grant', 'w=x'])[0]
        took.append(time.time() - began)
        check(rc == 0, 'one append')
    check(len(real.entries_of(open(db, 'rb').read())[0]) == 100, '100 programs')
    print(f'one program that appends one entry: {sorted(took)[50] * 1000:.1f} ms in the middle, {max(took) * 1000:.1f} at most')


NET = '''(fn body ((s seq)) seq (ensures true) (if (= (len s) 0) s (if (!= (at s 0) 35) s (loop i 1 (count s) ((o "")) (next (push o (band i 255)))))))
(fn sent ((n net) (who actor) (d seq) (b seq) (w int)) (res raw) (ensures true) (do n fetch who d b w))
(fn main ((n net) (who actor) (dest actor) (d actor) (w actor)) (res int) (ensures true)
  (match (sent PLACE who (rest dest) (body (rest d)) (count (get w name))) ((Ok r) (check s r true (say s) (say "?"))) ((Err f) (told f))))'''
COUNT = '''(fn count ((s seq)) int (ensures true) (let minus (= (at s 1) 45) (let n (loop i (if minus 2 1) (- (len s) 1) ((n 0)) (next (+ (* n 10) (- (at s i) 48)))) (if minus (- 0 n) n))))
'''
E4, E5, E6 = (2, b'E4 timed out'), (2, b'E5 no room'), (2, b'E6 cut off')


def net():
    f, closed = far.Far(), socket.create_server(('127.0.0.1', 0))
    dead = closed.getsockname()[1]
    closed.close()
    root = f'http://127.0.0.1:{f.port}/'.encode()
    prog = compiled('net', COUNT + NET.replace('PLACE', 'n'))

    def one(dest, want, d=b'', wait=5000, most=None, prog=prog, grant=(root,), asked=None, name=''):
        n = len(f.seen)
        args = [b'n=' + g for g in grant] + ['who=mali', b'dest=x' + dest, b'd=x' + d, f'w=x{wait}']
        both(f'net {name}{dest[:60]!r} {d[:9]!r} {wait} {most}', prog, args, make=os.mkdir, want=want, plain=True, log_args=() if most is None else ('--most', str(most)))
        got = f.seen[n:]
        if asked is not None:
            check(len(got) == 2 * asked and got[:asked] == got[asked:], f'net {name}{dest[:60]!r}: the same request', got)
    all_bytes = lambda n: bytes(i * 7 % 256 for i in range(n))
    for n in (0, 1, 4095, 4096, 70000, 1048576):
        one(root + b'size/%d' % n, (2, all_bytes(min(n, 200))), asked=1)
    one(root + b'size/1048577', E5, asked=1)
    for most, n, want in ((0, 0, (2, b'.')), (0, 1, E5), (5, 5, (2, all_bytes(5) + b'.')), (5, 6, E5), (100000, 100000, (2, all_bytes(200))), (100000, 100001, E5)):
        one(root + b'size/%d' % n, want, most=most, asked=1)
        one(root + b'open/%d' % n, want if want == E5 else (2, b'o' * min(n, 100)), most=most, asked=1)
    for d in (b'hello', b'\xff\x01\n@-', b'@/etc/hosts', b'-', b'#1', b'#8192', b'#8193', b'#300000', b'#1048576'):   # #N: N bytes, 0 among them
        one(root + b'echo', None if d[:1] == b'#' else (2, d + b'.'), d, asked=1)
    for code in (201, 204, 299, 300, 301, 302, 303, 304, 307, 308, 400, 401, 403, 404, 407, 410, 429, 500, 503, 599):
        want = (2, b'code.' if code != 204 else b'.') if code < 300 else E3 if code < 400 or code in (401, 403) else E1 if code in (404, 410) else E6
        for d in (b'', b'x'):
            one(root + b'code/%d' % code, want, d, asked=1)
    for code, want in ((404, E1), (302, E3), (403, E3), (500, E6), (200, E4)):
        one(root + b'stuck/%d' % code, want, wait=800, asked=1)
        one(root + b'large/%d' % code, want if code != 200 else E5, most=1000, asked=1)
    one(root + b'cut', E6, asked=1)
    one(root + b'chunks', (2, b'abcde.'), asked=1)
    one(root + b'badchunk', E6, asked=1)
    one(root + b'continue', (2, b'hi.'), asked=1)
    one(root + b'nothing', E6, asked=1)
    one(root + b'noise', E6, asked=1)
    one(root + b'silent', E4, wait=400, asked=1)
    one(root + b'drip', E4, wait=700, asked=1)
    one(root + b'wait/300', (2, b'late.'), asked=1)
    for wait in (0, -1, -5000):
        one(root + b'plain', E4, wait=wait, asked=0)
        one(root + b'../plain', E3, wait=wait, asked=0)
        one(b'http://127.0.0.2/', E4, wait=wait, asked=0)
    one(b'http://127.0.0.1:%d/' % dead, E1, grant=(b'http://127.0.0.1:%d/' % dead,), asked=0)
    for rest in (b' ', b'a b', b'a\nb', b'a\rb', b'\t', b'\x01', b'\x7f', b'\xe0\xb8\x81', b'a\\b', b'.', b'..', b'a/..', b'a/../b', b'%2e', b'%2E%2e/x', b'.%2e', b'a/%2e', b'./?x', b'..#x', b'a/.#'):
        one(root + rest, E3, asked=0)
    for rest in (b'', b'a?b=1&c=2', b'a?../..', b'a#x', b'"', b"'", b"a'b\"c", b'-', b'-o', b'--config', b'@x', b'[1-9]', b'{a,b}', b'a[', b'}', b'<>|^`', b'$HOME', b'`id`', b';ls', b'*', b'a//b', b'//',
                 b'...', b'.a', b'%2f', b'%2e%2e%2e', b'%', b'%zz', b'%5c', b'%00', b'%0a', b'~', b'!', b'a:b@c', b'http://127.0.0.1/', b'?', b'?a', b'#a', b'q' * 3000):
        one(root + rest, (2, b'plain.'), asked=1)
    for dest in (b'', b'-o', b'--url', b'@x', b'/a', b'plain', b'file:///etc/hosts', b'http://127.0.0.1:%d' % f.port, b'http://127.0.0.1:%d@127.0.0.1/' % f.port, b'HTTP' + root[4:], b'ftp' + root[4:], b'-' + root, b'http://127.0.0.1:%d1/' % f.port):
        one(dest, E3, asked=0)
    one(root + b'code/200', (2, b'code.'), grant=(b'http://127.0.0.9/', root), asked=1)
    n = len(f.seen)
    one(root + b'a?x#y#z', (2, b'plain.'))   # the two cut off what is behind another #; neither sends the last part
    check([x[0] for x in f.seen[n:]] == [b'GET /a?x#y HTTP/1.1', b'GET /a?x HTTP/1.1'], 'two #', f.seen[n:])
    for bad in (b'', b'http://', b'http://a', b'ftp://a/', b'http://a/b', b'http://u@a/', b'http://a:/', b'http://[::1/', b'a'):
        one(root, (3, b'limit\nwhat: grant-bad'), grant=(root, bad), asked=0)
    one(root, (3, b'limit\nwhat: grant-missing'), grant=(), asked=0)
    # narrow
    place = root.decode()
    inner = compiled('net_in', COUNT + NET.replace('PLACE', f'(narrow n "{place}code/")'))
    deep = compiled('net_deep', COUNT + NET.replace('PLACE', f'(narrow (narrow n "{place}") "code/")'))
    for p in (inner, deep):
        one(b'200', (2, b'code.'), prog=p, asked=1)
        one(b'200?a', (2, b'code.'), prog=p, asked=1)
        for rest in (b'../size/3', b'200?%2e', b'200#%2F', b'%5C', b'%2f'):
            one(rest, E3, prog=p, asked=0)
        one(b'200', E3, prog=p, grant=(b'http://127.0.0.9/',), asked=0)
        one(b'200', E4, prog=p, grant=(b'http://127.0.0.9/',), wait=0, asked=0)
    twice = compiled('net_twice', COUNT + NET.replace('(do n fetch', f'(do (narrow n "{place}") fetch').replace('PLACE', f'(narrow n "{place}")'))
    one(b'200', E3, prog=twice, asked=0)
    mixed = compiled('net_mixed', '''(fn main ((disk files) (db store) (n net) (t clock) (r random) (who actor)) (res int) (ensures true)
  (let u (loop i 1 (- (len (get who name)) 1) ((o "")) (next (push o (at (get who name) i))))
  (match (do (narrow n "PLACEcode/") fetch who "200" (push "" (len (do r bytes 3))) 5000)
    ((Ok a) (check s a true (try made (do (narrow disk "in/") create who "got" s) (try kept (do db append who "t" s) (match (do n fetch who "PLACEstuck/404" "" (if (> (do t now) 0) 5000 0)) ((Ok _) (say "?")) ((Err f) (told f))))) (say "?")))
    ((Err f) (told f)))))'''.replace('PLACE', place))
    both('net with files, store, clock and random', mixed, ['disk=@', 'db=@/../j', f'n={place}', 't=clock', 'r=random', 'who=xmali'], want=E1)
    # a certificate that nobody signed, and no TLS at all behind https
    safe = far.Far(far.self_signed(TMP))
    for g in (b'https://127.0.0.1:%d/' % safe.port, b'https://localhost:%d/' % safe.port, b'https' + root[4:]):
        n = len(f.seen)
        one(g + b'plain', E6 if g[-6:] != root[-6:] else E4, b'secret', wait=1500, grant=(g,))
        check(not safe.seen and len(f.seen) == n, 'nothing is sent without a good certificate', safe.seen)


def net_limits():
    f = far.Far()
    root = f'http://127.0.0.1:{f.port}/'
    src, exe = compiled('net_many', COUNT + '''(fn main ((n net) (who actor) (dest actor) (last actor) (d actor) (w actor)) (res int) (ensures true)
  (let r (loop i 1 (count (get w name)) ((good 0)) (next (match (do n fetch who (rest dest) (rest d) 9000) ((Ok _) (+ good 1)) ((Err f) good))))
    (match (do n fetch who (rest last) (rest d) 9000) ((Ok s) (say (number r))) ((Err f) (told f)))))''')
    args = [exe, *(x for g in (f'n={root}', 'who=me', f'dest=x{root}size/70000', 'd=xbody') for x in ('--grant', g))]

    def low(**kinds):
        return lambda: [resource.setrlimit(getattr(resource, 'RLIMIT_' + k), (v, v)) for k, v in kinds.items()]
    # one descriptor that stays would end this
    p = subprocess.Popen(args + ['--grant', f'last=x{root}wait/1500', '--grant', 'w=x150'], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=low(NOFILE=12))
    try:
        check(far.until(lambda: len(f.seen) == 151, 60), '150 fetches and the slow last one', len(f.seen))
        kids = far.children(p.pid)
        check(len(kids) == 1 and 'Z' not in kids[0][1], 'one process under way, none left over', kids)
        files = subprocess.run(['lsof', '-n', '-P', '-p', str(kids[0][0])], capture_output=True, text=True, timeout=30).stdout if kids else ''
        fds = [l.split()[3] for l in files.splitlines() if re.fullmatch('[0-9]+[a-z]*', l.split()[3])]
        kinds = [l.split()[4] for l in files.splitlines() if re.fullmatch('[0-9]+[a-z]*', l.split()[3])]
        check(kinds.count('IPv4') == 1 and kinds.count('unix') <= 6 and 'REG' not in kinds and {'0u', '1u', '2u'} <= set(fds), 'what the process has open', files)
        out, err = p.communicate(timeout=30)
        check((p.returncode, out, err) == (2, b'', b'0000000150.'), '150 fetches with 12 descriptors', p.returncode, err)
    finally:
        p.poll() is None and p.kill()
    for what, limit in (('descriptors', {'NOFILE': 4}), ('processes', {'NPROC': 1})):
        if what == 'descriptors' or os.geteuid():
            got = run(args + ['--grant', f'last=x{root}plain', '--grant', 'w=x3'], preexec_fn=low(**limit), timeout=30)
            check(got == (2, b'', b'E6 cut off'), f'no {what} left is Err 6', got)
    # the settings of the user do not count
    home = tempfile.mkdtemp(dir=TMP)
    open(home + '/.curlrc', 'w').write('proxy = "http://127.0.0.1:1"\noutput = "%s/made"\n' % home)
    env = {**os.environ, 'HOME': home, 'CURL_HOME': home, 'http_proxy': 'http://127.0.0.1:1', 'ALL_PROXY': 'http://127.0.0.1:1'}
    got = run(args + ['--grant', f'last=x{root}plain', '--grant', 'w=x1'], env=env, timeout=30)
    check(got == (2, b'', b'0000000001.') and os.listdir(home) == ['.curlrc'], 'no settings and no proxy', got, os.listdir(home))


def net_ended():
    """A signal that ends main while it waits for fetch ends the process that it started too."""
    f = far.Far()
    root = f'http://127.0.0.1:{f.port}/'
    src, exe = compiled('net_ended', COUNT + NET.replace('PLACE', 'n'))

    def waits(ms, act, **more):
        """Start a fetch that is answered after ms, do act(program, its child), and give how it ended, what it said, the seconds and whether the child is left."""
        n = len(f.seen)
        p = subprocess.Popen([exe, *(x for g in (f'n={root}', 'who=me', f'dest=x{root}wait/{ms}', 'd=xbody', 'w=x20000') for x in ('--grant', g))], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **more)
        try:
            check(far.until(lambda: len(f.seen) > n and len(far.children(p.pid)) == 1, 30), 'the fetch is under way')
            kid = far.children(p.pid)[0][0]
            began = time.time()
            act(p, kid)
            err = p.communicate(timeout=60)[1]
            took = time.time() - began
            return p.returncode, err, took, subprocess.run(['ps', '-p', str(kid)], capture_output=True).returncode == 0
        finally:
            p.poll() is None and p.kill()

    def plain(*ignored, blocked=()):
        def set_up():
            for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
                signal.signal(s, signal.SIG_IGN if s in ignored else signal.SIG_DFL)
            signal.pthread_sigmask(signal.SIG_SETMASK, blocked)
        return set_up
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        rc, err, took, left = waits(8000, lambda p, kid: p.send_signal(s), preexec_fn=plain())
        check((rc, err, left) == (-s, b'', False) and took < 5, f'{s.name} ends both', rc, err, took, left)
        for name, how in (('ignored', plain(s)), ('blocked', plain(blocked=[s]))):   # as nohup does; and by whoever started it
            rc, err, took, left = waits(1500, lambda p, kid: p.send_signal(s), preexec_fn=how)
            check((rc, err, left) == (2, b'late.', False), f'{s.name} that is {name} changes nothing', rc, err, took, left)
    rc, err, took, left = waits(8000, lambda p, kid: os.kill(kid, signal.SIGTERM), preexec_fn=plain())   # it does not keep the signals back
    check((rc, err, left) == (2, b'E6 cut off', False) and took < 5, 'the process itself can be ended', rc, err, took, left)


LINES = '''(fn main ((me term) (disk files) (db store) (w actor)) (res int) (ensures true)
  (loop i 1 9 ((sum 0))
    (let text (match (do me line w) ((Ok r) (check s r true s "?")) ((Err f) (push "E" (+ 48 (get f code))))))
    (try n (do me say w (push (push text 124) 10)))
    (try kept (do db append w "line" (number (len text))))
    (try made (do disk create w (push "f" (+ 48 i)) (number n)))
    (let back (match (do disk read "all") ((Ok r) (check s r true (len s) 0)) ((Err f) (get f code))))
    (next (+ sum (+ n back)))
    (say (number sum))))'''
CHAT = '''(fn main ((me term) (w actor)) (res int) (ensures true)
  (loop i 1 5 ((n 0))
    (try a (do me say w "name? "))
    (let text (match (do me line w) ((Ok r) (check s r true s "?")) ((Err f) (push "E" (+ 48 (get f code))))))
    (try b (do me say w (push (push text 33) 10)))
    (next (+ n b))
    (say (number n))))'''


def terminal(cmd):
    """All that a terminal shows: a line, a line in two parts with a halt between, an end of input, and what is typed after it."""
    top, below = pty.openpty()
    p = subprocess.Popen(cmd, stdin=below, stdout=below, stderr=subprocess.PIPE)
    shown = b''

    def until(word, times):
        nonlocal shown
        while shown.count(word) < times:
            assert select.select([top], [], [], 30)[0], shown
            shown += os.read(top, 4096)
    until(b'name? ', 1)
    os.write(top, 'มะลิ\n'.encode())
    until(b'name? ', 2)
    p.send_signal(signal.SIGSTOP)
    os.write(top, b'on')
    time.sleep(.1)
    p.send_signal(signal.SIGCONT)
    os.write(top, b'e\n')
    until(b'name? ', 3)
    os.write(top, b'\x04')   # Ctrl-D: from here on the input has ended
    until(b'E1!', 1)
    os.write(top, b'late\n')
    until(b'E1!', 3)
    err = p.stderr.read()
    p.stderr.close()
    rc = p.wait(30)
    os.close(top), os.close(below)
    return rc, shown.replace(b'late\r\n', b''), err   # when the echo of late comes is a matter of time


def term():
    """What a program and its user say, through pipes, closed ends and one terminal. The live talk is in core/real-test."""
    prog, most = compiled('lines', LINES), 2 ** 20
    grants = ['me=term', 'disk=@', 'db=@/../db', 'w=mali']
    typed = {'nothing': b'', 'empty lines': b'\n\n\r\n', 'no last LF': b'one\ntwo', 'every byte': bytes(range(256)) * 2, 'Thai': 'น้ำ\nปลา\n'.encode(), 'the longest': b'a' * most + b'\nb\n' + b'c' * most,
             'one more': b'a' * (most + 1) + b'\nb\n' + b'c' * (most + 1), 'far more': b'a' * (3 * most + 5) + b'\n\nb', 'around a read': b''.join(b'd' * n + b'\n' for n in (65534, 65535, 65536, 65537, 131071, 1))}
    every([(f'line: {k}', prog, grants, tree, {'stdin': None, 'input': v, 'want': (2, b'0')}) for k, v in typed.items()])
    for shut in ('0', '1', '2', '01', '012'):
        both(f'closed {shut}', prog, grants, shut=shut, stdin=None, input=b'x\ny\n')
    said = compiled('said', '(fn main ((me term) (w actor)) (res int) (ensures true) (let rs (push (empty (seq seq)) "a") (Ok (len (set rs (len (get w name)) (match (do me say w "said") ((Ok _) "b") ((Err _) "c")))))))')
    both('said before a set stops', said, ['me=term', 'w=mali'], want=(1, b'stop\nwhat: index-outside\n'))
    check(run([said[1], '--grant', 'me=term', '--grant', 'w=mali'])[1] == b'said', 'and it was said')
    both('a member that is no byte', compiled('nobyte', '(fn main ((me term) (w actor)) (res int) (ensures true) (do me say w (push "ab" 256)))'), ['me=term', 'w=x'], want=(1, b'stop\nwhat: not-a-byte\n'))
    for wrong, what in ((['w=x'], 'missing'), (['w=x', 'me=stdin'], 'bad'), (['w=x', 'me='], 'bad'), (['w=x', 'me=term', 'me=term'], 'bad')):
        both(f'grants {wrong}', said, wrong, want=(3, b'limit\nwhat: grant-' + what.encode()))
    chat = compiled('chat', CHAT)
    g = ['--grant', 'me=term', '--grant', 'w=mali']
    ref, own = terminal([sys.executable, REF, *g, chat[0]]), terminal([chat[1], *g])
    check(ref == own and own[0] == 2, 'a terminal', ref, own)


def closed():
    """A main without term, started with 0 to 2 closed: what it says goes nowhere, and not over its journal."""
    prog = compiled('shut', '(fn main ((db store) (w actor)) (res int) (ensures true) (let n (do db size) (try m (do db append w "t" "x") (Ok (/ 1 (- n 1))))))')
    for shut in ('0', '1', '2', '02', '12', '012'):
        for n, want in ((0, 0), (1, 1)):   # the second run stops
            def make(d, n=n):
                os.mkdir(d)
                if n:
                    check(run([prog[1], '--grant', f'db={d}/../db', '--grant', 'w=x'])[0] == 0, 'the run before')
            both(f'closed {shut}, exit {want}', prog, ['db=@/../db', 'w=x'], make, shut=shut, want=(want, b''))


for part in (paths, grants, ends, order, values, steps, loops, journal, opening, damage, killed, many, net, net_limits, net_ended, term, closed):
    if not PARTS or part.__name__ in PARTS:
        began, had = time.time(), count
        part()
        print(f'{part.__name__}: {count - had} checks, {time.time() - began:.0f} s', flush=True)
subprocess.run(['chmod', '-R', 'u+rwx', TMP])
shutil.rmtree(TMP, ignore_errors=True)
print(f'{count - len(bad)}/{count} checks agree')
sys.exit(bool(bad))
