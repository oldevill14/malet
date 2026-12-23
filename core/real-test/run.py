#!/usr/bin/env python3
"""Tests of programs that act on the real outside (docs/03-core-spec.md, section 12.8). Only 127.0.0.1 and a temporary folder.

Usage: run.py [--seed N] [--kills N] [--native COMPILER] [TEST ...]     TEST: a name without t_; one line for each test, and exit code 1 when one fails
--native: each program is first made an executable by COMPILER, an executable that reads a program and writes one.
The checks are the same, but an executable says only what and where of a stop, and tests of core/real.py itself are left out.
"""
import argparse, hashlib, html, http.client, http.server, os, random, resource, select, shutil, signal, socket, subprocess, sys, tempfile, threading, time, traceback, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.dirname(HERE)
ACT = os.path.join(CORE, 'conformance-act')
sys.path.insert(0, CORE)
import real, ref   # the journal and the folder are also tested directly, for speed

ARGS = argparse.ArgumentParser()
ARGS.add_argument('--seed', type=int, default=1)
ARGS.add_argument('--kills', type=int, default=120)
ARGS.add_argument('--native', type=os.path.abspath)
ARGS.add_argument('tests', nargs='*')
ARGS = ARGS.parse_args()
RND = random.Random(ARGS.seed)
BOOK = open(os.path.join(HERE, 'book.mlt'), encoding='utf-8').read()
RELAY = '''(data State (State (id int) (tick bool)))
(fn cut ((s seq) (from int)) seq (ensures true) (loop i from (- (len s) 1) ((out "")) (next (push out (at s i)))))
(fn ok ((s seq)) seq (ensures true) (loop i 0 (- (len s) 1) ((out "200 text\\0a")) (next (push out (at s i)))))
(fn same ((a seq) (b seq)) bool (ensures true) (= (compare a b) 0))
(fn start () State (ensures true) (State (id 0) (tick false)))
(fn turn ((st State) (ev Event) (g gate) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check r body (> (len r) 7) (let s (cut r 7)
      (if (same s "never") st
        (if (same s "tick") (State (id id) (tick true))
          (let t (do out ask (do g actor "relay") 7 s "ping" 700) (State (id id) (tick false)))))) st))
    ((Answer tag got) (match got
      ((Ok b) (check s b true (let r (do out reply (get st id) (ok s)) st) st))
      ((Err f) (let r (do out reply (get st id) (ok (get f what))) st))))
    ((Tick _) (if (get st tick) (let r (do out reply (get st id) "200 text\\0aticked") st) st))))
'''


def files_main(body):
    return f'(fn main ((disk files) (by actor)) (res int) (ensures true) {body})\n'


MADE = tempfile.TemporaryDirectory()


def native(program):
    """The executable that the compiler makes of a program, made once for each text."""
    text = load(program)
    exe = os.path.join(MADE.name, hashlib.sha256(text).hexdigest()[:20])
    if not os.path.exists(exe):
        r = subprocess.run([ARGS.native], input=text, capture_output=True, timeout=120)
        expect((r.returncode, r.stderr), (0, b''))
        save(exe, r.stdout)
        os.chmod(exe, 0o755)
    return exe


def stops(said, what):
    """How often the text says that a round stopped so."""
    return said.count('stop\n') if ARGS.native else said.count('what: ' + what)


def command(*args):
    if ARGS.native and '--root' not in args and '--test' not in args:
        return [native(args[-1]), *args[:-1]]
    return [sys.executable, os.path.join(CORE, 'ref.py'), *args]


def run(*args, **more):
    r = subprocess.run(command(*args), stdin=subprocess.DEVNULL, capture_output=True, timeout=60, **more)
    return r.returncode, r.stdout.decode(), r.stderr.decode()


def expect(got, want):
    if got != want:
        raise AssertionError(f'got {got!r}\n  want {want!r}')


def save(name, data):
    with open(name, 'wb') as f:
        f.write(data if isinstance(data, bytes) else data.encode())
    return name


def load(name):
    with open(name, 'rb') as f:
        return f.read()


class Service:
    def __init__(self, program, *args, grants=('g=gate', 'out=0'), **more):
        self.err = tempfile.TemporaryFile()
        self.p = subprocess.Popen(command(*[x for g in grants for x in ('--grant', g)], *args, program),
                                  stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=self.err, **more)
        line = self.p.stdout.readline().decode()
        if not line.startswith('ready 127.0.0.1:'):
            raise AssertionError(f'the service did not open: {self.said()}')
        self.port = int(line.split(':')[1])

    def said(self):
        self.err.seek(0)
        return self.err.read().decode()

    def ask(self, body, method='POST', path='/', headers={}):
        c = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            c.request(method, path, body, headers)
            r = c.getresponse()
            return r.status, r.read()
        finally:
            c.close()

    def raw(self, *parts, pause=0):
        """Send bytes as they are and give all that comes back."""
        with socket.create_connection(('127.0.0.1', self.port), timeout=10) as c:
            try:
                for p in parts:
                    c.sendall(p)
                    time.sleep(pause)
                got = b''
                while more := c.recv(65536):
                    got += more
                return got
            except (BrokenPipeError, ConnectionResetError):
                return b''

    def end(self, sig=signal.SIGTERM):
        self.p.send_signal(sig)
        code = self.p.wait(30)
        self.p.stdout.close()
        return code


def entries(path):
    """The entries of a journal that nobody has open, without owner and time."""
    return [(e[0],) + e[4:] for e in real.entries_of(load(path))[0]]


# ---------- the example programs ----------

def t_note_service(d):
    """example: note service"""
    program = os.path.join(ACT, 't-example-note-service.mlt')
    before = real.now()
    s = Service(program, '--grant', f'db={d}/j')
    expect(s.ask(b'milk'), (200, b'saved'))
    expect(s.ask(b''), (400, b'bad request'))
    expect(s.ask(bytes(range(256))), (200, b'saved'))
    expect(s.ask(b'milk', path='/x'), (400, b'bad request'))
    expect(s.end(), 0)
    got = real.entries_of(load(d + '/j'))[0]
    expect([e[:2] + e[3:] for e in got], [('Added', 1, b'guest', b'turn', b'note', b'milk'), ('Added', 2, b'guest', b'turn', b'note', bytes(range(256)))])
    assert before <= got[0][2] <= got[1][2] <= real.now()


def t_copy(d):
    """example: file copy, and the log of the runner"""
    program = os.path.join(ACT, 't-example-copy.mlt')
    os.makedirs(d + '/box/in')
    save(d + '/box/in/a.txt', b'hello\0\xff')
    args = ('--grant', f'disk={d}/box', '--grant', 'by=mali', '--log', d + '/log', program)
    expect(run(*args), (0, '', ''))
    expect(load(d + '/box/out/a.txt'), b'hello\0\xff')
    expect(run(*args), (2, '', 'already there'))
    expect(os.listdir(d + '/box/out'), ['a.txt'])
    who = real.entries_of(load(d + '/log'))[0]
    expect([(e[3], e[4], e[5], e[6]) for e in who],
           [(b'mali', b'copy', t, b'disk:out/a.txt') for t in (b'create', b'create ok', b'create', b'create failed 2')])


def t_orders(d):
    """example: order service, closed and opened between the requests"""
    program = os.path.join(ACT, 't-example-orders.mlt')
    for body, want in ((b'm1+500', b'ok'), (b's1-1', b'not your order'), (b'x9+700', b'who are you'), (b'm1+0', b'bad amount'),
                       (b's1+20', b'ok'), (b'm1-1', b'ok'), (b'm1-1', b'no such order')):
        s = Service(program, '--grant', f'db={d}/j')
        expect(s.ask(body), (200 if want == b'ok' else 400, want))
        s.end()
    expect(entries(d + '/j'), [('Added', b'place', b'order', b'500'), ('Added', b'place', b'order', b'20'), ('Added', b'cancel', b'cancel', b'1')])


# ---------- grants ----------

def t_grants(d):
    """grants: missing, unknown, wrong"""
    copy, note = (os.path.join(ACT, f't-example-{n}.mlt') for n in ('copy', 'note-service'))
    box = d + '/box'
    os.mkdir(box)

    def refused(what, word, *args):
        code, out, err = run(*args)
        expect((code, out, err.split('\n')[:2]), (3, '', ['limit', 'what: ' + what]))
        assert word in err, err
        expect(sorted(os.listdir(d)), before)

    before = ['box']
    full = ['--grant', f'disk={box}', '--grant', 'by=mali', '--log', d + '/log']
    refused('grant-missing' if ARGS.native else 'direct-run-not-supported', '', copy)
    for i, word in ((0, '--grant disk=DIR'), (2, '--grant by=WHO'), (4, '--log FILE')):
        refused('grant-missing', 'want: ' + word, *full[:i], *full[i + 2:], copy)
    refused('grant-missing', '--grant db=FILE', '--grant', 'g=gate', '--grant', 'out=0', note)
    refused('grant-unknown', 'no web', *full, '--grant', 'web=http://a/', copy)
    refused('grant-bad', 'more than once', *full, '--grant', 'by=x', copy)
    refused('grant-bad', 'empty', '--grant', f'disk={box}', '--grant', 'by=', '--log', d + '/log', copy)
    refused('grant-bad', 'not a folder', '--grant', f'disk={d}/no', '--grant', 'by=x', '--log', d + '/log', copy)
    refused('grant-bad', 'outside every granted folder', '--grant', f'disk={box}', '--grant', 'by=x', '--log', box + '/log', copy)
    refused('grant-bad', 'outside every granted folder', '--grant', f'disk={d}', '--grant', 'by=x', '--log', box + '/log', copy)
    os.chmod(box, 0)
    code, out, err = run(*full, copy)
    os.chmod(box, 0o700)
    expect((code, out, err.split('\n')[1]), (3, '', 'what: grant-bad'))
    os.unlink(d + '/log'), os.unlink(d + '/log.lock')
    if ARGS.native:   # tests/native-act.py has the tests of net
        return
    web = save(d + '/web.mlt', '(fn main ((web net) (by actor)) (res int) (ensures true) (try a (do web fetch by "http://a/" "" 1) (Ok 0)))')
    before = ['box', 'web.mlt']
    for bad in ('http://a', 'http://', 'http://u@a/', 'http://a/x/', 'ftp://a/', 'file:///', '*'):
        refused('grant-bad', 'http://HOST/', '--grant', 'web=' + bad, '--grant', 'by=x', web)


def t_log_asked(d):
    """grants: --log only for a program that can create or replace, and no file of it without"""
    os.mkdir(d + '/box')
    save(d + '/box/a.txt', b'hello')
    late = '(fn save ((disk files) (by actor)) (res int) (ensures true) (do disk {} by "a.txt" "x"))\n'
    test = '(test writes ((disk (fake files (empty (map seq seq))))) (match (do disk create (fake actor "me") "b" "x") ((Ok n) (= n 1)) ((Err f) false)))\n'
    grants = ('--grant', f'disk={d}/box', '--grant', 'by=x')
    for name, more, must in (('read', '', False), ('test', test, False), ('create', late.format('create'), True), ('replace', late.format('replace'), True)):
        p = save(f'{d}/{name}.mlt', files_main('(try a (do disk read "a.txt") (Ok 0))') + more)
        before = sorted(os.listdir(d))
        code, out, err = run(*grants, p)
        expect((name, code, out, err.split('\n')[:2]), (name, 3, '', ['limit', 'what: grant-missing']) if must else (name, 0, '', ['']))
        assert not must or 'not granted: --log FILE\nwant: --log FILE\n' in err, err
        expect(sorted(os.listdir(d)), before)
        expect(run(*grants, '--log', f'{d}/{name}.log', p), (0, '', ''))
        expect(real.entries_of(load(f'{d}/{name}.log'))[0], [])
    turn = '(fn turn ((n int) (ev Event) (out post)) int (ensures true) (match ev ((Request id body) (let r (do out reply id "200 text\\0ahi") n)) ((Answer tag got) (match got ((Ok b) n) ((Err f) n))) ((Tick _) n)))\n'
    for name, more, must in (('s-read', '', False), ('s-create', late.format('create'), True)):   # files of start
        p = save(f'{d}/{name}.mlt', '(fn start ((disk files)) (res int) (ensures true) (try a (do disk read "a.txt") (Ok 0)))\n' + more + turn)
        before = sorted(os.listdir(d))
        if must:
            expect(run(*grants[:2], '--grant', 'out=0', p)[2].split('\n')[1], 'what: grant-missing')
        else:
            s = Service(p, grants=(f'disk={d}/box', 'out=0'))
            expect(s.ask(b''), (200, b'hi'))
            expect(s.end(), 0)
        expect(sorted(os.listdir(d)), before)


def t_main_ends(d):
    """main: Ok, Err, stop, and a round that is dropped"""
    head = '(fn main ((db store) (n random) (c clock) (by actor)) (res int) (ensures true) '
    grants = ['--grant', f'db={d}/j', '--grant', 'n=random', '--grant', 'c=clock', '--grant', 'by=mali']
    write = '(try a (do db append by "t" (do n bytes 20)) '
    expect(run(*grants, save(d + '/ok.mlt', head + write + '(Ok (- (do c now) 1700000000000))))')), (0, '', ''))
    expect(run(*grants, save(d + '/err.mlt', head + write + '(Err int (Fault (code 100) (what "no luck")))))')), (2, '', 'no luck'))
    code, out, err = run(*grants, save(d + '/stop.mlt', head + write + '(Ok (/ 1 (- a a)))))'))
    expect((code, out, stops(err, 'divide-by-zero')), (1, '', 1))
    code, out, err = run(*grants, save(d + '/wide.mlt', head + write + '(Err int (Fault (code 100) (what (push "" 256))))))'))
    expect((code, out, stops(err, 'not-a-byte')), (1, '', 1))
    code, out, err = (2, 'reject', '') if ARGS.native else run(*grants, save(d + '/bad.mlt', head + '(Ok x)))'))
    expect((code, out.split('\n')[0], err), (2, 'reject', ''))
    got = entries(d + '/j')
    expect((len(got), len(got[0][3])), (1, 20))


# ---------- files ----------

def t_escape(d):
    """files: links and .. do not lead out"""
    os.makedirs(d + '/box/sub')
    os.mkdir(d + '/out')
    save(d + '/out/secret', 'secret')
    save(d + '/box/mine', 'mine')
    os.symlink('../out', d + '/box/dir')
    os.symlink('../out/secret', d + '/box/file')
    os.symlink('mine', d + '/box/near')
    os.symlink('../out/new', d + '/box/hanging')
    os.mkfifo(d + '/box/pipe')
    here = os.getcwd()
    os.chdir(d + '/box')   # the name of a socket must be short
    with socket.socket(socket.AF_UNIX) as c:
        c.bind('socket')
    os.chdir(here)
    paths = {'../out/secret': 3, 'sub/../../out/secret': 3, '/etc/hosts': 3, 'dir/secret': 3, 'file': 3, 'near': 3, 'hanging': 3, 'dir': 3, 'pipe': 3, 'socket': 3}
    for path, code in paths.items():
        for verb in (f'read "{path}"', f'list "{path}"', f'create by "{path}" "x"', f'replace by "{path}" "x"'):
            want = {'list': 1, 'create': 2}.get(verb.split()[0], code) if path in ('pipe', 'socket') else code
            name = save(d + '/p.mlt', files_main(f'(try a (do disk {verb}) (Ok 0))'))
            got = run('--grant', f'disk={d}/box', '--grant', 'by=x', '--log', d + '/log', name)
            if got != (2, '', ref.FAULTS[want]):
                raise AssertionError(f'{verb}: {got}, want {ref.FAULTS[want]}')
    expect(sorted(os.listdir(d + '/out')), ['secret'])
    expect(load(d + '/out/secret'), b'secret')
    expect(load(d + '/box/mine'), b'mine')


def world(d, folder):
    return real.RealFiles('disk', folder, real.RealStore(d + '/log'))


def code_of(f, *args):
    try:
        return f(*args)
    except ref.Fail as e:
        return e.args[0]


def t_files(d):
    """files: each verb, as the fake does it"""
    os.mkdir(d + '/box')
    r, f = world(d, d + '/box'), ref.FakeFiles({})
    steps = [('create', b'', b'm', b'a/b/c', b'1'), ('create', b'', b'm', b'a/b/c', b'2'), ('create', b'', b'm', b'a/b', b'2'), ('create', b'', b'm', b'a/b/c/d', b'2'),
             ('create', b'a/', b'm', b'd', b''), ('list', b'', b''), ('list', b'', b'a'), ('list', b'a/', b''), ('list', b'a/', b'b'), ('list', b'no/', b''), ('list', b'', b'a/d'),
             ('read', b'', b'a/b/c'), ('read', b'a/b/', b'c'), ('read', b'', b'a'), ('read', b'', b'a/b/c/d'), ('read', b'', b'no'), ('replace', b'', b'm', b'a/b/c', b'333'),
             ('replace', b'', b'm', b'a/b', b'3'), ('replace', b'', b'm', b'no', b'3'), ('replace', b'', b'm', b'no/no', b'3'), ('read', b'', b'a/b/c'), ('read', b'', b'A/b/c'),
             ('read', b'', b'a/b/C'), ('replace', b'', b'm', b'a/b/C', b'3'), ('read', b'', b'a//b'), ('create', b'', b'm', b'a/./b', b''), ('create', b'', b'm', 'ชื่อ'.encode(), b'x'), ('list', b'', b'')]
    for verb, *args in steps:
        got, want = (code_of(getattr(w, verb), b'fn', *args) for w in (r, f))
        if got != want:
            raise AssertionError(f'{verb} {args}: {got}, the fake gives {want}')
    for path in (b'n' * 300, b'a/' + b'n' * 300, b'no/' + b'n' * 300, b'n' * 300 + b'/x'):   # too long for the disk
        for verb, *args in (('read', path), ('list', path), ('create', b'm', path, b'x'), ('replace', b'm', path, b'x')):
            expect((path[:4], verb, code_of(getattr(r, verb), b'fn', b'', *args)), (path[:4], verb, 3))
    assert not os.path.exists(d + '/box/no')
    os.chmod(d + '/box/a/b/c', 0o640)
    expect(r.replace(b'fn', b'', b'm', b'a/b/c', b'4'), 1)
    expect(os.stat(d + '/box/a/b/c').st_mode & 0o777, 0o640)
    expect(sorted(os.listdir(d + '/box/a/b')), ['c'])


def t_swapped(d):
    """files: a folder that turns into a link while it is used"""
    for n in ('box', 'box/real', 'out'):
        os.mkdir(d + '/' + n)
    save(d + '/box/real/x', 'inside')
    save(d + '/out/x', 'secret')
    os.symlink('../out', d + '/box/link')
    os.rename(d + '/box/real', d + '/box/now')
    going = [True]

    def swap():
        while going[0]:
            for a, b in (('now', 'real'), ('link', 'now'), ('now', 'link'), ('real', 'now')):
                if a == 'link' and os.path.isdir(d + '/box/now'):   # create made the folder that was missing for a moment
                    os.rename(d + '/box/now', f'{d}/box/made{time.monotonic_ns()}')
                try:
                    os.rename(f'{d}/box/{a}', f'{d}/box/{b}')
                except OSError:   # the same, just now
                    os.rename(d + '/box/now', f'{d}/box/made{time.monotonic_ns()}')
                    os.rename(f'{d}/box/{a}', f'{d}/box/{b}')
    t = threading.Thread(target=swap)
    t.start()
    try:
        r, seen, k, end = world(d, d + '/box'), set(), 0, time.monotonic() + 4
        while time.monotonic() < end:
            k += 1
            seen.add(code_of(r.read, b'fn', b'', b'now/x'))
            if k % 5 == 0:
                code_of(r.create, b'fn', b'', b'm', b'now/%d' % k, b'')
                code_of(r.replace, b'fn', b'', b'm', b'now/x', b'inside')
    finally:
        going[0] = False
        t.join()
    assert b'inside' in seen and 3 in seen and seen <= {b'inside', 1, 2, 3, 6}, seen
    expect(os.listdir(d + '/out'), ['x'])
    expect(load(d + '/out/x'), b'secret')


def t_log_refused(d):
    """files: no change when the log cannot be written"""
    os.mkdir(d + '/box')
    r = world(d, d + '/box')
    r.book.journal.lost = True
    expect(code_of(r.create, b'fn', b'', b'm', b'a', b'x'), 6)
    expect(os.listdir(d + '/box'), [])


# ---------- the journal ----------

def sample(path):
    """A small journal with every kind of entry. Returns where each round ends and the entries at that point."""
    s = real.RealStore(path)
    ends = [(s.journal.end, [])]

    def done():
        assert s.keep()
        ends.append((s.journal.end, list(s.entries)))
        s.begin()
    for i in range(3):
        s.append(b'f', b'', b'mali', b't', b'text %d' % i)
    done()
    s.erase(b'f', b'', b'boss', 2)
    done()
    del ends[:2]   # the erase wrote a new file, so there is one round again
    s.append(b'f', b'', b'mali', b'', b'')
    s.save(b'f', b'', b'mali', b'state')
    done()
    s.append(b'g', b'', b'mali', b't', bytes(20))
    done()
    os.close(s.journal.fd)
    os.close(s.journal.lock)
    return ends


def t_layout(d):
    """journal: the bytes that the specification shows"""
    entry = ('Added', 1, 1000, b'mali', b'main', b'note', b'milk')
    got = (real.HEAD + real.group([entry])).hex(' ')
    text = open(os.path.join(os.path.dirname(CORE), 'docs', '03-core-spec.md'), encoding='utf-8').read()
    shown = ' '.join(l.split('  ')[0] for l in text.split('```journal\n')[1].split('```')[0].strip().split('\n'))
    expect(shown, got)


def t_every_byte(d):
    """journal: cut and changed at every byte"""
    ends = sample(d + '/j')
    good = load(d + '/j')
    expect(ends[-1][0], len(good))
    expect(real.entries_of(good), (ends[-1][1], len(good)))
    changed = 0
    for i in range(len(good)):
        for v in {good[i] ^ 1 << b for b in range(8)} | {0, 255} - {good[i]}:
            try:
                got = real.entries_of(good[:i] + bytes([v]) + good[i + 1:])
            except real.Damaged as e:
                changed += 1
                assert e.args[0] <= i, (i, e)
                continue
            raise AssertionError(f'byte {i} = {v} opened as {got}')
    for i in range(len(good) + 1):
        cut = save(f'{d}/c{i}', good[:i])
        try:
            s = real.RealStore(cut)
        except real.Damaged as e:
            expect((i < 8, e.args[0]), (True, 0))
            expect(load(cut), good[:i])
            continue
        end, want = [x for x in ends + [(8, [])] * (i < ends[0][0]) if x[0] <= i][-1]
        expect((s.entries, os.path.getsize(cut)), (want, end))
        s.append(b'f', b'', b'who', b't', b'later')
        assert s.keep()
        expect(real.entries_of(load(cut))[0], s.entries)
        os.close(s.journal.fd)
        os.close(s.journal.lock)
    for tail in (bytes(40), real.group([('Saved', len(ends[-1][1]) + 1, 1, b'a', b'b')])[:-8] + bytes(8)):   # room without the bytes
        expect(real.entries_of(good + tail), (ends[-1][1], len(good)))
    for tail in (good[8:], b'x' * 40):   # rounds written twice, and other bytes
        try:
            real.entries_of(good + tail)
        except real.Damaged:
            continue
        raise AssertionError('opened with a wrong tail')
    save(d + '/bad', good[:30] + b'?' + good[31:])
    code, out, err = run('--grant', f'db={d}/bad', '--grant', 'g=gate', '--grant', 'out=0', save(d + '/b.mlt', BOOK))
    expect((code, out, err.split('\n')[1:3]), (3, '', ['what: journal-damaged', f'where: {d}/bad byte 20']))
    expect(load(d + '/bad'), good[:30] + b'?' + good[31:])
    return f'{changed} changes refused, {len(good) + 1} cuts'


def t_two_writers(d):
    """journal: one writer at a time"""
    program = save(d + '/b.mlt', BOOK)
    s = Service(program, '--grant', f'db={d}/j')
    for _ in range(2):   # the second time after an erase, which puts a new file there
        os.path.exists(d + '/l') or os.symlink('j', d + '/l')
        for name in ('j', 'l'):
            code, out, err = run('--grant', f'db={d}/{name}', '--grant', 'g=gate', '--grant', 'out=0', program)
            expect((code, err.split('\n')[1]), (3, 'what: journal-busy'))
        s.ask(b'ax')
        s.ask(b'e1')
    s.end()
    Service(program, '--grant', f'db={d}/l').end()
    assert os.path.islink(d + '/l')


def refused(program, path):
    """What the report says of a journal that does not open."""
    code, out, err = run('--grant', f'db={path}', '--grant', 'g=gate', '--grant', 'out=0', program)
    expect((code, out), (3, ''))
    return err.split('\n')[1]


def t_names_beside(d):
    """journal: the files beside a journal, and no journal under their names"""
    program = save(d + '/b.mlt', BOOK)
    os.mkdir(d + '/x')
    os.symlink('j.rewrite', d + '/x/link')
    for name in ('j.rewrite', 'j.lock', 'j.REWRITE', 'link'):
        expect((name, refused(program, f'{d}/x/{name}')), (name, 'what: grant-bad'))
    os.mkdir(d + '/box')
    p = save(d + '/f.mlt', files_main('(Ok 0)'))
    code, _, err = run('--grant', f'disk={d}/box', '--grant', 'by=x', '--log', d + '/x/log.rewrite', p)
    expect((code, err.split('\n')[1]), (3, 'what: grant-bad'))
    expect(os.listdir(d + '/x'), ['link'])
    s = Service(program, '--grant', f'db={d}/x/j.new')   # an ordinary name
    s.ask(b'aone')
    Service(program, '--grant', f'db={d}/x/j').end()
    s.ask(b'atwo')
    s.end()
    expect(len(entries(d + '/x/j.new')), 6)
    save(d + '/x/j.rewrite', b'left')
    s = Service(program, '--grant', f'db={d}/x/j.new')
    expect((s.end(), load(d + '/x/j.rewrite')), (0, b'left'))   # that of another journal
    good = load(d + '/x/j')
    save(d + '/x/j', b'notes')
    expect((refused(program, d + '/x/j'), load(d + '/x/j.rewrite')), ('what: journal-damaged', b'left'))
    os.unlink(d + '/x/j')
    expect((refused(program, d + '/x/j'), load(d + '/x/j.rewrite'), os.path.exists(d + '/x/j')), ('what: grant-bad', b'left', False))
    save(d + '/x/j', good)
    Service(program, '--grant', f'db={d}/x/j').end()
    assert not os.path.exists(d + '/x/j.rewrite')


def t_hard_links(d):
    """journal: a file with two names is refused, and nothing is erased while it has them"""
    program = save(d + '/b.mlt', BOOK)
    s = Service(program, '--grant', f'db={d}/j')
    s.ask(b'aSECRET')
    os.link(d + '/j', d + '/k')
    before = load(d + '/j')
    expect(s.ask(b'e1'), (500, b'failed'))
    expect((load(d + '/j'), sorted(os.listdir(d))), (before, ['b.mlt', 'j', 'j.lock', 'k']))
    assert 'hard links' in s.said()
    for name in 'jk':
        expect(refused(program, f'{d}/{name}'), 'what: journal-busy' if name == 'j' else 'what: grant-bad')
    os.unlink(d + '/k')
    for n in (1, 2, 3):
        expect(s.ask(b'e%d' % n)[0], 200)
    s.end()
    assert b'SECRET' not in load(d + '/j')
    os.link(d + '/j', d + '/k')
    save(d + '/j.rewrite', b'left')
    before = load(d + '/j')
    expect([refused(program, f'{d}/{name}') for name in 'jk'], ['what: grant-bad'] * 2)
    expect((load(d + '/j'), load(d + '/j.rewrite')), (before, b'left'))


class Model:
    """What the journal of book.mlt must hold."""
    def __init__(self):
        self.all = []

    def after(self, op):
        new = Model()
        new.all = list(self.all)
        if op[:1] == b'a':
            new.all += [('Added', b'three', t, op[1:]) for t in (b'1', b'2', b'3')]
        elif op == b's':
            new.all.append(('Saved', self.state()))
        elif op[:1] == b'e':
            n = int(op[1:])
            if 1 <= n <= len(new.all) and new.all[n - 1][0] != 'Erased':
                new.all = [('Erased',) if i == n or e[0] == 'Saved' else e for i, e in enumerate(new.all, 1)]
        return new

    def state(self):
        return b''.join(e[2] + e[3] for e in self.all if e[0] == 'Added')


def t_kill(d):
    """journal: kill -9 while writing"""
    program = save(d + '/b.mlt', BOOK)
    count = {'answered rounds': 0, 'kept without an answer': 0, 'not kept': 0}
    model, serial = Model(), 0
    for k in range(ARGS.kills):
        if k % 15 == 0:   # start again, so that the state stays small
            model, path = Model(), f'{d}/j{k}'
        s = Service(program, '--grant', f'db={path}')
        expect(s.ask(b'q'), (200, model.state()))
        killer = threading.Timer(RND.uniform(0.001, 0.12), lambda: s.p.send_signal(signal.SIGKILL))
        killer.start()
        while True:
            serial += 1
            op = RND.choice([b'a%d;' % serial * RND.choice((1, 30))] * 5 + [b's'] + [b'e%d' % RND.randint(1, max(1, len(model.all)))] * 3)
            try:
                status, body = s.ask(op)
            except (OSError, http.client.HTTPException):
                break
            expect(status, 200)
            model = model.after(op)
            count['answered rounds'] += 1
        killer.join()
        s.p.wait()
        s.p.stdout.close()
        got = entries(path)
        if got == model.all:
            count['not kept'] += 1
        else:
            model = model.after(op)
            expect(got, model.all)
            count['kept without an answer'] += 1
    return f'{ARGS.kills} kills, ' + ', '.join(f'{v} {k}' for k, v in count.items())


def t_disk_full(d):
    """journal: the disk refuses to write"""
    def limit():
        resource.setrlimit(resource.RLIMIT_FSIZE, (2000, 2000))
    s = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/j', preexec_fn=limit)
    model, refused = Model(), 0
    for i in range(12):
        size = os.path.getsize(d + '/j')
        op = b'a%d' % i + b'x' * RND.choice((1, 100))
        got = s.ask(op)
        if got[0] == 200:
            model = model.after(op)
            expect(got[1], model.state())
        else:
            refused += 1
            expect((got, os.path.getsize(d + '/j')), ((500, b'failed'), size))
        expect(s.ask(b'q'), (200, model.state()))
    assert refused and 'the round was not written: ' in s.said()
    s.end()
    expect(entries(d + '/j'), model.all)
    main = save(d + '/m.mlt', '(fn main ((db store) (by actor)) (res int) (ensures true) (try a (do db append by "t" "%s") (Ok 0)))' % ('x' * 3000))
    expect(run('--grant', f'db={d}/j', '--grant', 'by=x', main, preexec_fn=limit), (2, '', 'cut off'))
    expect(entries(d + '/j'), model.all)
    os.mkdir(d + '/x')   # erase writes a new file, which a folder that takes no names refuses
    s, model = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/x/j'), Model().after(b'a1').after(b's')
    s.ask(b'a1'), s.ask(b's')
    held = load(d + '/x/j')
    os.chmod(d + '/x', 0o500)
    expect(s.ask(b'e1'), (500, b'failed'))
    expect((load(d + '/x/j'), s.ask(b'q')), (held, (200, model.state())))
    model = model.after(b'a2')
    expect(s.ask(b'a2'), (200, model.state()))
    os.chmod(d + '/x', 0o700)
    model = model.after(b'e1')
    expect(s.ask(b'e1'), (200, model.state()))
    s.end()
    expect(entries(d + '/x/j'), model.all)
    return f'{refused} of 12 rounds refused'


def t_replay(d):
    """journal: the same state with and without the saved state"""
    with_, without = save(d + '/b.mlt', BOOK), save(d + '/w.mlt', BOOK.replace('(const FROM_SAVED true)', '(const FROM_SAVED false)'))
    model = Model()
    for k in range(12):
        s = Service(with_, '--grant', f'db={d}/j')
        for _ in range(8):
            op = RND.choice([b'a%d;' % RND.randint(0, 999)] * 4 + [b's'] * 2 + [b'e%d' % RND.randint(1, 9)])
            expect(s.ask(op)[0], 200)
            model = model.after(op)
        s.end()
        for program in (with_, without):
            s = Service(program, '--grant', f'db={d}/j')
            expect(s.ask(b'q'), (200, model.state()))
            s.end()


def t_erased(d):
    """journal: erased text is in no file, and the trace is left"""
    os.mkdir(d + '/x')
    program = save(d + '/b.mlt', BOOK)
    s = Service(program, '--grant', f'db={d}/x/j')
    for op in (b'akeep', b'aSECRET', b's'):
        s.ask(op)
    time_ = real.entries_of(load(d + '/x/j'))[0][3][2]
    for n in (4, 5, 6):
        s.ask(b'e%d' % n)
    s.end()
    for name in os.listdir(d + '/x'):
        assert b'SECRET' not in load(f'{d}/x/{name}'), name
    got = real.entries_of(load(d + '/x/j'))[0]
    expect([(e[0], e[1], e[3]) for e in got[3:]], [('Erased', n, b'tester') for n in (4, 5, 6, 7)])
    assert all(len(e) == 4 and e[2] >= time_ for e in got[3:])
    save(d + '/x/j.rewrite', b'SECRET left by a killed writer')
    Service(program, '--grant', f'db={d}/x/j').end()
    expect(sorted(os.listdir(d + '/x')), ['j', 'j.lock'])


# ---------- the service and the network ----------

def t_limits(d):
    """service: what it refuses, and rounds that stop or take too long"""
    s = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/j', '--most', '1000', '--wait', '700')
    for want, args in ((405, (b'q', 'PATCH')), (405, (None, 'OPTIONS')), (413, (b'q' * 1001,)), (411, (iter([b'q']),)),
                       (411, (b'q', 'POST', '/', {'Content-Length': '-1'}))):
        expect(s.ask(*args), (want, b'failed'))
    expect(s.ask(None, 'HEAD'), (405, b''))
    expect(s.ask(b'q' * 1000), (200, b''))
    expect(s.ask(b'f1'), (500, b'failed'))   # stops after three appends
    expect(s.ask(b'w'), (500, b'failed'))
    expect(s.ask(b'q'), (200, b''))
    with socket.create_connection(('127.0.0.1', s.port)) as c:   # half a request, then silence
        c.sendall(b'POST / HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nContent-Length: 5\r\n\r\nab' % s.port)
        expect(s.ask(b'a1'), (200, b'112131'))
        c.settimeout(5)
        expect(c.recv(100), b'')
    assert stops(s.said(), 'divide-by-zero') and stops(s.said(), 'out-of-time')
    got = []
    ts = [threading.Thread(target=lambda: got.append(s.ask(b'a2')[0])) for _ in range(20)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    expect((got, s.end(signal.SIGINT)), ([200] * 20, 0))
    expect(len(entries(d + '/j')), 63)


def t_stopping(d):
    """service: SIGTERM lets the running round end and runs no other"""
    turns = 4000000000 if ARGS.native else 0   # for an executable the long text alone is no work
    slow = BOOK.replace('append who "1" s', f'append who (if (< (loop i 1 (if (> (len s) 1000) {turns} 0) ((x 0)) (next (band (+ x i) 1023))) 0) "0" "1") s')
    s, got = Service(save(d + '/b.mlt', slow), '--grant', f'db={d}/j', '--wait', '30000'), {}
    ts = [threading.Thread(target=lambda op=op: got.update({op[:2]: s.ask(op)[0]})) for op in (b'aR' + b'x' * 300000, b'a1', b'a2', b's3')]
    for t in ts:
        t.start()
        time.sleep(.2)
    expect(got, {})   # the first one still runs
    code = s.end()
    for t in ts:
        t.join()
    expect((code, got), (0, {b'aR': 200, b'a1': 500, b'a2': 500, b's3': 500}))
    expect([(e[0], e[-1][:2]) for e in entries(d + '/j')], [('Added', b'Rx')] * 3)


ECHO = '''(data State (State (n int)))
(fn start () State (ensures true) (State (n 0)))
(fn turn ((st State) (ev Event) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check s body true (let sent (do out reply id (loop i 0 (- (len s) 1) ((o "200 text\\0a")) (next (push o (at s i))))) (with st (n id))) st))
    ((Answer _ _) st) ((Tick _) st)))
'''


def t_request_form(d):
    """service: what reaches the program: method, path as received, body"""
    s = Service(save(d + '/e.mlt', ECHO), '--most', '3000', grants=('out=0',))
    here = b'Host: 127.0.0.1:%d\r\n' % s.port
    for method in ('GET', 'POST', 'PUT', 'DELETE'):
        expect(s.ask(b'\0\xff\n', method, '/a%20b?x=1&y=%zz'), (200, method.encode() + b' /a%20b?x=1&y=%zz\n\0\xff\n'))
    expect(s.ask(None, 'GET'), (200, b'GET /\n'))
    expect(s.ask(None, 'DELETE', '/1'), (200, b'DELETE /1\n'))
    long = '/' + 'p' * 2047
    expect(s.ask(None, 'GET', long), (200, b'GET ' + long.encode() + b'\n'))
    expect(s.ask(None, 'GET', long + 'p'), (414, b'failed'))
    for target, want in ((b'//a/../b', b'200'), (b'/a|"<>#~!', b'200'), (b'a', b'400'), (b'*', b'400'), (b'http://127.0.0.1/', b'400'), (b'/\xe0\xb8\x81', b'400'),
                         (b'/a b', b'400'), (b' /', b'400'), (b'/\x01', b'400'), (b'/\x7f', b'400'), (b'/' + b'p' * 70000, b'414')):
        got = s.raw(b'GET ' + target + b' HTTP/1.1\r\n' + here + b'\r\n')
        expect((target[:9], got[9:12]), (target[:9], want))
        if want == b'200':
            expect(got.partition(b'\r\n\r\n')[2], b'GET ' + target + b'\n')
    expect(s.raw(b'POST / HTTP/1.1\r\n' + here + b'\r\n')[9:12], b'411')
    expect(s.raw(b'GET / HTTP/1.1\r\n' + here + b'Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n')[9:12], b'411')
    expect((s.said(), s.end()), ('', 0))


def t_header_lines(d):
    """service: a request with a line that is not in the strict form is refused whole"""
    s = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/j')
    host = b'Host: 127.0.0.1:%d\r\n' % s.port

    def code(line, first=b'POST / HTTP/1.1\r\n', end=b'\r\n'):
        got = s.raw(first + host + b'Content-Length: 2\r\n' + line + end + (b'ax' if end else b''))
        assert got.startswith(b'HTTP/1.0 '), (first, line, got)
        return got[9:12]
    hidden = b'Origin: http://evil.example\r\n'
    for line in (b'junk\r\n', b'X : y\r\n', b'X\t: y\r\n', b': y\r\n', b' X: y\r\n', b'\tfolded\r\n', b'X: a\r\n b\r\n', b'X: a\rb\r\n', b'X: a\r\r\n', b'\r\r\n', b'X: a\0b\r\n', b'X\0: a\r\n',
                 b'X(: y\r\n', b'\xe0: y\r\n', b'X: \x7f\r\n', b'X: y\rOrigin: http://evil.example\r\n'):
        for more in (b'', hidden):
            expect((line, code(line + more)), (line, b'400'))
    expect(code(hidden), b'403')
    for first in (b'POST /\r\n', b'GET /\r\n', b'POST / HTTP/x\r\n', b'POST / HTTP/1\r\n', b'GET\r\n', b'POST /\r HTTP/1.1\r\n', b'POST / HTTP/1.1\r\r\n', b'POST / \0HTTP/1.1\r\n', b'\r\n',
                  b'GET HTTP/1.1\r\n', b'GET  HTTP/1.1\r\n', b'GET \xa0 HTTP/1.1\r\n', b'POST / HTTP/0.9\r\n'):
        expect((first, code(b'', first)), (first, b'400'))
    with socket.create_connection(('127.0.0.1', s.port), timeout=5) as c:   # a head that ends before its empty line
        c.sendall(b'GET / HTTP/1.1\r\n' + host)
        c.shutdown(socket.SHUT_WR)
        expect(c.recv(100)[9:12], b'400')
    expect(code(b'X: y\r\n' * 200), b'431')
    expect(code(b'X: ' + b'y' * 70000 + b'\r\n'), b'431')
    expect((s.ask(b'q'), s.said(), entries(d + '/j')), ((200, b''), '', []))
    expect(code(b"x-1!#$%&'*+.^_`|~:y\r\nX:\r\nX: \ta \xe0\r\nX: a\n"), b'200')
    expect((s.end(), len(entries(d + '/j'))), (0, 3))


def t_from_elsewhere(d):
    """service: other hosts and pages of other places are refused without a turn"""
    s = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/j')
    ip, name = f'127.0.0.1:{s.port}', f'localhost:{s.port}'
    good = [{}, {'Host': name}, {'Host': name, 'Origin': 'http://' + name}, {'Origin': 'http://' + ip, 'Sec-Fetch-Site': 'same-origin'}, {'Sec-Fetch-Site': 'none'}]
    bad = [{'Host': h} for h in ('evil.example', f'evil.example:{s.port}', '127.0.0.1', 'localhost', f'127.0.0.1:{s.port + 1}', f'127.0.0.1.evil.example:{s.port}', f'0.0.0.0:{s.port}', f'[::1]:{s.port}', '')]
    bad += [{'Origin': o} for o in ('http://evil.example', 'null', '', 'https://' + ip, 'http://127.0.0.1', f'http://127.0.0.1:{s.port + 1}', 'http://' + name, 'http://' + ip + '/')]
    for method in ('GET', 'POST', 'PUT', 'DELETE'):
        for h in good:
            expect((h, s.ask(b'q', method, '/', h)[0]), (h, 200 if method == 'POST' else 400))   # 400 is the program's own
        for h in bad:
            expect((h, s.ask(b'ax', method, '/', h)), (h, (403, b'failed')))
        cross = s.ask(b'ax', method, '/', {'Sec-Fetch-Site': 'cross-site'})
        expect(cross, (400, b'empty') if method == 'GET' else (403, b'failed'))
    for hosts in (b'', b'Host: %s\r\n' % ip.encode() * 2, b'Host: %s\r\nHost: evil.example\r\n' % ip.encode()):
        expect(s.raw(b'POST / HTTP/1.1\r\n' + hosts + b'Content-Length: 2\r\n\r\nax')[9:12], b'403')
    expect((s.ask(b'q'), s.said(), s.end(), entries(d + '/j')), ((200, b''), '', 0, []))


def t_reply_form(d):
    """service: the reply as code, type and body, and a reply without that form drops the round"""
    s = Service(save(d + '/b.mlt', BOOK), '--grant', f'db={d}/j')
    kinds = {'html': 'text/html; charset=utf-8', 'text': 'text/plain; charset=utf-8', 'json': 'application/json; charset=utf-8', 'css': 'text/css; charset=utf-8',
             'js': 'text/javascript; charset=utf-8', 'svg': 'image/svg+xml; charset=utf-8', 'png': 'image/png'}

    def headers(op):
        got, _, body = s.raw(b'POST / HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nContent-Length: %d\r\n\r\n' % (s.port, len(op)) + op).partition(b'\r\n\r\n')
        first, *rest = got.decode().split('\r\n')
        rest = dict(l.split(': ') for l in rest)
        expect((rest['X-Content-Type-Options'], rest['Cache-Control']), ('nosniff', 'no-store'))
        assert 'Server' not in rest and b'python' not in got.lower(), got
        return int(first.split()[1]), rest['Content-Type'], rest.get('Content-Length'), body
    for n, (kind, want) in enumerate(kinds.items()):
        expect(headers(b'r%d %s\n\0\xff\n' % (200 + n * 60, kind.encode())), (200 + n * 60, want, '3', b'\0\xff\n'))
    for code in (b'204', b'304'):
        expect(headers(b'r' + code + b' text\n'), (int(code), kinds['text'], None, b''))
    model = b'q', s.ask(b'q')
    for bad in (b'', b'saved', b'200 text', b'199 text\n', b'600 text\n', b'200  text\n', b'200 text\r\n', b'200 pdf\n', b'200 text;x\n', b'\n200 text\n', b'204 text\nx', b'304 text\n\n'):
        expect((bad, headers(b'r' + bad)), (bad, (500, kinds['text'], '6', b'failed')))
    expect(s.ask(model[0]), model[1])   # nothing of those rounds was kept
    expect((stops(s.said(), 'requires-false'), s.end(), len(entries(d + '/j'))), (12, 0, 27))
    other = ECHO.replace('(do out reply id (loop', '(if (= id 1) false (do out reply 1 (loop').replace('"200 text\\0a"', '""').replace('(at s i))))', '(at s i)))))')
    s, got = Service(save(d + '/o.mlt', other), '--wait', '5000', grants=('out=0',)), []
    t = threading.Thread(target=lambda: got.append(s.ask(b'')))
    t.start()
    time.sleep(.5)
    start = time.monotonic()
    got.append(s.ask(b''))   # a bad reply to the first request, in the round of the second: both have failed
    t.join()
    expect((got, time.monotonic() - start < 3, s.end()), ([(500, b'failed')] * 2, True, 0))


def t_slow_client(d):
    """service: one time limit for a whole request, however its bytes drip"""
    s = Service(save(d + '/e.mlt', ECHO), '--wait', '1500', grants=('out=0',))
    head = b'POST / HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nContent-Length: 40\r\n\r\n' % s.port
    for parts in ([bytes([c]) for c in head], [head] + [b'x'] * 40, [head[:-2]] + [b'A: b\r\n'] * 40):
        start = time.monotonic()
        expect(s.raw(*parts, pause=.1), b'')
        took = time.monotonic() - start
        assert 1.4 < took < 3, took
    expect(s.raw(head + b'x' * 20, b'x' * 20, pause=.1)[9:12], b'200')
    expect(s.ask(b'later'), (200, b'POST /\nlater'))
    expect(s.end(), 0)


def t_page(d):
    """example: a page in Thai with a form, whose messages are kept"""
    shutil.copy(os.path.join(HERE, 'board.mlt'), d)
    shutil.copytree(os.path.join(os.path.dirname(CORE), 'std'), d + '/std')
    code, program, err = run('--root', d, 'board')
    expect((code, err), (0, ''))
    program = save(d + '/joined', program)
    expect(run('--test', program)[1], 'pass 1 tests, 3 faults\n')
    s = Service(program, '--grant', f'db={d}/j')
    top = load(d + '/board.mlt').decode().split('(const TOP "')[1].split('")')[0]
    assert 'กระดานข้อความ' in top

    def page(*notes):
        return 200, (top + ''.join(f'<li>{html.escape(n)}</li>' for n in notes) + '</ul></html>').encode()
    got = s.raw(b'GET / HTTP/1.1\r\nHost: localhost:%d\r\n\r\n' % s.port).partition(b'\r\n\r\n')
    expect(got[2], page()[1])
    assert b'\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: %d\r\n' % len(page()[1]) in got[0], got[0]
    notes = ['ส้ม 3 กก. + น้ำ 100%', '<script>alert("x")</script>\'&']
    form = {'Content-Type': 'application/x-www-form-urlencoded', 'Origin': f'http://127.0.0.1:{s.port}', 'Sec-Fetch-Site': 'same-origin'}
    for i, n in enumerate(notes):
        expect(s.ask(urllib.parse.urlencode({'note': n}), headers=form), page(*notes[:i + 1]))
    for body in ('note=', 'x=1', 'note=%ff', 'note=%4', 'note=' + 'a' * 601, b'note=\x80'):
        expect(s.ask(body)[0], 400)
    expect(s.ask(None, 'GET', '/no'), (404, 'ไม่มีหน้านี้'.encode()))
    expect(s.ask('note=x', headers={'Origin': 'http://evil.example'}), (403, b'failed'))
    expect((s.said(), s.end()), ('', 0))
    s = Service(program, '--grant', f'db={d}/j')
    expect(s.ask(None, 'GET', '/?a=1'), page(*notes))
    s.end()


class Peer(http.server.BaseHTTPRequestHandler):
    seen = []

    def do_POST(self):
        self.seen.append((self.command, self.path, self.rfile.read(int(self.headers.get('Content-Length', 0)))))
        what = self.path.split('/')[1]
        if what == 'slow':
            time.sleep(3)
        if what == 'drip':
            self.wfile.write(b'HTTP/1.0 200 OK\r\n')
            for _ in range(30):
                time.sleep(.1)
                self.wfile.write(b'A: b\r\n')
        self.send_response(int(what) if what.isdigit() else 200)
        self.send_header('Location', self.server.elsewhere)
        body = b'x' * 5000 if what == 'big' else b'pong'
        self.send_header('Content-Length', str(len(body) + 10 * (what == 'cut')))
        self.end_headers()
        self.wfile.write(body)

    do_GET = do_POST

    def log_message(self, *_):
        pass


def peer(elsewhere='/'):
    s = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Peer)
    s.elsewhere, s.handle_error = elsewhere, lambda *_: None
    threading.Thread(target=s.serve_forever, daemon=True).start()
    return s, f'http://127.0.0.1:{s.server_address[1]}/'


def t_net(d):
    """net and post: fetch, ask, Answer, Tick, and places that are not granted"""
    other, outside = peer()
    server, base = peer(outside + 'stolen')
    with socket.socket() as c:
        c.bind(('127.0.0.1', 0))
        closed = f'http://127.0.0.1:{c.getsockname()[1]}/'
    cases = {'ok': 0, '404': 1, '403': 3, '302': 3, '307': 3, '500': 6, 'slow': 4, 'drip': 4, 'big': 5, 'cut': 6, '../x': 3}
    env = {**os.environ, 'http_proxy': outside}
    del Peer.seen[:]
    for name, code in cases.items():
        p = save(d + '/n.mlt', f'(fn main ((web net) (by actor)) (res int) (ensures true) (try a (do web fetch by "{base}{name}" "ping" 700) (Ok 0)))')
        got = run('--grant', f'web={base}', '--grant', 'by=x', '--most', '4000', p, env=env)
        if got != ((2, '', ref.FAULTS[code]) if code else (0, '', '')):
            raise AssertionError(f'{name}: {got}')
    expect(Peer.seen[0], ('POST', '/ok', b'ping'))
    for host in ('a..b', 'a' * 70 + '.x', 'x.' * 130 + 'x', '[::1.2]'):   # none can be a name, so nothing is asked of the network
        p = save(d + '/n.mlt', f'(fn main ((web net) (by actor)) (res int) (ensures true) (try a (do web fetch by "http://{host}/" "" 700) (Ok 0)))')
        expect((host, run('--grant', f'web=http://{host}/', '--grant', 'by=x', p)), (host, (2, '', 'not found')))
    p = save(d + '/n.mlt', f'(fn main ((web net) (by actor)) (res int) (ensures true) (try a (do (narrow web "{base}v1/") fetch by "a?b=1" "" 700) (Ok 0)))')
    expect(run('--grant', f'web={outside}', '--grant', f'web={base}', '--grant', 'by=x', p), (0, '', ''))
    expect(Peer.seen[-1], ('GET', '/v1/a?b=1', b''))
    n = len(Peer.seen)
    expect(run('--grant', f'web={outside}', '--grant', 'by=x', p), (2, '', 'not allowed'))
    expect(len(Peer.seen), n)
    s = Service(save(d + '/r.mlt', RELAY), '--tick', '150', '--wait', '1500', grants=('g=gate', 'out=0', f'out={base}', f'out={closed}'))
    for body, want in ((base + 'ok', b'pong'), (base + '302', b'not allowed'), (outside + 'ok', b'not allowed'), (base + 'slow', b'timed out'), (closed, b'not found'), ('tick', b'ticked')):
        expect(s.ask(body.encode()), (200, want))
    expect(s.ask(b'never'), (504, b'failed'))
    expect(s.ask(base.encode()), (200, b'pong'))
    expect((s.said(), s.end()), ('', 0))
    expect([x for x in Peer.seen if 'stolen' in x[1]], [])
    server.shutdown(), other.shutdown()


# ---------- term ----------

CHAT = """(fn ended ((got (res raw))) bool (ensures true) (match got ((Ok _) false) ((Err f) (= (get f code) 1))))
(fn answer ((s seq)) seq
  (ensures true)
  (loop i 0 (- (len s) 1) ((out "ได้ยินว่า ")) (next (push out (at s i))) (push out 10)))
(fn main ((me term) (who actor)) (res int)
  (ensures true)
  (try hi (do me say who "ชื่ออะไร> "))
  (loop i 1 1000 ((n hi))
    (let got (do me line who))
    (done (ended got) (Ok n))
    (try text got)
    (try m (do me say who (check s text true (answer s) "")))
    (next (+ n m))
    (Ok n)))"""
WHAT = """(fn digits ((n int)) seq (ensures true) (loop i 0 7 ((out "") (part 10000000)) (next (push out (+ 48 (%% (/ n part) 10))) (/ part 10)) (push out 32)))
(fn main ((me term) (db store) (who actor)) (res int)
  (ensures true)
  (try no (do db append who "t" "x"))
  (loop i 1 %d ((n no))
    (let size (match (do me line who) ((Ok got) (check s got true (len s) 0)) ((Err f) (+ 90000000 (get f code)))))
    (try m (do me say who (digits size)))
    (next m)
    %s))"""
TERM = '--grant', 'me=term', '--grant', 'who=mali'


def talk(d, name, program, *args, **more):
    return subprocess.Popen(command(*TERM, *args, save(f'{d}/{name}.mlt', program)), **{'stdin': subprocess.PIPE, 'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE, 'bufsize': 0, **more})


def heard(p, want):
    """The program says exactly this, and says it now: nothing more is sent before it has come."""
    got = b''
    while len(got) < len(want.encode()):
        assert select.select([p.stdout], [], [], 20)[0], f'nothing more came after {got}'
        more = p.stdout.read(65536)
        assert more, f'the output ended after {got}'
        got += more
    expect(got.decode(), want)


def t_term(d):
    """term: a question and its answer one at a time, Thai, parts of a line, end of input"""
    p = talk(d, 'chat', CHAT)
    heard(p, 'ชื่ออะไร> ')
    for line in ('มะลิ', '', 'tab\t and \r', 'x' * 5000):
        p.stdin.write(line.encode() + b'\n')
        heard(p, f'ได้ยินว่า {line}\n')
    half = 'น้ำ\n'.encode()
    p.stdin.write(half[:4])   # in the middle of a character
    time.sleep(.2)
    expect(select.select([p.stdout], [], [], 0)[0], [])
    p.stdin.write(half[4:] + 'สอง\nสาม\nท้าย'.encode())
    heard(p, 'ได้ยินว่า น้ำ\nได้ยินว่า สอง\nได้ยินว่า สาม\n')
    p.stdin.close()
    p.stdin = None
    out, err = p.communicate(timeout=20)
    expect((p.returncode, out.decode(), err), (0, 'ได้ยินว่า ท้าย\n', b''))
    out, err = (p := talk(d, 'chat', CHAT, stdin=subprocess.DEVNULL)).communicate(timeout=20)
    expect((p.returncode, out.decode(), err), (0, 'ชื่ออะไร> ', b''))


def t_term_lines(d):
    """term: the longest line, longer ones passed over whole whatever --most is, end of input again and again"""
    most = 2 ** 20
    sent = b'a' * most + b'\n' + b'b' * (most + 1) + b'\n' + b'c\n' + b'd' * (3 * most) + b'\n\n' + b'e' * (2 * most)
    p = talk(d, 'what', WHAT % (8, '(Ok n)'), '--grant', f'db={d}/j', '--most', '10')
    out, err = p.communicate(sent, timeout=60)
    expect((p.returncode, out, err), (0, b'01048576 90000005 00000001 90000005 00000000 90000005 90000001 90000001 ', b''))
    expect(len(entries(d + '/j')), 1)


def t_term_ends(d):
    """term: what is said stays when the program stops or ends with Err, a closed output or input is Err and no file is touched"""
    for name, last, code, said in (('stop', '(Ok (/ 1 (- n n)))', 1, None), ('err', '(Err int (Fault (code 100) (what "no luck")))', 2, b'no luck')):
        p = talk(d, name, WHAT % (1, last), '--grant', f'db={d}/{name}')
        out, err = p.communicate(b'abc\n', timeout=20)
        expect((p.returncode, out), (code, b'00000003 '))
        assert err == said if said else stops(err.decode(), 'divide-by-zero') == 1, err
        expect(entries(f'{d}/{name}'), [])
    read, write = os.pipe()
    os.close(read)
    p = talk(d, 'chat', CHAT, stdin=subprocess.DEVNULL, stdout=write)
    os.close(write)
    expect((p.communicate(timeout=20)[1], p.returncode), (b'cut off', 2))
    again = '(fn main ((me term) (who actor)) (res int) (ensures true) (match (do me say who "a") ((Ok n) (Ok n)) ((Err _) (match (do me say who "b") ((Ok n) (Ok n)) ((Err f) (Err int (Fault (code 100) (what (push (get f what) 33)))))))))'
    args = command(*TERM, save(d + '/again.mlt', again))
    got = subprocess.run(['sh', '-c', 'exec "$@" >&-', 'sh', *args], stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=20)
    expect((got.returncode, got.stderr), (2, b'cut off!'))
    args = command(*TERM, '--grant', f'db={d}/shut', save(d + '/what.mlt', WHAT % (2, '(Ok n)')))
    got = subprocess.run(['sh', '-c', 'exec "$@" <&-', 'sh', *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
    expect((got.returncode, got.stdout, got.stderr), (0, b'90000006 90000006 ', b''))
    expect(len(entries(d + '/shut')), 1)
    got = subprocess.run(['sh', '-c', 'exec "$@" >&-', 'sh', *args], stdin=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=20)
    expect((got.returncode, got.stderr), (2, b'cut off'))
    expect(len(entries(d + '/shut')), 1)


def t_term_grants(d):
    """term: grants missing, wrong, twice"""
    chat = save(d + '/chat.mlt', CHAT)
    for what, word, args in (('grant-missing', '--grant me=term', ()), ('grant-bad', 'is stdin', ('--grant', 'me=stdin')), ('grant-bad', 'more than once', ('--grant', 'me=term', '--grant', 'me=term'))):
        code, out, err = run('--grant', 'who=mali', *args, chat)
        expect((code, out, err.split('\n')[:2]), (3, '', ['limit', 'what: ' + what]))
        assert word in err, err


REF_ONLY = 't_files t_swapped t_log_refused t_layout t_every_byte t_net'.split()   # of core/real.py itself, or with net


def main():
    top, bad, tests = os.path.realpath(tempfile.mkdtemp()), 0, [(n, f) for n, f in globals().items() if n.startswith('t_') and (not ARGS.tests or n[2:] in ARGS.tests)]
    tests = [(n, f) for n, f in tests if not ARGS.native or n not in REF_ONLY]
    try:
        for name, f in tests:
            d = os.path.join(top, name)
            os.mkdir(d)
            try:
                more = f(d)
                print('ok  ', f.__doc__ + (f' ({more})' if more else ''), flush=True)
            except Exception:
                bad += 1
                print('FAIL', f.__doc__, '\n' + traceback.format_exc(), flush=True)
    finally:
        shutil.rmtree(top)
    print(f'{len(tests) - bad}/{len(tests)} tests of real runs pass')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
