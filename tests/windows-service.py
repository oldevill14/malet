#!/usr/bin/env python3
"""Services (start and turn) made by mw, on a Windows machine that ssh reaches and that has Python.

Usage: windows-service.py MW HOST FOLDER [PART ...]   FOLDER is there and ours, with / between its parts; everything goes into FOLDER/service.
This file goes to the other machine with the programs and runs the parts there; the journals come back and are read by core/real.py.
One program at a time, each with a time limit; what is left at the end is ended by its number. The parts:
rounds    ticks, a state that grows, a journal over a restart, a round that stops
time      rounds that end by their time: in a loop, in the middle of work with a journal, near their own end
storage   rounds that use up the storage: all 4 GB, and what a job allows
ends      Ctrl-Break, Ctrl-C and a closed window
requests  the raw requests of tests/native-service.py, whole, cut and in pieces, against the answers of core/ref.py
bodies    0 bytes to --most, one more, and clients that go on sending what was refused
clients   many at once, silent ones, slow ones, those that never read, close their half or are gone
flat      thousands of requests, answered, stopped and saved: memory and handles
kill      ended from outside while it answers what is saved, then started again at once on the same port and journal
taken     a port that somebody has, and who listens where
stop      Ctrl-Break with requests in hand, in line and half read
refused   ask and par are a limit (here, without the other machine)
The clients run on that machine: a tunnel would hide how a connection ends."""
import ast, ctypes, os, pickle, random, re, signal, socket, struct, subprocess, sys, tarfile, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
EMPTY = ['idle', 'pieces', 'silent', 'readers', 'ticks', 'first', 'second', 'taken', 'rest', 'late']   # journals of services that save nothing
POST = ['requests', 'bodies', 'clients', 'flat', 'kill', 'taken', 'stop']
PARTS = ['rounds', 'time', 'storage', 'ends', *POST, 'refused']
CHECKING = False   # for flat of tests/native-service.py
# Turn gets no files, so the file plan, which start reads, says what the rounds do: one letter for each 200 ms, the last for ever. A round that goes well adds a row
# to the state and one entry to the journal, which tells the state: how many rows, a number made from all of them, and the number of the entry.
PROGRAM = r'''(data State (State (n int) (began int) (plan seq) (big seq) (rows (seq seq))))
(fn cat ((a seq) (b seq)) seq (ensures true) (loop i 0 (- (len b) 1) ((o a)) (next (push o (at b i)))))
(fn digits ((n int)) seq (requires (>= n 0)) (ensures true)
  (loop k 1 9 ((o "") (p 100000000)) (next (push o (+ 48 (% (/ n p) 10))) (/ (if (> p 10) p 10) 10))))
(fn sum ((rows (seq seq))) int (ensures true)
  (loop i 0 (- (len rows) 1) ((t 0)) (let row (at rows i)) (next (loop k 0 (- (len row) 1) ((u t)) (next (band (+ (* u 31) (at row k)) 0xffffff))))))
(fn worth ((r (res int))) int (ensures true) (match r ((Ok n) 1) ((Err _) 0)))
(fn whole ((big seq)) bool (ensures true) (loop i 0 (- (/ (len big) 1000) 1) ((ok true)) (next (and ok (= (at big (* i 1000)) (* i 7000))))))
(fn start ((box files) (db store) (g gate) (c clock)) (res State) (ensures true)
  (try raw_plan (do box read "plan"))
  (check plan raw_plan (> (len plan) 0) (Err State (Fault (code 100) (what "no plan"))))
  (let who (do g actor "opener"))
  (let made (worth (do box create who "made/first" "0")))
  (try size (do box replace who "made/first" (digits (do db size))))
  (Ok (State (n (- (+ (do db size) (+ made size)) (+ made size))) (began (do c now)) (plan plan) (big "") (rows (empty (seq seq))))))
(fn turn ((st State) (ev Event) (db store) (g gate) (c clock) (r random)) State (ensures true)
  (let now (do c now))
  (let part (/ (- now (get st began)) 200))
  (let m (at (get st plan) (if (< part 0) 0 (>= part (len (get st plan))) (- (len (get st plan)) 1) part)))
  (let who (do g actor "service"))
  (let n (+ (get st n) 1))
  (let added (if (or (or (= m 113) (or (= m 101) (= m 103))) (or (= m 111) (or (= m 98) (= m 107)))) 0 (worth (do db append who "t" "never"))))
  (let spun (loop i 0 (if (or (= m 106) (= m 101)) (* (if (= m 106) 500 200000) (at (do r bytes 1) 0)) 0) ((x 0)) (next (band (+ x i) 7))))
  (if (= m 113) st
      (= m 115) (with st (n (/ added (- spun spun))))
      (= m 108) (with st (n (loop i 0 1000000000000 ((x 0)) (next (band (+ x i) 7)))))
      (= m 110) (with st (n (loop i 0 1000000000000 ((x 0)) (next (band (+ x (do c now)) 7)))))
      (= m 102) (with st (n (len (loop i 0 1000000000000 ((x "")) (next (push x i))))))
      (= m 106) (with st (n (loop i 1 1000000000 ((x 0))
        (let a (worth (do db append who "t" "never")))
        (let b (worth (do db save who "never")))
        (let e (worth (do db erase who (+ 1 (% i 7)))))
        (next (band (+ x (+ a (+ b e))) 7)))))
      (let late (if (= m 98) (loop i 0 1000000000 ((x 0)) (done (> (- (do c now) now) 700) 0) (next x)) 0)
        (let big (if (and (= m 103) (= (len (get st big)) 0)) (loop i 0 1999999 ((o "")) (next (push o (* i 7)))) (get st big))
        (let rows (push (get st rows) (cat (digits n) "row")))
          (let kept (worth (do db append who "t" (push (cat (push (cat (push (digits (len rows)) 32) (digits (sum rows))) 32) (digits n)) 33))))
            (let more (if (= m 107) (+ (worth (do db save who "a picture of the state")) (worth (do db erase who (do db size)))) 2)
              (if (and (whole big) (= more 2)) (with st (n (+ (- n 1) (+ kept (- (+ late spun) spun)))) (big big) (rows rows)) (with st (n (/ 1 (- more more)))))))))))))
'''
SMALL = '''(data State (State (n int)))
(fn start (%s) State (ensures true) (State (n 0)))
(fn turn ((st State) (ev Event) %s) State (ensures true) %s)
'''
bad = []


def borrowed(path, *names):
    """Functions, classes and texts of another test, without running it."""
    with open(path, encoding='utf-8') as f: tree = ast.parse(f.read())
    exec(compile(ast.Module([n for n in tree.body if getattr(n, 'name', None) in names or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', None) in names], []), path, 'exec'), globals())


def check(name, good, *more):
    print('ok  ' if good else 'BAD ', name, *([] if good else [repr(m)[:600] for m in more]), flush=True)
    good or bad.append(name)


# ---- on Windows
def data_of(path):
    """What is in a file that the program has open; open() of Python would not let it be renamed meanwhile, so the system refuses that."""
    k = ctypes.WinDLL('kernel32', use_last_error=True)
    k.CreateFileW.restype = ctypes.c_void_p
    h = k.CreateFileW(path, 0x80000000, 7, None, 3, 0, None)
    if h == ctypes.c_void_p(-1).value: raise ctypes.WinError(ctypes.get_last_error())
    import msvcrt
    with os.fdopen(msvcrt.open_osfhandle(h, os.O_RDONLY | os.O_BINARY), 'rb') as f: return f.read()


def told(base):
    """What the entries of a journal say: the rounds that went well, or None when a state is not the one that all rounds before it made."""
    try:
        data = data_of(base + '/j')
    except FileNotFoundError: return 0
    rows, t = 0, 0
    entries = re.findall(rb'(\d{9}) (\d{9}) (\d{9})!', data)
    for i, (count, number, n) in enumerate(entries):
        if int(count) == 1: rows = t = 0   # opened again
        rows += 1
        for b in b'%09drow' % (i + 1): t = t * 31 + b & 0xffffff
        if (int(count), int(number), int(n)) != (rows, t, i + 1): return None
    return None if b'never' in data else len(entries)


class Service:
    all = []

    def __init__(self, base, plan, *more, job=0):
        self.base = base
        os.makedirs(base + '/box', exist_ok=True)
        with open(base + '/box/plan', 'wb') as f: f.write(plan.encode())
        self.err = open(base + '/err', 'wb')
        self.line = [os.path.abspath('service.exe'), '--grant', f'box={base}/box', '--grant', f'db={base}/j', '--grant', 'g=gate', '--grant', 'c=clock', '--grant', 'r=random', '--log', base + '/log', '--tick', '1', *more]
        # a group of its own, or Ctrl-Break would reach us too; suspended until it is in its job
        self.p = subprocess.Popen(self.line, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=self.err, creationflags=0x4000 | 0x200 | (4 if job else 0))
        self.all.append(self)
        if job: self.limit(job)
        self.first = self.p.stdout.readline()
        self.began = time.time()

    def limit(self, size):
        k = ctypes.WinDLL('kernel32', use_last_error=True)
        k.CreateJobObjectW.restype = ctypes.c_void_p
        info = (ctypes.c_uint64 * 18)()   # JOBOBJECT_EXTENDED_LIMIT_INFORMATION: 16 the flags, 112 the memory of a process
        info[2], info[14] = 0x100, size
        self.job = ctypes.c_void_p(k.CreateJobObjectW(None, None))
        if not k.SetInformationJobObject(self.job, 9, info, 144) or not k.AssignProcessToJobObject(self.job, ctypes.c_void_p(int(self.p._handle))): raise ctypes.WinError(ctypes.get_last_error())
        ctypes.WinDLL('ntdll').NtResumeProcess(ctypes.c_void_p(int(self.p._handle)))

    def said(self):
        with open(self.base + '/err', 'rb') as f: return f.read()

    def at(self, parts):
        """Waits until so many letters of the plan are over; None when the service is not there any more."""
        while time.time() < self.began + parts / 5 and self.p.poll() is None: time.sleep(.005)
        return self.use()

    def use(self):
        """Handles, and KB of memory that the system promised, without the stacks of 8 MB of its threads: the system starts some of its own to load libraries, and ends them later."""
        k = ctypes.WinDLL('kernel32')
        n, m = ctypes.c_uint32(), (ctypes.c_uint64 * 10)()
        m[0] = 80
        k.GetProcessHandleCount(ctypes.c_void_p(int(self.p._handle)), ctypes.byref(n))
        k.K32GetProcessMemoryInfo(ctypes.c_void_p(int(self.p._handle)), m, 80)
        k.CreateToolhelp32Snapshot.restype = ctypes.c_void_p
        shot, one, threads = ctypes.c_void_p(k.CreateToolhelp32Snapshot(4, 0)), (ctypes.c_uint32 * 7)(28), 0
        more = k.Thread32First(shot, one)
        while more: threads += one[3] == self.p.pid; more = k.Thread32Next(shot, one)
        k.CloseHandle(shot)
        return n.value, m[7] // 1024 - 8192 * threads   # PagefileUsage

    def end(self):
        began = time.time()
        if self.p.poll() is None: self.p.send_signal(signal.CTRL_BREAK_EVENT)
        try: rc = self.p.wait(10)
        except subprocess.TimeoutExpired: self.p.kill(); rc = 'late'
        self.took, self.rest = time.time() - began, self.p.stdout.read()
        self.err.close()
        return rc


def series(name, base, letter, parts, word, least, *more, job=0, first='o', then='o'):
    """A second of rounds that go well, then rounds that end otherwise, then a second and more of good ones."""
    s = Service(base, first * 5 + letter * parts + then * 10 + 'q', *more, job=job)
    s.at(4); early = told(base)
    s.at(5 + parts // 4); held = told(base)
    before = max((time.sleep(.01), s.use())[1] for _ in range(20))   # a round that copies its state has less or more for a moment
    late = s.at(4 + parts); kept = told(base)
    s.at(5 + parts); wait = time.time() + 60
    while told(base) == held and s.p.poll() is None and time.time() < wait: time.sleep(.2)   # the last of them may take long
    time.sleep(2.5)
    after, end, said = s.use(), told(base), s.said()
    n = len(said) // len(word)
    check(f'{n} rounds {name}: handles {before[0]} -> {after[0]}, memory {before[1]} -> {after[1]} KB', s.p.poll() is None and n >= least and said == word * n and after[0] <= before[0] + 2
          and after[1] < before[1] + 5000, s.p.poll(), s.first, said[:300], before, late, after)
    check(f'  {early} good rounds, {held} before and {kept} after them, {end} at the end; every state is made from the good ones alone', early and held and held == kept and end > kept, early, held, kept, end)
    rc = s.end()
    check('  Ctrl-Break ends it with 0', rc == 0 and s.rest == b'', rc, s.rest)


def there_rounds(report):
    series('that stop give the report of core/ref.py', 'rounds', 's', 50, report, 100)
    series('that stop among rounds that also save and erase', 'rounds-k', 's', 20, report, 100, first='k', then='k')
    series('that stop with a state of 16 MB', 'rounds-g', 's', 50, report, 20, first='g')
    n = told('rounds')
    s = Service('rounds', 'o')
    check('ready', s.first == b'ready\n', s.first)
    s.at(5)
    check('opened again it goes on where the journal ends', s.end() == 0 and (told('rounds') or 0) > n and s.said() == b'', n, told('rounds'), s.said())


def there_time(report):
    series('end by their time in a loop', 'time-l', 'l', 50, b'stop\n', 100, '--wait', '30')
    series('end by their time in work with a journal', 'time-j', 'j', 100, b'stop\n', 200, '--wait', '30')
    series('end by their time with a state of 16 MB', 'time-g', 'l', 100, b'stop\n', 100, '--wait', '30', first='g')
    series('end by their time in calls of the system', 'time-n', 'n', 50, b'stop\n', 100, '--wait', '30')
    # so near to the end of a round that some end well and some do not
    s = Service('time-o', 'e' * 50 + 'q', '--wait', '1')
    s.at(53)
    said, n = s.said(), told('time-o')
    check(f'with --wait 1 and rounds of any length: {n} went well, {len(said) // 5} ended by their time', n and said and s.p.poll() is None and said == b'stop\n' * (len(said) // 5), n, s.p.poll(), said[:100])
    check('  Ctrl-Break ends it with 0', s.end() == 0, s.p.returncode)


def there_storage(report):
    series('use up what a job allows, 300 MB', 'storage-job', 'f', 50, b'limit\n', 10, '--wait', '100000', job=300 << 20)
    series('use up 4 GB', 'storage-4', 'f', 50, b'limit\n', 1, '--wait', '100000')


    # shortcut: the storage and its copy are there together, so where the system has less left than the state needs, the service ends as a limit
    s = Service('storage-g', 'g' * 5 + 'f' * 50 + 'o' * 10 + 'q', '--wait', '100000', job=300 << 20)
    s.at(4); n = told('storage-g'); s.at(66)
    alive = s.p.poll() is None
    if alive: s.end()
    rc = s.p.wait(10)
    check(f'a state of 16 MB where a job allows 300 MB: {"the service goes on" if alive else "the service ends as a limit"}, its journal whole', rc == (0 if alive else 3) and s.said().endswith(b'limit\n') and n and (told('storage-g') or 0) >= n, rc, s.said()[-200:], n, told('storage-g'))


def there_ends(report):
    s = Service('ends', 'ooooo' + 'b', '--wait', '5000')
    s.at(5); time.sleep(.2); n = told('ends')   # a round of 700 ms runs now
    rc = s.end()
    check(f'Ctrl-Break in a round: it ends well, then the service with 0 after {s.took:.2f} s', rc == 0 and told('ends') == n + 1 and s.said() == b'' and .1 < s.took < 2, rc, n, told('ends'), s.took)
    s = Service('idle', 'q', '--tick', '100000'); time.sleep(.5)
    rc = s.end()
    check(f'and at rest, after {s.took:.3f} s', rc == 0 and s.took < .5, rc)
    borrowed('windows-act.py', 'console')   # a console that nobody sees
    for name, sent in (('Ctrl-C', b'\x03'), ('a closed window', None)):
        s = Service('console', 'o'); s.at(3); s.end()
        n = told('console')
        rc, shown = console(subprocess.list2cmdline(s.line), [((b'ready', 1), sent)])
        check(f'{name} ends it with 0', rc == 0 and told('console') >= n, rc, shown, n, told('console'))
    left = subprocess.run(['tasklist', '/fi', 'imagename eq service.exe'], capture_output=True).stdout
    check('no program is left', b'service.exe' not in left, left)


class Web(Service):
    """The service of tests/native-service.py, whose raw and connect it has too."""
    def __init__(self, base, *more, port=0):
        self.base = base
        os.makedirs(base, exist_ok=True)
        self.err = open(base + '/err', 'wb')
        self.line = [os.path.abspath('post.exe')] + [x for g in (f'db={base}/j', 'g=gate', 'c=clock', 'r=random', f'out={port}') for x in ('--grant', g)] + list(more)
        self.p = subprocess.Popen(self.line, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=self.err, creationflags=0x4000 | 0x200)
        self.all.append(self)
        self.first = self.p.stdout.readline().decode()
        self.port = int(self.first.split(':')[1]) if self.first.startswith('ready 127.0.0.1:') else 0
        self.raw, self.connect = (lambda *a, **k: Side.raw(self, *a, **k)), (lambda: Side.connect(self))

    def said(self): return re.sub('(?m)^(what|where|why|want|fix): .*\r?\n', '', super().said().decode())

    def use(self):
        time.sleep(.3)   # those that part get their moment
        return super().use()[::-1]

    def spent(self):
        """Seconds of the processor."""
        t = (ctypes.c_uint64 * 4)()
        ctypes.WinDLL('kernel32').GetProcessTimes(ctypes.c_void_p(int(self.p._handle)), *(ctypes.byref(t, 8 * i) for i in range(4)))
        return (t[2] + t[3]) / 1e7

    def ends(self):
        rc = self.end()
        check(f'  Ctrl-Break ends it with 0, {self.took:.2f} s', rc == 0 and self.rest == b'' and self.took < 3, rc, self.rest, self.said()[-200:])


def whole(got, code, end):
    return got.startswith(b'HTTP/1.0 %d ' % code) and got.endswith(b'\r\n\r\n' + end)


def there_requests(report):
    with open('expected', 'rb') as f: expected = pickle.load(f)
    s = Web('requests', '--most', '2000', '--wait', '4000')
    wrong = [(q[:90], shut, want[:200], got[:200]) for q, shut, want in expected if (got := s.raw([q], shut)) != want]
    check(f'{len(expected)} raw requests: the same bytes as from core/ref.py, but for the date', not wrong, len(wrong), *wrong[:8])
    s.ends()
    s = Web('pieces', '--most', '2000')
    q = request(b'/cut', b'abcdef').replace(b'PORT', b'%d' % s.port)
    want = s.raw([q])
    wrong = [i for i in range(1, len(q)) if s.raw([q[:i], q[i:]], pause=.002) != want] + [0] * (s.raw([q[i:i + 1] for i in range(len(q))]) != want)
    check(f'{len(q)} requests in two parts at each byte, one in single bytes', not wrong and b'200 OK' in want, wrong)
    s.ends()


def there_bodies(report):
    s = Web('bodies')
    for name, body in (('0 bytes', b''), ('Thai letters', 'สวัสดีค่ะ น้ำ '.encode() * 999), ('1048576 bytes', (bytes(range(97, 123)) * 40331)[:1048576])):
        for path in (b'/x', b'/keep/'):
            got = s.raw([request(path, body)])
            check(f'{name}, {path.decode()}', whole(got, 200, b'kept' if path == b'/keep/' else b'POST /x\n' + body), len(got), got[:300])
    for name, code, q in (('one byte more than --most', 413, request(b'/keep/', b'y' * 1048577)), ('8 MB', 413, request(b'/keep/', b'y' * (8 << 20))), ('3 MB from elsewhere', 403, request(b'/keep/', b'y' * (3 << 20), more=b'Origin: null\r\n')),
                          ('3 MB and no length', 411, b'POST /keep/ HTTP/1.1\r\nHost: 127.0.0.1:PORT\r\n\r\n' + b'y' * (3 << 20))):
        lost = [got[:100] for _ in range(50) if not whole(got := s.raw([q]), code, b'failed')]
        check(f'{name}: {code} arrives 50 times of 50', not lost, len(lost), lost[:3])
    before, began, n, end = s.use(), time.time(), 0, ''
    with s.connect() as c:   # one that never stops
        c.sendall(b'POST /keep/ HTTP/1.1\r\nHost: 127.0.0.1:%d\r\nContent-Length: 99999999999\r\n\r\n' % s.port)
        try:
            while time.time() < began + 10: c.sendall(b'y' * 65536); n += 65536
        except OSError as e: end = e.winerror
    took, after = time.time() - began, s.use()
    check(f'one that sends for ever is cut off after {took:.1f} s and {n >> 20} MB; memory {before[0]} -> {after[0]} KB', end and took < 5 and after[0] < before[0] + 1000 and after[1] <= before[1], end)
    check('nothing refused is in the journal', b'yyyyyyyy' not in data_of('bodies/j'))
    s.ends()


def there_clients(report):
    s = Web('once', '--most', '2000', '--wait', '25000')
    at_once(s); s.ends()
    s = Web('silent', '--wait', '500')
    slow(s, .5); s.ends()
    s = Web('drops', '--most', '2000', '--wait', '4000')
    for path in (b'/log/a', b'/log/b'): s.raw([request(path)])   # a state that can be lost
    rounds(s); s.ends()
    s = Web('readers', '--wait', '4000')
    big = request(b'/x', b'z' * 1000000).replace(b'PORT', b'%d' % s.port)
    before, asked = s.use(), []

    def ask(half):
        c = socket.socket()
        c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        c.settimeout(30); c.connect(('127.0.0.1', s.port)); c.sendall(big)
        half and c.shutdown(socket.SHUT_WR)
        asked.append(c); return c

    def rest(c, pause=0):
        got = b''
        try:
            while more := c.recv(65536): got += more; pause and time.sleep(pause)
        except OSError as e: got += b' cut ' + str(e).encode()
        return got
    for half in (False, True):
        c = ask(half); time.sleep(.5)
        spent, began = s.spent(), time.time()
        for _ in range(100): s.raw([request(b'/y')])
        each = (time.time() - began) * 10
        time.sleep(1); spent = s.spent() - spent
        got = rest(c, .002)
        check(f'one that reads late{" and has closed its half" if half else ""} gets all; meanwhile 100 others take {each:.1f} ms each, and the processor {spent:.2f} s', whole(got, 200, b'POST /x\n' + b'z' * 1000000) and each < 40 and spent < 1, len(got), got[-60:])
    for i in range(40): ask(i % 2)
    began = time.time(); good = all(b'200 OK' in s.raw([request(b'/y')]) for _ in range(50)); each = (time.time() - began) * 20
    held = s.use(); time.sleep(5)
    after = s.use()
    check(f'40 that never read: 50 others take {each:.1f} ms each; memory {before[0]} -> {held[0]} -> {after[0]} KB, handles {before[1]} -> {held[1]} -> {after[1]}', good and each < 100 and after[1] <= before[1] + 2, good)
    for c in asked: c.close()

    def floods(cut):   # takes its answer, then sends without end
        c = socket.socket(); c.settimeout(30); c.connect(('127.0.0.1', s.port))
        try:
            c.sendall(request(b'/y').replace(b'PORT', b'%d' % s.port)); c.recv(65536)
            until = time.time() + 20
            while time.time() < until: c.sendall(b'z' * 65536)
        except OSError: cut.append(1)
        c.close()
    cut, spent, began = [], s.spent(), time.time()
    those = [threading.Thread(target=floods, args=(cut,)) for _ in range(8)]
    for t in those: t.start()
    for t in those: t.join()
    took, spent = time.time() - began, s.spent() - spent
    check(f'8 that send for ever after their answer are cut off after {took:.1f} s; the processor {spent:.2f} s', len(cut) == 8 and took < 5 and spent < 3, len(cut))
    for i in range(300):   # gone at any moment
        with s.connect() as c:
            c.sendall(big[:random.choice((0, 1, 40, 5000, 500000, len(big)))]); i % 3 and time.sleep(random.random() / 100)
            i % 2 and c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack('hh', 1, 0))
    good, last = b'200 OK' in s.raw([request(b'/y')]), s.use()
    check(f'300 that leave at any moment; memory {last[0]} KB, handles {last[1]}', good and last[1] <= before[1] + 2 and s.said() == '', good, s.said())
    s.ends()
    s = Web('ticks', '--tick', '50')
    time.sleep(2); n = int(s.raw([request(b'/ticks')])[-7:])
    check(f'{n} times Tick in 2 s, one each 50 ms', 25 <= n <= 41); s.ends()


def there_flat(report):
    s = Web('flat', '--most', '2000', '--wait', '500')
    for n, path in ((8000, b'/x'), (3000, b'/stop'), (2000, b'/keep')): flat(s, n, path)
    s.ends()


def there_kill(report):
    s, saved, starts, count = Web('kill'), [], [], [0]
    port = s.port
    for turn in range(15):
        def run(s=s, turn=turn):
            while s.p.poll() is None:
                count[0] += 1; name = b'(%d-%d)' % (turn, count[0] * 100 + random.randrange(100))
                try: got = s.raw([request(b'/keep', name)])
                except OSError: return
                if whole(got, 200, b'kept'): saved.append(name)
        ts = [threading.Thread(target=run) for _ in range(8)]
        for t in ts: t.start()
        time.sleep(.2 + random.random() / 2); s.p.kill(); s.p.wait()
        began = time.time()
        s = Web('kill', port=port); starts.append(time.time() - began)
        if s.port != port: check('started again', False, turn, s.first, s.said()); break
        for t in ts: t.join()
    data = data_of('kill/j')
    lost = [n for n in saved if data.count(n) != 1]
    check(f'ended 15 times while it saved, {len(saved)} answers "kept", all once in the journal; ready again on the same port in {max(starts):.2f} s at most', not lost and len(saved) > 100, len(lost), lost[:5])
    s.ends()


def there_taken(report):
    with open('taken.txt', encoding='utf-8') as f: want = f.read()
    s, t = Web('first'), Web('second')
    check('port 0 gives a free one', s.port and t.port and s.port != t.port, s.first, t.first)
    other = socket.create_server(('127.0.0.1', 0))
    for name, port in (('itself', s.port), ('another program', other.getsockname()[1])):
        x = Web('taken', port=port)
        rc, said = x.p.wait(10), Service.said(x).decode()
        check(f'a port that {name} has: the report of core/ref.py', (rc, x.first) == (3, '') and said == want.replace('PORT', str(port)), rc, x.first, said, want)
    for option in (None, socket.SO_REUSEADDR):
        with socket.socket() as c:
            option and c.setsockopt(socket.SOL_SOCKET, option, 1)
            try: c.bind(('127.0.0.1', s.port)); c.listen(); got = 'shared'
            except OSError as e: got = e.winerror
        check(f'nobody can share its port{" with SO_REUSEADDR" if option else ""}', got in (10048, 10013), got)
    rows = [r.split() for r in subprocess.run(['netstat', '-ano'], capture_output=True).stdout.decode(errors='replace').splitlines()]
    mine = [(r[0], r[1]) for r in rows if r and r[-1] == str(s.p.pid)]
    check(f'netstat -ano shows {mine}', mine == [('TCP', f'127.0.0.1:{s.port}')], mine)
    t.ends(); s.ends()


def there_stop(report):
    s = Web('stop', '--wait', '1500')
    s.raw([request(b'/keep', b'before')]); held = data_of('stop/j')
    got = {}

    def client(name, parts, pause=0):
        got[name] = s.raw(parts, pause=pause)
    q = request(b'/keep', b'in line')
    def go(*all):
        ts = [threading.Thread(target=client, args=a) for a in all]
        for t in ts: t.start()
        time.sleep(.2); return ts
    ts = go(('in hand', [request(b'/long')]))
    ts += go(*((f'in line {i}', [q]) for i in range(20)), *((f'half read, then whole {i}', [q[:50], q[50:]], 1.6) for i in range(5)), *((f'half read for ever {i}', [q[:50], b''], 6) for i in range(5)))
    rc = s.end()
    for t in ts: t.join()
    ends = {k: v[9:12] for k, v in got.items()}
    want = {k: b'' if 'for ever' in k else b'500' for k in ends}
    check(f'Ctrl-Break with a round of 1.5 s in hand: 0 after {s.took:.2f} s, 500 for the {sum(v == b"500" for v in ends.values())} that are in hand, in line or read to their end within a second', rc == 0 and ends == want and s.took < 4, rc, {k: v for k, v in ends.items() if v != want[k]})
    check('  all of them whole, and nothing of them in the journal', all(whole(v, 500, b'failed') for v in got.values() if v) and data_of('stop/j') == held and s.said() == 'stop\n', s.said())
    s, got = Web('rest'), {}
    ts = go(*((f'waits {i}', [request(b'/wait')]) for i in range(5)))
    rc = s.end()
    for t in ts: t.join()
    check(f'at rest, with 5 that wait for a reply: 500 for them, {rc} after {s.took:.2f} s', rc == 0 and all(whole(v, 500, b'failed') for v in got.values()) and s.took < 1, got)
    kept, failed = [], []
    for turn in range(8):   # in the middle of work
        s = Web('busy')
        def run(s=s, turn=turn, k=0):
            for n in range(100000):
                name = b'(%d-%d-%d)' % (turn, k, n)
                try: answer = s.raw([request(b'/keep', name)])
                except OSError: return
                if whole(answer, 200, b'kept'): kept.append(name)
                elif whole(answer, 500, b'failed'): failed.append(name)
                elif answer: failed.append(b'(')   # half an answer
        ts = [threading.Thread(target=run, kwargs={'k': k}) for k in range(20)]
        for t in ts: t.start()
        time.sleep(.2 + random.random() / 5); rc = s.end()
        for t in ts: t.join()
        if rc != 0: check('Ctrl-Break in the middle of work', False, rc)
    data = data_of('busy/j')
    wrong = [n for n in kept if data.count(n) != 1] + [n for n in failed if n in data]
    check(f'Ctrl-Break 8 times in the middle of work: {len(kept)} answers "kept" stand in the journal, {len(failed)} answers 500 do not', not wrong and kept and failed, len(wrong), wrong[:5])
    for size, must in ((100000, True), (1000000, False)):
        s = Web('late')
        with s.connect() as c:
            c.sendall(request(b'/x', b'z' * size).replace(b'PORT', b'%d' % s.port)); time.sleep(.5)
            rc, more = s.end(), b''
            time.sleep(.5)
            try:
                while x := c.recv(65536): more += x
            except OSError as e: more += b' cut %d' % e.winerror
        good = whole(more, 200, b'POST /x\n' + b'z' * size)
        check(f'one that has not read its answer of {size} bytes when Ctrl-Break comes: {rc} after {s.took:.2f} s, it {"gets it whole" if good else "does not get it whole"}', rc == 0 and s.took < 3 and (good or not must), more[-50:])


def none_left():
    for s in Service.all: s.p.poll() is None and s.p.kill()


def too_long():
    print('BAD  more than 15 minutes', flush=True)
    none_left()
    os._exit(1)


def there(folder, *parts):
    os.chdir(folder)
    clock = threading.Timer(900, too_long); clock.daemon = True; clock.start()
    borrowed('native-service.py', 'Side', 'request', 'at_once', 'slow', 'rounds', 'many', 'flat') if set(parts) & set(POST) else None
    with open('report', 'rb') as f: report = f.read()
    for part in parts:
        began = time.time()
        try: globals()['there_' + part](report)
        finally: none_left()
        print(f'{part}: {time.time() - began:.0f} s', flush=True)
    with tarfile.open('back.tar', 'w') as t:
        for d in os.listdir('.'):
            for f in ('/j', '/log'):
                if os.path.exists(d + f): t.add(d + f)
    return len(bad) > 0


# ---- here
def made(mw, text):
    r = subprocess.run([mw], input=text.encode(), capture_output=True)
    return r.stdout, r.stderr


def report_of(tmp):
    """What core/ref.py says when a round stops, as far as a program says it."""
    os.makedirs(tmp + '/box')
    with open(tmp + '/box/plan', 'w') as f: f.write('s')
    with open(tmp + '/service.mlt', 'w') as f: f.write(PROGRAM)
    p = subprocess.Popen([sys.executable, HERE + '/../core/ref.py', '--grant', f'box={tmp}/box', '--grant', f'db={tmp}/j', '--grant', 'g=gate', '--grant', 'c=clock', '--grant', 'r=random', '--log', tmp + '/log', '--tick', '700', tmp + '/service.mlt'],
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p.stdout.readline(); time.sleep(1.1); p.terminate()
    return b''.join(p.communicate(timeout=20)[1].splitlines(True)[:3])   # a program tells what and where


def answers_of(tmp):
    """What core/ref.py answers to the requests, its journal, and what it says when the port is taken."""
    path = tmp + '/post.mlt'
    with open(path, 'w') as f: f.write(PROGRAM)
    s = Side([sys.executable, HERE + '/../core/ref.py', path], tmp + '/post', '--most', '2000', '--wait', '4000')
    all = [(q, shut or not (b'\r\n\r\n' in q or b'\n\n' in q)) for q in requests() for shut in (False, True)]
    q = request(b'/cut', b'abcdef', more=b'Origin: http://127.0.0.1:PORT\r\n')
    answers = [(q, shut, s.raw([q], shut)) for q, shut in all + [(q[:i], True) for i in range(len(q))]]
    r = subprocess.run([sys.executable, HERE + '/../core/ref.py', *(x for g in (f'db={tmp}/other', 'g=gate', 'c=clock', 'r=random', f'out={s.port}') for x in ('--grant', g)), path], capture_output=True, text=True)
    s.end()
    with open(tmp + '/post/j', 'rb') as f: return answers, f.read(), r.stderr.replace(str(s.port), 'PORT')


def main(mw, host, folder, *parts):
    parts = parts or PARTS
    if 'refused' in parts:
        for name, caps, body in (('ask', '(g gate) (out post)', '(with st (n (do out ask (do g actor "a") 1 "https://example.org/" "" 1000)))'), ('par', '(c clock)', '(with st (n (len (par i 0 9 i))))')):
            out, err = made(mw, SMALL % ('(c clock)', caps, body))
            check(f'{name} in a service is a limit', out in (b'', b'limit\n') and b'limit\n' in out + err and b'Windows' in err, out[:200], err)
    away = [p for p in parts if p != 'refused']
    if away:
        with tempfile.TemporaryDirectory() as tmp:
            exe, err = made(mw, PROGRAM)
            if exe[:2] != b'MZ': sys.exit(f'no program: {exe[:300]} {err}')
            os.mkdir(tmp + '/service')
            if set(away) & set(POST):
                own = PROGRAM
                borrowed(HERE + '/native-service.py', 'PROGRAM', 'Side', 'request', 'requests')
                post, err = made(mw, PROGRAM)
                if post[:2] != b'MZ': sys.exit(f'no program: {post[:300]} {err}')
                answers, theirs, taken = answers_of(tmp)
                globals()['PROGRAM'] = own
                for n, b in (('post.exe', post), ('expected', pickle.dumps(answers)), ('taken.txt', taken.encode())):
                    with open(f'{tmp}/service/{n}', 'wb') as f: f.write(b)
            for n, b in (('service.exe', exe), ('report', report_of(tmp + '/ref'))):
                with open(f'{tmp}/service/{n}', 'wb') as f: f.write(b)
            with tarfile.open(tmp + '/s.tar', 'w') as t:
                t.add(tmp + '/service', 'service')
                for n in ('windows-service.py', 'windows-act.py', 'native-service.py'): t.add(f'{HERE}/{n}', 'service/' + n)
            subprocess.run(['scp', '-q', tmp + '/s.tar', f'{host}:{folder}/service.tar'], check=True)
            at = folder.replace('/', '\\')
            run = f'cd /d {at} && (if exist service rmdir /s /q service) && tar -xf service.tar && python -u service\\windows-service.py there {folder}/service {" ".join(away)}'
            p = subprocess.Popen(['ssh', host, f'cmd /c "{run}"'], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
            for line in p.stdout:
                text = line.decode(errors='replace').rstrip(); print(text, flush=True)
                if text.startswith('BAD'): bad.append(text)
            check('the parts there ran to their end', p.wait() in (0, 1) and (p.returncode == 0) == (not bad), p.returncode)
            subprocess.run(['scp', '-q', f'{host}:{folder}/service/back.tar', tmp + '/back.tar'], check=True)
            sys.path.insert(0, HERE + '/../core')
            import real
            with tarfile.open(tmp + '/back.tar') as t:
                for m in t.getmembers():
                    data = t.extractfile(m).read()
                    entries, end = real.entries_of(data)[:2]
                    check(f'{m.name}: core/real.py reads {len(entries)} entries up to its end', end == len(data) and (entries or m.name[:-2] in EMPTY), end, len(data))
                    if m.name == 'requests/j': check('  the same as those of core/ref.py', [e[:2] + e[3:] for e in entries] == [e[:2] + e[3:] for e in real.entries_of(theirs)[0]])
                    if m.name.endswith('/log'): check(f'{m.name}: the files that start made stand in it', b'made/first' in data and b'opener' in data, data[:300])
    print(f'{len(bad)} bad')
    return bool(bad)


if __name__ == '__main__':
    sys.exit(there(*sys.argv[2:]) if sys.argv[1] == 'there' else main(os.path.abspath(sys.argv[1]), *sys.argv[2:]))
