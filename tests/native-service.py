#!/usr/bin/env python3
"""Services (start and turn) as executables against core/ref.py: the same raw requests to both, and what only an executable must stand.

Usage: tests/native-service.py COMPILER [checking] [long]    COMPILER: an executable that reads a program and writes an executable
long: 100000 requests, 1000000 turns that stop and 40000 that stop in par, with the storage, the descriptors and the times. Exit 1 when a check fails.
checking: the compiler whose programs never use storage again, so theirs may grow.
"""
import os, re, signal, socket, subprocess, sys, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.join(os.path.dirname(HERE), 'core')
sys.path.insert(0, CORE)
import real

COMPILER, LONG, CHECKING = os.path.abspath(sys.argv[1]), 'long' in sys.argv[2:], 'checking' in sys.argv[2:]
PROGRAM = '''(data State (State (n int) (waits int) (ticks int) (names (seq seq))))
(fn cat ((a seq) (b seq)) seq (ensures true) (loop i 0 (- (len b) 1) ((o a)) (next (push o (at b i)))))
(fn has ((s seq) (w seq)) bool (ensures true)
  (loop i 0 (- (len s) (len w)) ((r false)) (done (loop j 0 (- (len w) 1) ((same true)) (done (!= (at s (+ i j)) (at w j)) false (next same))) true (next r))))
(fn max ((a int) (b int)) int (ensures true) (if (> a b) a b))
(fn digits ((n int)) seq (requires (>= n 0)) (ensures true) (loop k 1 7 ((o "") (p 1000000)) (next (push o (+ 48 (% (/ n p) 10))) (/ (max p 10) 10))))
(fn start ((db store)) (res State) (ensures true) (Ok (State (n (do db size)) (waits 0) (ticks 0) (names (empty (seq seq))))))
(fn turn ((st State) (ev Event) (db store) (g gate) (c clock) (r random) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check s body true
      (let who (do g actor "guest")
      (if (has s "/stop") (match (do db append who "t" s) ((Ok _) (with st (n (/ 1 (- (len s) (len s)))))) ((Err _) st))
      (if (has s "/long") (with st (n (loop i 0 1000000000000 ((x 0)) (next (band (+ x i) 7)))))
      (if (has s "/large") (with st (n (len (loop i 0 1000000000000 ((x "")) (next (push x i))))))
      (if (has s "/never") st
      (if (has s "/wait") (with st (waits id))
      (if (has s "/free") (let a (do out reply (get st waits) "200 text\\0afree") (let b (do out reply id "201 json\\0a{}") st))
      (if (has s "/twice") (let a (do out reply id "200 text\\0aone") (let b (do out reply id "200 text\\0atwo") st))
      (if (has s "/other") (let a (do out reply (+ id 100) "200 text\\0aone") st)
      (if (has s "/bad") (let a (do out reply id "2000 text\\0aone") st)
      (if (has s "/ticks") (let a (do out reply id (cat "200 text\\0a" (digits (get st ticks)))) st)
      (if (has s "/names") (let a (do out reply id (cat "200 text\\0a" (digits (len (get st names))))) st)
      (if (has s "/keep") (match (do db append who "t" s) ((Ok n) (let a (do out reply id "200 text\\0akept") st)) ((Err _) st))
      (if (has s "/log") (match (do db append who "t" s)
          ((Ok n) (let a (do out reply id (cat (cat "200 text\\0a" (digits n)) s)) (with st (names (push (get st names) s)))))
          ((Err f) (let a (do out reply id "500 text\\0ano") st)))
        (let a (do out reply id (cat "200 text\\0a" s)) st))))))))))))))) st))
    ((Answer _ _) st)
    ((Tick now) (with st (ticks (+ (get st ticks) 1))))))
'''
FILES = '''(data State (State (seen seq)))
(fn has ((s seq) (w seq)) bool (ensures true)
  (loop i 0 (- (len s) (len w)) ((r false)) (done (loop j 0 (- (len w) 1) ((same true)) (done (!= (at s (+ i j)) (at w j)) false (next same))) true (next r))))
(fn cat ((a seq) (b seq)) seq (ensures true) (loop i 0 (- (len b) 1) ((o a)) (next (push o (at b i)))))
(fn start ((one files) (db store) (two files)) State (ensures true)
  (let a (match (do one read "in/seen") ((Ok r) (check t r true t "?")) ((Err f) (get f what)))
  (let b (match (do (narrow two "in/") read "seen") ((Ok r) (check t r true t "?")) ((Err f) (get f what)))
  (let c (match (do two list "") ((Ok l) (loop i 0 (- (len l) 1) ((o "")) (next (cat (push o 32) (at l i))))) ((Err f) (get f what)))
  (let d (match (do one read "../two/in/seen") ((Ok r) (check t r true t "?")) ((Err f) (get f what)))
    (State (seen (cat (cat a b) (cat c d)))))))))
(fn spin ((s seq) (db store) (who actor)) int (ensures true)
  (loop i 1 1000000000000 ((r 0))
    (let k (if (has s "/adds") (match (do db append who "t" "more") ((Ok _) 1) ((Err _) 0))
        (if (has s "/saves") (match (do db save who "all") ((Ok _) 1) ((Err _) 0))
          (match (do db erase who (+ 1 (% i 300))) ((Ok _) 1) ((Err _) 0))))
      (next (+ r k)))))
(fn turn ((st State) (ev Event) (db store) (g gate) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check s body true
      (let who (do g actor "guest")
      (if (has s "/spin") (let k (spin s db who) (with st (seen (push "" k))))
      (let kept (match (do db append who "t" s) ((Ok n) n) ((Err _) 0))
        (let sent (do out reply id (cat "200 text\\0a" (get st seen))) st)))) st))
    ((Answer _ _) st) ((Tick _) st)))
'''
PAR = '''(data State (State (n int)))
''' + '\n'.join(PROGRAM.split('\n')[1:6]) + '''
(fn busy ((n int)) int (ensures true) (loop i 1 n ((a 1)) (next (bxor (shr a 1) (band i 1023)))))
(fn total ((r seq)) int (ensures true) (loop i 0 (- (len r) 1) ((s 0)) (next (+ s (at r i)))))
(fn part ((i int) (s seq)) int (ensures true)
  (if (has s "/stop") (if (= i 1) (/ i 0) (busy 9000000000000000000))
  (if (has s "/quick") (/ i (- i 5))
  (if (has s "/large") (if (= i 5) (len (loop k 0 1000000000000 ((x "")) (next (push x k)))) i)
  (if (has s "/long") (busy 9000000000000000000) (* i 3))))))
(fn start ((db store)) (res State) (ensures true) (Ok (State (n (total (par i 1 40 (* i 2)))))))
(fn turn ((st State) (ev Event) (db store) (g gate) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check s body true
      (let r (par i 1 40 (part i s))
      (let who (do g actor "guest")
      (match (do db append who "t" s)
        ((Ok n) (let sent (do out reply id (cat "200 text\\0a" (digits (+ (* 1000 n) (+ (total r) (get st n)))))) (with st (n (+ (get st n) 1)))))
        ((Err _) st)))) st))
    ((Answer _ _) st) ((Tick _) st)))
'''
FULL = '''(data State (State (all (seq seq))))
''' + '\n'.join(PROGRAM.split('\n')[1:6]) + '''
(fn row ((n int)) seq (ensures true) (loop i 1 n ((x "")) (next (push x i))))
(fn start () State (ensures true) (State (all (empty (seq seq)))))
(fn turn ((st State) (ev Event) (out post)) State (ensures true)
  (match ev
    ((Request id body) (check s body true
      (let n (if (has s "/big") 1000000 (if (has s "/mid") 30000 (if (has s "/small") 1000 0)))
      (let sent (do out reply id (cat "200 text\\0a" (digits (len (get st all)))))
        (if (= n 0) st (with st (all (push (get st all) (row n))))))) st))
    ((Answer _ _) st) ((Tick _) st)))
'''
bad = 0


def check(name, good, more=''):
    global bad
    bad += not good
    print('ok  ' if good else 'FAIL', name, more if good is True or not more else '\n     ' + str(more)[:1500], flush=True)


class Side:
    def __init__(self, command, folder, *more, grants=None):
        self.folder, self.err = folder, tempfile.TemporaryFile()
        os.makedirs(folder, exist_ok=True)
        grants = grants or [f'db={folder}/j', 'g=gate', 'c=clock', 'r=random', 'out=0']
        args = [x for g in grants for x in ('--grant', g)] + list(more)
        self.p = subprocess.Popen(command[:1] + args if len(command) == 1 else command[:2] + args + command[2:], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=self.err)
        line = self.p.stdout.readline().decode()
        assert line.startswith('ready 127.0.0.1:'), self.said()
        self.port = int(line.split(':')[1])

    def said(self):
        self.err.seek(0)
        return self.err.read().decode()

    def connect(self):
        while True:
            try:
                return socket.create_connection(('127.0.0.1', self.port), timeout=30)
            except OSError as e:   # no port left on this side for a moment
                if e.errno != 49:
                    raise
                time.sleep(.05)

    def raw(self, parts, shut=False, pause=0):
        """What comes back, without the date."""
        with self.connect() as c:
            c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)   # each part goes out by itself
            try:
                for p in parts:
                    c.sendall(p.replace(b'PORT', b'%d' % self.port))
                    pause and time.sleep(pause)
                shut and c.shutdown(socket.SHUT_WR)
            except OSError:
                pass
            got = b''
            try:
                while more := c.recv(1 << 16):
                    got += more
            except OSError:   # closed while bytes were still on the way
                pass
        return re.sub(rb'Date: \w{3}, \d\d \w{3} \d{4} \d\d:\d\d:\d\d GMT', b'Date: D', got)

    def use(self):
        rss = int(subprocess.run(['ps', '-o', 'rss=', '-p', str(self.p.pid)], capture_output=True).stdout)
        while not (files := subprocess.run(['lsof', '-n', '-P', '-p', str(self.p.pid)], capture_output=True).stdout.splitlines()):
            time.sleep(.05)   # lsof says nothing now and then on a busy machine
        return rss, len(files)

    def end(self, sig=signal.SIGTERM):
        self.p.send_signal(sig)
        code = self.p.wait(30)
        self.p.stdout.close()
        return code


def request(path, body=b'', method=b'POST', more=b''):
    return method + b' ' + path + b' HTTP/1.1\r\nHost: 127.0.0.1:PORT\r\nContent-Length: %d\r\n' % len(body) + more + b'\r\n' + body


def requests():
    h = b'Host: 127.0.0.1:PORT\r\n'
    for m in (b'GET', b'POST', b'PUT', b'DELETE', b'HEAD', b'PATCH', b'get', b'X' * 5000, b'P\xffT'):
        yield request(b'/a', b'xy', m)
        yield request(b'/log', b'xy', m)
    for first in (b'GET / HTTP/1.0', b'GET / HTTP/1.9', b'GET / HTTP/2.0', b'GET / HTTP/3', b'GET / HTTP/01.1', b'GET / HTTP/1.01', b'GET / HTTP/0.9', b'GET / HTTP/12345678901.1', b'GET / HTTP/1.12345678901',
                  b'GET / http/1.1', b'GET / x', b'GET / H', b'GET / ', b'a b c', b'GET / HTTP', b'GET / HTTP/', b'GET / HTTP/1', b'GET / HTTP/1.', b'GET /', b'GET', b'', b' GET / HTTP/1.1', b'GET / HTTP/1.1 ', b'GET\t/ HTTP/1.1', b'HEAD / HTTP/2.0', b'HEAD /', b'PATCH / HTTP/2.0', b'GET x HTTP/1.1', b'PATCH x HTTP/1.1',
                  b'GET /' + b'p' * 2047 + b' HTTP/1.1', b'GET /' + b'p' * 2048 + b' HTTP/1.1', b'GET /' + b'p' * 65510 + b' HTTP/1.1', b'GET /' + b'p' * 65600 + b' HTTP/1.1', b'GET /?a=/&b HTTP/1.1', b'GET /\\"\' HTTP/1.1'):
        yield first + b'\r\n' + h + b'\r\n'
        yield first + b'\n' + h + b'\n'
    for more in (b'Content-Length: 0', b'Content-Length: 3', b'Content-Length: +3', b'Content-Length: 03', b'Content-Length: ', b'Content-Length:  3 ', b'Content-Length: 3\r\nContent-Length: 3', b'Content-Length: 3, 3', b'Content-Length: 3x',
                 b'Content-Length: 2001', b'Content-Length: 2000000000000000000000000', b'content-LENGTH: 3', b'Transfer-Encoding: identity\r\nContent-Length: 3', b'Transfer-Encoding: ', b'Expect: 100-continue\r\nContent-Length: 3',
                 b'Origin: http://127.0.0.1:PORT\r\nContent-Length: 3', b'Origin: http://localhost:PORT\r\nContent-Length: 3', b'Origin: http://127.0.0.1:PORT\r\nOrigin: null\r\nContent-Length: 3', b'Sec-Fetch-Site: same-site\r\nContent-Length: 3',
                 b'Sec-Fetch-Site: none\r\nContent-Length: 3', b'Sec-Fetch-Site: \r\nContent-Length: 3', b'sec-fetch-site: SAME-ORIGIN\r\nContent-Length: 3', b'X: ' + b'y' * 65530 + b'\r\nContent-Length: 3', b'X: ' + b'y' * 65540 + b'\r\nContent-Length: 3',
                 b'X-1: a\r\n' * 97 + b'Content-Length: 3', b'X-1: a\r\n' * 98 + b'Content-Length: 3', b'X-1: a\r\n' * 99 + b'Content-Length: 3', b'X-1: a\r\n' * 120 + b'Content-Length: 3', b'X: a\r\n b\r\nContent-Length: 3', b'X : a\r\nContent-Length: 3',
                 b'X: \x80\x7e\r\nContent-Length: 3', b'X: \x01\r\nContent-Length: 3', b':\r\nContent-Length: 3', b'Host: 127.0.0.1:PORT\r\nContent-Length: 3', b'Host: LOCALHOST:PORT'):
        for method in (b'POST', b'GET'):
            yield method + b' /m HTTP/1.1\r\n' + h + more + b'\r\n\r\nabc'
    for host in (b'', b'Host: LocalHost:PORT\r\n', b'Host: localhost:PORT\r\n', b'Host:127.0.0.1:PORT\r\n', b'Host:   127.0.0.1:PORT  \r\n', b'Host: 127.0.0.1\r\n', b'Host: 127.0.0.1:0PORT\r\n', b'Host: x\r\n', b'Host: [::1]:PORT\r\n'):
        yield b'POST /h HTTP/1.1\r\n' + host + b'Content-Length: 1\r\n\r\na'
    yield request(b'/body', b'b' * 2000)
    yield request(b'/two') + request(b'/three')   # the second is not read
    yield b'\r\n' + request(b'/two')
    for path in (b'/twice', b'/other', b'/bad', b'/stop', b'/stop/a', b'/log/a', b'/names', b'/never', b'/long', b'/log/b', b'/names'):
        yield request(path, b'1')
    yield b'\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03' + bytes(range(256)) + b'\r\n\r\n'


def same(ref, own):
    n = wrong = 0
    for q in requests():
        for shut in (False, True):
            whole = b'\r\n\r\n' in q or b'\n\n' in q
            a, b = ref.raw([q], shut or not whole), own.raw([q], shut or not whole)
            n += 1
            if a != b:
                wrong += 1
                wrong < 9 and print('     ', q[:90], len(q), shut, '\n        ref', a[:260], '\n        own', b[:260])
    check(f'{n} raw requests: the same bytes from both sides, but for the date', wrong == 0, wrong or '')
    q, k = request(b'/cut', b'abcdef', more=b'Origin: http://127.0.0.1:PORT\r\n'), 0
    wrong = [i for i in range(len(q)) if ref.raw([q[:i]], True) != own.raw([q[:i]], True)]
    check(f'{len(q)} requests that end after each byte: the same', not wrong, wrong)
    want = own.raw([q])
    r = q.replace(b'PORT', b'%d' % own.port)
    wrong = [i for i in range(1, len(r)) if own.raw([r[:i], r[i:]], pause=.002) != want] + [0] * (own.raw([r[i:i + 1] for i in range(len(r))]) != want)
    check(f'{len(r)} requests in two parts at each byte, one in single bytes', not wrong and b'200 OK' in want, wrong)


def journals(ref, own):
    a, b = ([e[:2] + e[3:] for e in real.entries_of(open(s.folder + '/j', 'rb').read())[0]] for s in (ref, own))
    check(f'the same journal of {len(a)} entries', a == b and a, (a, b) if a != b else '')


def at_once(own, n=100):
    got, before = {}, own.use()
    cs = [own.connect() for _ in range(n)]
    for i, c in enumerate(cs):
        c.sendall(request(b'/log/%d/' % i, b'x' * i).replace(b'PORT', b'%d' % own.port))
    for i, c in enumerate(cs):
        with c:
            data = b''
            while more := c.recv(65536):
                data += more
            got[i] = data.startswith(b'HTTP/1.0 200 OK\r\n') and data.endswith(b'POST /log/%d/\n' % i + b'x' * i)
    check(f'{n} connections at once', all(got.values()), [i for i in got if not got[i]] or '')
    check('  and as many descriptors afterwards', before[1] == own.use()[1])


def slow(own, wait):
    silent = [own.connect() for _ in range(40)]
    for c in silent[:20]:
        c.sendall(b'POST / HTTP/1.1\r\nHo')
    began = time.time()
    for i in range(50):
        assert b'200 OK' in own.raw([request(b'/x')])
    took = time.time() - began
    check(f'40 silent clients do not hold up 50 others ({took * 20:.1f} ms each)', took < 1)
    more = [own.connect() for _ in range(60)]   # now every place is taken
    began = time.time()
    good = b'200 OK' in own.raw([request(b'/x')])
    took = time.time() - began
    check(f'100 silent clients hold the next one up for {took:.2f} s, two times --wait at most', good and took < 2 * wait + .3)
    for c in silent + more:
        c.close()


def rounds(own):
    t = threading.Thread(target=lambda: got.append(own.raw([request(b'/wait')])))
    got = []
    t.start()
    time.sleep(.2)
    free = own.raw([request(b'/free')])
    t.join()
    check('a reply to an earlier request', got[0].endswith(b'\r\n\r\nfree') and b' 201 Created\r\n' in free and free.endswith(b'{}'), (got, free))
    before = own.raw([request(b'/names')])
    said = own.said()
    for path, word in ((b'/large', 'limit\n'), (b'/long', 'stop\n'), (b'/stop', 'stop\n')):
        began = time.time()
        got = own.raw([request(path)])
        now = own.said()
        check(f'{path.decode()} is dropped, 500, {time.time() - began:.2f} s', got.startswith(b'HTTP/1.0 500 Internal Server Error\r\n') and got.endswith(b'failed') and now[len(said):] in ('limit\n', 'stop\n'), (got, now[len(said):]))
        said = now
    check('  and the state is as before', own.raw([request(b'/names')]) == before)
    with own.connect() as c:   # gone before the reply
        c.sendall(request(b'/log/gone').replace(b'PORT', b'%d' % own.port))
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b'\1\0\0\0\0\0\0\0')
    check('a client that is gone', b'200 OK' in own.raw([request(b'/x')]))


def many(own, n, path, clients=8, cut=False):
    """n requests; the times in ms, sorted. cut: --wait is so short that a connection may end without an answer."""
    times, lock = [], threading.Lock()
    q = request(path).replace(b'PORT', b'%d' % own.port)

    def run(k):
        mine = []
        for _ in range(k):
            began = time.perf_counter()
            try:
                with own.connect() as c:
                    c.sendall(q)
                    while c.recv(65536):
                        pass
            except (ConnectionResetError, BrokenPipeError):
                if not cut:
                    raise
            mine.append((time.perf_counter() - began) * 1000)
        with lock:
            times.extend(mine)
    ts = [threading.Thread(target=run, args=(n // clients,)) for _ in range(clients)]
    began = time.time()
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    return n / (time.time() - began), sorted(times)


def flat(own, n, path):
    many(own, 500, path)
    before = own.use()
    rate, times = many(own, n, path)
    after = own.use()
    check(f'{n} times {path.decode()}: {rate:.0f} a second, half in {times[len(times) // 2]:.2f} ms, 99% in {times[len(times) * 99 // 100]:.2f} ms; storage {before[0]} -> {after[0]} KB, descriptors {before[1]} -> {after[1]}',
          (CHECKING or after[0] < before[0] + 3000) and after[1] == before[1])


def begins(ref, own, d):
    """What a service says when it does not begin."""
    with socket.socket() as c:
        c.bind(('127.0.0.1', 0))
        c.listen()
        taken = c.getsockname()[1]
        os.makedirs(d + '/box')
        full = [f'db={d}/k', 'g=gate', 'c=clock', 'r=random', 'out=0']
        cases = {'no ' + g: full[:i] + full[i + 1:] for i, g in enumerate(full)}
        cases |= {g: full + [g] for g in ('x=1', 'out=0', 'g=gate', 'c=clock', 'db=' + d + '/l')}
        cases |= {g: [x for x in full if x[:2] != g[:2]] + [g] for g in ('out=', 'out=65536', 'out=01', 'out=x', 'out=-1', f'out={taken}', 'g=x', 'c=x', 'r=1', 'db=', f'db={d}/no/j', f'db={d}/box', f'db={d}/k.lock', f'db={d}/k.rewrite')}
        cases = {k: ([x for g in v for x in ('--grant', g)], []) for k, v in cases.items()}
        grants = cases['no x=1'][0] if 'no x=1' in cases else [x for g in full for x in ('--grant', g)]
        for more in (['--tick'], ['--tick', '0'], ['--tick', 'x'], ['--wait', '0'], ['--wait', '-1'], ['--most', '0'], ['--most', 'x'], ['--tick', '05'], ['--no'], ['--log', d + '/k'], ['--log', d + '/x/y'], ['--wait', '99999999999999999999'], ['--grant', 'a']):
            cases[' '.join(more)] = (grants, more)
        for name, (g, more) in cases.items():
            got = []
            for side in (ref, own):
                p = subprocess.Popen(side[:1] + g + more if len(side) == 1 else side[:2] + g + more + side[2:], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                line = p.stdout.readline()
                line and p.send_signal(signal.SIGTERM)
                out, err = p.communicate(timeout=20)
                got.append((p.returncode, bool(line), out, err.decode()))
            if got[0][0] == 2 and 'usage' in got[0][3].lower():
                got = [(x[0], x[1], x[2]) for x in got]
            check('begin: ' + name.replace(d, 'D'), got[0] == got[1], got if got[0] != got[1] else '')


def starts(command, d):
    """start that gives Err or stops, and a port of its own"""
    head = '(data S (S (n int)))\n(fn start ((db store)) (res S) (ensures true) (let a (do db size) %s))\n(fn turn ((st S) (ev Event) (out post)) S (ensures true) st)\n'
    for k, body in enumerate(('(Err S (Fault (code 103) (what "no luck")))', '(Ok (S (n (/ 1 (- a a)))))', '(if (= a 0) (Ok (S (n a))) (Ok (S (n 0))))')):
        got = []
        for side in ('ref', 'own'):
            c = command(f'{d}/s{k}.mlt', head % body)[side == 'own']
            args = ['--grant', f'db={d}/{side}{k}', '--grant', 'out=0']
            p = subprocess.Popen(c[:1] + args if len(c) == 1 else c[:2] + args + c[2:], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            line = p.stdout.readline()
            line and p.send_signal(signal.SIGTERM)
            out, err = p.communicate(timeout=20)
            got.append((p.returncode, bool(line), out, err.decode().split('\n')[0], [e[:2] + e[3:] for e in real.entries_of(open(f'{d}/{side}{k}', 'rb').read())[0]]))
        check(f'start: {body[:12]}', got[0] == got[1], got if got[0] != got[1] else got[0][0])


def folders(command, d):
    """start with two folders, a store and --log, and the time limit inside the actions of a journal"""
    c, s = command(d + '/f.mlt', FILES), []
    for side, x in zip(('fr', 'fo'), c):
        top = f'{d}/{side}'
        for f in ('one', 'two'):
            os.makedirs(f'{top}/{f}/in')
            with open(f'{top}/{f}/in/seen', 'w') as h:
                h.write('<' + f + '>')
        s.append(Side(x, top, '--log', top + '/log', '--wait', '300', grants=[f'one={top}/one', f'db={top}/j', f'two={top}/two', 'g=gate', 'out=0']))
    ref, own = s
    path = d + '/fo/j'
    try:
        a, b = ([x.raw([request(b'/add')]) for _ in range(400 if x is own else 1)][0] for x in s)
        check('start reads two folders', a == b and b'<one><two> in/' in b, (a, b))
        before, held = own.use(), real.entries_of(open(path, 'rb').read())[0]
        for op in (b'/adds', b'/saves', b'/erases') * (25 if LONG else 3):
            got = own.raw([request(b'/spin' + op)])[9:12]
            good = got == b'500' and own.p.poll() is None and b'200 OK' in own.raw([request(b'/add')])
            now = real.entries_of(open(path, 'rb').read())[0]
            good or check('a round of ' + op.decode(), False, (got, own.said()[-200:]))
            if now[:-1] != held:
                check('the journal after ' + op.decode(), False, (len(held), len(now)))
            held = now
        check(f'the time ends rounds that write to the journal: {len(held)} entries, none of them; descriptors {before[1]} -> {own.use()[1]}', before[1] == own.use()[1])
        check('  SIGTERM', (ref.end(), own.end()) == (0, 0))
        again = Side(c[0], d + '/fo', '--log', d + '/fo/log', grants=[f'one={d}/fo/one', f'db={path}', f'two={d}/fo/two', 'g=gate', 'out=0'])
        check('  and ref.py opens its journals', again.end() == 0)
    finally:
        for x in s:
            x.p.poll() is None and x.p.kill()


def children(own):
    """The processes of the program besides itself; the dead that nobody waited for have lost their path."""
    rows = [x.split(None, 2) for x in subprocess.run(['ps', '-axo', 'pid,ppid,command'], capture_output=True, text=True).stdout.splitlines()[1:]]
    return {int(a) for a, b, c in rows if int(a) != own.p.pid and (int(b) == own.p.pid or c.startswith(own.p.args[0])) and not c.startswith('ps ')}


def in_time(good, seconds=3):
    end = time.time() + seconds
    while not good() and time.time() < end:
        time.sleep(.01)
    return good()


def with_par(command, d):
    """par in start and turn: a round that ends in the middle of it leaves nothing, and no worker becomes a second service."""
    global COMPILER
    plain, text = COMPILER, open(os.path.join(os.path.dirname(HERE), 'compiler/compiler.mlt')).read()
    for name, value in (('par_wait', '() int (ensures true) -1'), ('checking', f"() bool (ensures true) {'true' if CHECKING else 'false'}")):
        text, n = re.subn(rf'(?m)^\(fn {name} .*$', f'(fn {name} {value})', text)
        assert n == 1
    COMPILER = command(d + '/eager.mlt', text)[1][0]   # workers for every par
    r, o = command(d + '/par.mlt', PAR)
    COMPILER = plain
    g = lambda name, port=0: [f'db={d}/{name}/j', 'g=gate', f'out={port}']
    sides = []
    tell = lambda name, good, why='': check(name, good, '' if good else why)

    def side(command, name, *more, port=0):
        sides.append(Side(command, d + '/' + name, *more, grants=g(name, port)))
        return sides[-1]

    def busy(own):
        """A client whose round computes for ever, and the workers with their guard."""
        c = own.connect()
        c.sendall(request(b'/long').replace(b'PORT', b'%d' % own.port))
        in_time(lambda: len(children(own)) > 2)
        time.sleep(.1)
        return c, children(own)
    try:
        ref, own = side(r, 'pr'), side(o, 'po')
        for path in (b'/a', b'/quick', b'/b', b'/quick', b'/c'):
            a, b = ref.raw([request(path)]), own.raw([request(path)])
            tell(f'par in a round, {path.decode()}', a == b and b' 500 ' in a if path == b'/quick' else a == b and b' 200 ' in a, (a, b))
        tell('  SIGTERM', (ref.end(), own.end()) == (0, 0) and not children(own))
        journals(ref, own)

        own = side(o, 'po', '--wait', '1500')
        first, said = own.raw([request(b'/a')])[-7:], ''
        before = own.use()[1]
        for path, word in ((b'/stop', 'stop\n'), (b'/large', 'limit\n'), (b'/long', 'stop\n'), (b'/killed', 'limit\n')):
            began = time.time()
            if path == b'/killed':
                c, kids = busy(own)
                files = {k: subprocess.run(['lsof', '-a', '-p', str(k), '-d', '0-9999', '-F', 'f'], capture_output=True, text=True).stdout.count('\nf') for k in kids}
                guard = [k for k in kids if files[k] == 1]
                [os.kill(k, signal.SIGKILL) for k in kids - set(guard)]
                got = b''
                while more := c.recv(4096):
                    got += more
                c.close()
            else:
                got = own.raw([request(path)])
            took, now, left = time.time() - began, own.said(), children(own)
            tell(f'{path.decode()} in par: 500 in {took:.2f} s, no process or descriptor left', b' 500 ' in got and now[len(said):] in ((word, 'stop\n') if path == b'/large' else (word,)) and not left and own.use()[1] == before and took < 10, (got, now[len(said):], left, own.use(), before))
            said = now
        last = own.raw([request(b'/a')])[-7:]
        tell('  and the state and the journal are as before', int(last) == int(first) + 1001, (first, last))
        for n, path in ((20000 if LONG else 1000, b'/stop'), (20000 if LONG else 500, b'/quick')):
            flat(own, n, path)
            tell('  no process left', not children(own), children(own))
        tell('  and par goes on', int(own.raw([request(b'/a')])[-7:]) == int(last) + 1001)
        c, kids = busy(own)
        tell('  with workers', len(kids) > 2, kids)
        began = time.time()
        tell('SIGTERM in a par ends the service after the round', own.end() == 0 and time.time() - began < 3 and in_time(lambda: not children(own)), children(own))
        c.close()

        for wait in (1, 2, 3, 5):   # the time ends while the workers are started, at work and collected
            own = side(o, 'po', '--wait', str(wait))
            own.raw([request(b'/long')])
            before = own.use()
            many(own, 5000 if LONG else 400, b'/long', 1, True)
            many(own, 5000 if LONG else 400, b'/a', 1, True)
            after, left = own.use(), children(own)
            tell(f'--wait {wait} in a par, again and again: storage {before[0]} -> {after[0]} KB, descriptors {before[1]} -> {after[1]}', not left and before[1] == after[1] and (CHECKING or after[0] < before[0] + 3000), left)
            tell('  SIGTERM', own.end() == 0)

        own = side(o, 'po', '--wait', '20000')
        silent = [own.connect() for _ in range(20)]
        c, kids = busy(own)
        files = [subprocess.run(['lsof', '-a', '-n', '-P', '-p', str(k), '-d', '0-9999', '-F', 'ftn'], capture_output=True, text=True).stdout for k in kids]
        tell('no worker holds a connection, the port or the journal', len(kids) > 2 and all(1 <= f.count('\nf') <= 2 and f.count('\nf') == f.count('\ntunix') for f in files), files)
        for k in kids:
            for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM, signal.SIGPIPE):
                os.kill(k, sig)
        time.sleep(.2)
        tell('  and none minds a signal that is for the service', children(own) == kids, (kids, children(own)))
        own.p.kill()
        own.p.wait()
        again = side(o, 'po', port=own.port)
        tell('killed in a par: the port and the journal are free at once', b' 200 ' in again.raw([request(b'/a')]))
        tell('  and no worker is left', in_time(lambda: not {k for k in kids & children(own) if k != again.p.pid}), kids)
        for x in silent + [c]:
            x.close()
        again.end()
    finally:
        for s in sides:
            s.p.poll() is None and s.p.kill()


def full(command, d):
    """A state that fills the storage: a request that finds no room for its head costs its own connection only. And no descriptors."""
    exe = command(d + '/full.mlt', FULL)[1][0]
    code = open(exe, 'rb').read()   # with 32 MB of storage instead of 4 GB: lsr x7, x27, 29 and lsr x17, x27, 29
    for reg in (7, 17):
        a, b = ((0xd340ff60 + (n << 16) + reg).to_bytes(4, 'little') for n in (29, 22))
        assert a in code
        code = code.replace(a, b)
    os.remove(exe)
    with open(exe, 'wb') as f:
        f.write(code)
    os.chmod(exe, 0o755)
    subprocess.run(['codesign', '-f', '-s', '-', exe], check=True, capture_output=True)
    with open(d + '/few', 'w') as f:
        f.write(f'#!/bin/sh\nulimit -n 14\nexec {exe} "$@"\n')
    os.chmod(d + '/few', 0o755)
    own = Side([exe], d + '/fill', '--wait', '3000', grants=['out=0'])
    few = Side([d + '/few'], d + '/fill', '--wait', '60000', grants=['out=0'])
    try:
        for path in (b'/big', b'/mid', b'/small'):
            n = 0
            while b' 200 ' in own.raw([request(path)]):
                n += 1
        count = own.raw([request(b'/')])[-7:]
        waiting = own.connect()
        waiting.sendall(request(b'/').replace(b'PORT', b'%d' % own.port)[:-3])
        began = time.time()
        got = [own.raw([request(b'/', more=b'X: ' + b'y' * 60000 + b'\r\n')]) for _ in range(20)]
        took = (time.time() - began) / 20 * 1000
        check(f'no room for a head of 60000 bytes: 500, {took:.0f} ms each', all(b' 500 ' in x or CHECKING and b' 200 ' in x for x in got) and own.p.poll() is None, (got[:2], own.said()[-60:], own.p.poll()))
        waiting.sendall(b'\n\r\n')
        rest = b''
        while more := waiting.recv(4096):
            rest += more
        waiting.close()
        check('  another connection and the state are as before', rest[-7:] == count == own.raw([request(b'/')])[-7:] and int(count) > 3, (rest, count))
        check('  SIGTERM', own.end() == 0)

        cs = [few.connect() for _ in range(20)]
        cpu = lambda: sum(float(x) * 60 ** i for i, x in enumerate(reversed(subprocess.run(['ps', '-o', 'time=', '-p', str(few.p.pid)], capture_output=True, text=True).stdout.strip().split(':'))))
        time.sleep(.2)
        before = cpu()
        time.sleep(1)
        used = cpu() - before
        check(f'more clients than descriptors: {used:.2f} s of the processor in a second', used < .2)
        for c in cs:
            c.close()
        check('  and the next one is served', b' 200 ' in few.raw([request(b'/')]) and few.end() == 0)
    finally:
        for s in (own, few):
            s.p.poll() is None and s.p.kill()


def main():
    with tempfile.TemporaryDirectory() as d:
        d = os.path.realpath(d)

        def command(name, text):
            with open(name, 'w') as f:
                f.write(text)
            r = subprocess.run([COMPILER], input=text.encode(), capture_output=True)
            assert (r.returncode, r.stderr) == (0, b''), (r.returncode, r.stdout[:20], r.stderr)
            with open(name[:-4], 'wb') as f:
                f.write(r.stdout)
            os.chmod(name[:-4], 0o755)
            return [sys.executable, os.path.join(CORE, 'ref.py'), name], [name[:-4]]
        r, o = command(d + '/p.mlt', PROGRAM)
        sides = []
        try:
            begins(r, o, d)
            starts(command, d)
            folders(command, d)
            with_par(command, d)
            full(command, d)
            limits = ('--most', '2000', '--wait', '500')
            patient = ('--most', '2000', '--wait', '4000')   # these ask what is answered, not how soon: on a busy machine a round takes longer than 500 ms
            ref, own = Side(r, d + '/r', *patient), Side(o, d + '/o', *patient)
            sides += [ref, own]
            same(ref, own)
            at = own.use()
            check('SIGTERM', (ref.end(), own.end()) == (0, 0))
            journals(ref, own)
            own = Side(o, d + '/o', '--most', '2000', '--wait', '25000')   # each request waits for the disk; the 64th waits longest and gets 504 when it is slow
            sides.append(own)
            at_once(own)
            check('SIGTERM', own.end() == 0)
            own = Side(o, d + '/o', *patient)
            sides.append(own)
            rounds(own)
            check('SIGTERM', own.end() == 0)
            own = Side(o, d + '/o', *limits)
            sides.append(own)
            slow(own, .5)
            flat(own, 100000 if LONG else 4000, b'/x')
            flat(own, 1000000 if LONG else 4000, b'/stop')
            flat(own, 20000 if LONG else 1000, b'/keep')   # /log lets the state itself grow
            check('SIGINT', own.end(signal.SIGINT) == 0)
            began = time.time()
            own = Side(o, d + '/t', '--tick', '50')
            ready = time.time()
            sides.append(own)
            time.sleep(1.02)
            n = int(own.raw([request(b'/ticks')])[-7:])
            now = time.time()
            check(f'{n} times Tick in {now - ready:.2f} s, one each 50 ms', 17 <= n <= (now - began) / .05)
            own.end()
        finally:
            for s in sides:
                s.p.poll() is None and s.p.kill()
    print(f'{bad} wrong')
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
