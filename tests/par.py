#!/usr/bin/env python3
"""The workers of par, seen from outside: no process, memory or file is left behind, whichever one of them is killed.
Usage: par.py EXE   EXE: a compiled compiler. The tests make another one from it that starts workers for every par of
more than one element, and with checking. Exit 1 when a test fails."""
import fcntl, os, re, resource, signal, subprocess, sys, tempfile, time

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TMP = tempfile.mkdtemp()
SOURCE = open(HOME + '/compiler/compiler.mlt').read()
bad = 0
MAX = 2**63 - 1


def check(name, good, why=''):
    global bad
    bad += not good
    print(('ok    ' if good else 'FAIL  ') + name + ('' if good else f': {why}'))


def made(compiler, source, name):
    out = subprocess.run([compiler], input=source.encode(), capture_output=True)
    if out.returncode:
        raise SystemExit(f'{name}: {out.stderr.decode()}')
    path = f'{TMP}/{name}'
    if os.path.exists(path):   # macOS kills a program written over one that has run
        os.unlink(path)
    with open(path, 'wb') as f:
        f.write(out.stdout)
    os.chmod(path, 0o755)
    return path


def variant(name, *changes):
    s = SOURCE
    for a, b in changes:
        s, n = re.subn(rf'(?m)^\(fn {a} .*$', f'(fn {a} {b})', s)
        assert n == 1, a
    open(f'{TMP}/{name}.mlt', 'w').write(s)
    return made(os.path.abspath(sys.argv[1]), s, name)


EAGER = variant('eager', ('par_wait', '() int (ensures true) -1'))
CHECKED = variant('checked', ('par_wait', '() int (ensures true) -1'), ('checking', '() bool (ensures true) true'))
main = '(fn main () int (ensures true) {})'.format
busy = '(fn busy ((n int)) int (ensures true) (loop i 1 n ((a 1)) (next (bxor (shr a 1) (band i 1023)))))\n'


def run(path, **more):
    p = subprocess.run([path], capture_output=True, stdin=subprocess.DEVNULL, timeout=300, **more)
    return p.returncode, (p.stdout + p.stderr).decode().strip()


def processes(path):
    """pid -> parent of what runs path; the dead that nobody waited for have lost their path and are found by parent."""
    rows = [x.split(None, 3) for x in subprocess.run(['ps', '-axo', 'pid,ppid,stat,command'], capture_output=True, text=True, errors='replace').stdout.splitlines()[1:]]
    here = {int(a): int(b) for a, b, _, c in rows if c.startswith(path)}
    return here | {int(a): int(b) for a, b, c, _ in rows if int(b) in here and int(a) not in here}


def gone(path, seconds=3):
    end = time.time() + seconds
    while processes(path) and time.time() < end:
        time.sleep(.02)
    return not processes(path)


def files(pid):
    out = subprocess.run(['lsof', '-a', '-p', str(pid), '-d', '0-9999', '-F', 'f'], capture_output=True, text=True).stdout
    return sorted(int(x[1:]) for x in out.splitlines() if x[0] == 'f')


def started(path, **more):
    """The program with its workers at work: the process, their pids, the pid of the guard (the first child)."""
    p = subprocess.Popen([path], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **more)
    for _ in range(200):
        time.sleep(.02)
        kids = sorted(a for a, b in processes(path).items() if b == p.pid)
        if len(kids) > 2:
            time.sleep(.1)
            kids = sorted(a for a, b in processes(path).items() if b == p.pid)
            guard = [k for k in kids if len(files(k)) == 1]
            return p, [k for k in kids if k not in guard], guard[0]
    raise SystemExit('no workers were seen: ' + path)


def ended(p):
    out, err = p.communicate(timeout=120)
    return p.returncode, (out + err).decode().strip()


def stop_at(text, place, what, owner):
    return 1, f'stop\nwhat: {what}\nwhere: 1:{text.index(place) + 1} {owner} body'


for kind, compiler in (('', EAGER), (' checked', CHECKED)):
    for name, want, text in [
        ('10000 elements', (0, 'value 50005000'), main('(let r (par i 1 10000 i) (loop k 0 (- (len r) 1) ((s 0)) (next (+ s (at r k)))))')),
        ('nested', (0, 'value 8000'), main('(let r (par i 1 20 (par j 1 20 (par k 1 20 (* i (+ j k))))) (loop k 0 19 ((s 0)) (next (+ s (loop m 0 19 ((t 0)) (next (+ t (len (at (at r k) m)))))))))')),
        ('the smallest stop, others without end', (1, 'stop', '(/ 1 0)', 'divide-by-zero', 'f'), f'(fn f ((i int)) int (ensures true) (loop k 0 {MAX} ((a 0)) (done (and (= i 3) (= k 100000)) (/ 1 0) (next (bxor a k)))))' + main('(len (par i 3 60 (f i)))')),
        ('a stop below a limit', (1, 'stop', '(/ i 0)', 'divide-by-zero', 'f'), '(fn f ((i int)) int (ensures true) (if (= i 9) (/ i 0) (if (= i 40) (len (loop k 0 %d ((s "")) (next (push s k)))) i)))' % MAX + main('(len (par i 1 40 (f i)))')),
        ('huge range that stops', (1, 'stop', '(/ 7', 'divide-by-zero', 'main'), main(f'(len (par i 0 {MAX} (/ 7 (- 5 i))))')),
        ('last names of int', (0, f'value {MAX}'), main(f'(let r (par i {MAX - 30} {MAX} i) (at r 30))')),
    ]:
        got = run(made(compiler, text, 'p'))
        if want[1] == 'stop': want = stop_at(text, *want[2:])
        check(name + kind, got == want, got)

# the second worker cannot be started, though a later one could: no more are started, and what counts them stays right
for name, a, b in [('process', '(if (= fds -1) -1 ($p_fork me))', '(if (or (= fds -1) (= w 1)) -1 ($p_fork me))'), ('socket', '(let fds ($p_pair j) (let pid', '(let fds (if (= w 1) -1 ($p_pair j)) (let pid')]:
    s = open(TMP + '/checked.mlt').read()
    assert s.count(a) == 1, a
    p = subprocess.Popen([made(made(os.path.abspath(sys.argv[1]), s.replace(a, b), 'few'), busy + main('(loop r 1 200 ((s 0)) (let q (par k 1 20 (push "" (* k r))) (next (+ s (+ (len q) (if (= r 200) (busy %d) 0))))))' % MAX), 'few-' + name)], stdin=subprocess.DEVNULL)
    seen = [0, 0]
    for _ in range(400):
        time.sleep(.02)
        seen = [seen[0] + 1 if len(processes(p.args[0])) == 1 else 0, max(seen[1], len(processes(p.args[0])))]
        if seen[0] == 20: break
    check(f'no {name} for the second worker', p.poll() is None and seen[0] == 20 and seen[1] <= 4 and files(p.pid) == [0, 1, 2], (p.poll(), seen, files(p.pid)))
    p.kill(); p.wait()

got = run(made(EAGER, main('(let r (par i 1 12 (loop k 1 5000000 ((s "")) (next (push s (+ k i))))) (loop j 0 11 ((s 0)) (next (+ s (at (at r j) 4999999)))))'), 'big'))
check('480 MB of results', got == (0, 'value 60000078'), got)
# one row held 3000 times: 2.4 GB when each is packed, which no worker can deliver, 800 KB for a loop
got = run(made(EAGER, main('(let r (par i 1 12 (let one (loop k 1 100000 ((s "")) (next (push s (+ k i)))) (loop k 1 3000 ((o (empty (seq seq)))) (next (push o one))))) (+ (len r) (at (at (at r 11) 2999) 0)))'), 'shared'))
check('values too large for a worker', got == (0, 'value 25'), got)
began = time.time()
got = run(made(os.path.abspath(sys.argv[1]), main(f'(len (par i 0 {MAX} i))'), 'huge'))
check('huge range is a limit at once', got == (3, 'limit') and time.time() - began < 20, (got, time.time() - began))
got = run(made(EAGER, main('(len (par i 1 40 (len (loop k 0 %d ((s "")) (next (push s k))))))' % MAX), 'limit'))
check('a limit in a worker', got == (3, 'limit'), got)

# 1000 par one after another, then a long loop in which the program is looked at
p = subprocess.Popen([made(EAGER, busy + main('(loop r 1 1000 ((s 0)) (let q (par k 1 20 (push "" (* k r))) (next (+ s (+ (len q) (if (= r 1000) (busy %d) 0))))))' % MAX), 'again')], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
alone = 0
for _ in range(600):   # it is alone for 20 looks one after another only when all 1000 are over
    time.sleep(.05)
    alone = alone + 1 if len(processes(p.args[0])) == 1 else 0
    if alone == 20: break
size = int(subprocess.run(['ps', '-o', 'rss=', '-p', str(p.pid)], capture_output=True, text=True).stdout or 0)
left, fds = processes(p.args[0]), files(p.pid)
check('1000 par leave no process, file or memory', p.poll() is None and len(left) == 1 and fds == [0, 1, 2] and size < 4000, (p.poll(), left, fds, size))
p.kill(); p.communicate()

long = made(EAGER, busy + main('(len (par i 1 40 (busy (+ i 3000000000))))'), 'long')   # long enough to be found at work on a busy machine
endless = made(EAGER, busy + main('(len (par i 1 40 (busy %d)))' % MAX), 'endless')
lock = open(TMP + '/lock', 'w')
fcntl.flock(lock, fcntl.LOCK_EX)
p, workers, guard = started(endless, pass_fds=[lock.fileno()])
lock.close()
mine = [files(w) for w in workers]
check('a worker has two files, the guard one', all(len(m) == 2 and m[0] > 2 for m in mine) and len(files(guard)) == 1, (mine, files(guard)))
p.kill()
p.wait()
other = open(TMP + '/lock', 'w')
try:
    fcntl.flock(other, fcntl.LOCK_EX | fcntl.LOCK_NB); free = True
except OSError:
    free = False
check('the lock of a killed program is free at once', free)
check('no worker outlives a killed program', gone(endless), processes(endless))
for n in range(300):   # killed while the workers are being started
    p = subprocess.Popen([endless], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(.003 + n * .00003)
    p.kill()
    p.wait()
check('nor one killed while it starts them', gone(endless), processes(endless))
for path, some in (endless, 99), (long, 1):
    p, workers, guard = started(path)
    os.kill(workers[0], signal.SIGKILL)
    for w in workers[1:some]:   # the program ends these too once it sees the first
        try: os.kill(w, signal.SIGKILL)
        except ProcessLookupError: pass
    got = ended(p)
    check('killed workers are a limit', got == (3, 'limit') and gone(path), (got, processes(path)))
p, workers, guard = started(long)
os.kill(guard, signal.SIGKILL)
got = ended(p)
check('without its guard the answer is the same', got == (0, 'value 40') and gone(long), got)
got = run(made(EAGER, main('(let r (par i 1 100 (* i i)) (at r 99))'), 'few'), preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (7, 7)))
check('hardly any files to be had', got == (0, 'value 10000'), got)
user = len(subprocess.run(['ps', '-xo', 'pid='], capture_output=True, text=True).stdout.split())
got = {run(f'{TMP}/few', preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NPROC, (k, k))) for k in [1] + [user + n for n in range(-3, 14)]}
check('hardly any processes to be had', got == {(0, 'value 10000')}, got)
got = subprocess.run(['sh', '-c', f'{TMP}/few <&- >&- 2>&-']).returncode
check('started without files 0 to 2', got == 3, got)   # as every program whose answer cannot be written
print(f'par: {bad} failed')
sys.exit(bad > 0)
