"""The real outside for the reference runner (docs/03-core-spec.md, section 12.8): what --grant gives, the journal file,
and the service on 127.0.0.1. Started by ref.py --grant; the worlds here have the methods of the fakes in ref.py."""
import argparse, errno, fcntl, http.client, http.server, io, os, queue, re, signal, socket, socketserver, stat, struct, sys, threading, time
import urllib.error, urllib.request, zlib

import ref
from ref import CTX, Cap, ERR, Fail, OK, STACK, USED, Val, use

HEAD, MARK = b'journal1', b'complete'        # the first 8 bytes of a journal, and the last 8 of each round in it
ROUND, RECORD, CHECK = struct.Struct('<qI'), struct.Struct('<8q'), struct.Struct('<I')
KINDS = ('Added', 'Saved', 'Erased')
CONNECTIONS = 64
FAILED = b'%d text\nfailed'
TYPES = {b'html': 'text/html', b'text': 'text/plain', b'json': 'application/json', b'css': 'text/css', b'js': 'text/javascript', b'svg': 'image/svg+xml', b'png': 'image/png'}
FORM = {'files': 'DIR', 'net': 'http://HOST/ or https://HOST/', 'store': 'FILE', 'clock': 'clock', 'random': 'random', 'gate': 'gate', 'term': 'term',
        'post': 'PORT', 'actor': 'WHO'}
START = re.compile(b'https?://' + ref.HOST.pattern.partition(b'://')[2], re.I)


class NoStart(Exception):
    def __init__(self, what, where, why, want, fix):
        self.lines = ['limit', 'what: ' + what, 'where: ' + where, 'why: ' + why, 'want: ' + want, 'fix: ' + fix]


# ---------- the disk ----------

def sync(fd):
    """Wait until the disk has it. macOS keeps data in the disk's own memory after fsync."""
    if hasattr(fcntl, 'F_FULLFSYNC'):
        fcntl.fcntl(fd, fcntl.F_FULLFSYNC)
    else:
        os.fsync(fd)


def sync_folder(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        sync(fd)
    finally:
        os.close(fd)


def write(fd, data, start=0):
    data = memoryview(data)
    while data:
        n = os.pwrite(fd, data, start)
        data, start = data[n:], start + n


def group(entries):
    """The bytes of one round."""
    out = []
    for kind, no, time_, who, *rest in entries:
        from_, topic, body = {'Added': rest, 'Saved': [b'', b''] + rest, 'Erased': [b''] * 3}[kind]
        parts = (who, from_, topic, body)
        r = RECORD.pack(RECORD.size + sum(map(len, parts)) + CHECK.size, no, time_, KINDS.index(kind) + 1, *map(len, parts)) + b''.join(parts)
        out.append(r + CHECK.pack(zlib.crc32(r)))
    size = struct.pack('<q', sum(map(len, out)))
    return b''.join([size, CHECK.pack(zlib.crc32(size))] + out + [MARK])


class Damaged(Exception):
    """The place (a byte of the file) and what is wrong there."""


def entries_of(data):
    """The entries of a journal and where its last complete round ends. Only a round that the file ends inside of is left out."""
    if data[:len(HEAD)] != HEAD:
        raise Damaged(0, 'the file does not start as a journal')
    pos, entries = len(HEAD), []
    while len(data) - pos >= ROUND.size:
        size, crc = ROUND.unpack_from(data, pos)
        if not any(data[pos:pos + ROUND.size]) and not any(data[pos:]):
            break   # the disk made room for the round and never got its bytes
        if crc != zlib.crc32(data[pos:pos + 8]) or size <= 0:
            raise Damaged(pos, 'the size of a round does not match its checksum')
        at, end = pos + ROUND.size, pos + ROUND.size + size
        if end + len(MARK) > len(data) or end + len(MARK) == len(data) and not any(data[end:]):
            break
        if data[end:end + len(MARK)] != MARK:
            raise Damaged(end, 'the mark that ends a round is wrong')
        while at < end:
            if end - at < RECORD.size + CHECK.size:
                raise Damaged(at, 'a record does not fit in its round')
            size, no, time_, kind, *lens = RECORD.unpack_from(data, at)
            if min(lens) < 0 or size != RECORD.size + sum(lens) + CHECK.size or size > end - at:
                raise Damaged(at, 'the sizes in a record do not agree')
            if CHECK.unpack_from(data, at + size - CHECK.size)[0] != zlib.crc32(data[at:at + size - CHECK.size]):
                raise Damaged(at, 'a record does not match its checksum')
            if no != len(entries) + 1 or kind not in (1, 2, 3) or kind > 1 and any(lens[1:3]) or kind == 3 and lens[3]:
                raise Damaged(at, f'a record that is not entry {len(entries) + 1}')
            texts, cut = [], at + RECORD.size
            for n in lens:
                texts.append(data[cut:cut + n])
                cut += n
            who, from_, topic, body = texts
            entries.append((KINDS[kind - 1], no, time_, who) + {1: (from_, topic, body), 2: (body,), 3: ()}[kind])
            at += size
        pos = end + len(MARK)
    return entries, pos


class Journal:
    """A journal file with one writer. PATH.lock is locked while it is open and is never removed; PATH.rewrite is the next file while it is written."""
    def __init__(self, path):
        self.path, self.fd, self.lost, self.error = os.path.realpath(path), None, False, ''
        self.lock = os.open(self.path + '.lock', os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
        fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        left = os.path.lexists(self.path + '.rewrite')
        if not os.path.lexists(self.path):
            if left:   # it may be all that is left of the journal
                raise OSError(f'it is missing, but {self.path}.rewrite is there; look at that file and move it away')
            if not self.rewrite([]):
                raise OSError(self.error)
        if self.fd is None:
            self.fd = os.open(self.path, os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK)
        if not self.alone():
            raise OSError(self.error)
        with open(self.fd, 'rb', closefd=False) as f:
            data = f.read()
        self.entries, self.end = entries_of(data)
        if self.end < len(data):
            os.ftruncate(self.fd, self.end)
            sync(self.fd)
        if left:   # by a writer that was killed; it may hold what was erased later
            os.unlink(self.path + '.rewrite')

    def alone(self):
        """Whether the journal is a file with one name. Under a second name there is a second lock, and erased text would stay."""
        st = os.fstat(self.fd)
        if stat.S_ISREG(st.st_mode) and st.st_nlink == 1:
            return True
        self.error = f'it has {st.st_nlink} names (hard links), and a journal has one' if stat.S_ISREG(st.st_mode) else 'not a file'
        return False

    def add(self, entries):
        """Write one round at the end of the file. False when that failed; the file is then as before."""
        if self.lost:
            return False
        data = group(entries)
        try:
            write(self.fd, data, self.end)
            sync(self.fd)
        except OSError as e:
            self.error = str(e)
            try:
                os.ftruncate(self.fd, self.end)
                sync(self.fd)
            except OSError:
                self.lost = True   # nobody knows what the disk holds: no more rounds until it is opened again
            return False
        self.end += len(data)
        return True

    def rewrite(self, entries):
        """Put a new file with these entries, as one round, in the place of the old one."""
        if self.lost or self.fd is not None and not self.alone():
            return False
        data, new, fd, moved = HEAD + (group(entries) if entries else b''), self.path + '.rewrite', None, False
        try:
            fd = os.open(new, os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            write(fd, data)
            sync(fd)
            os.rename(new, self.path)
            moved = True
            sync_folder(os.path.dirname(self.path))
        except OSError as e:
            self.error, self.lost = str(e), moved
            if fd is not None:
                os.close(fd)
                if not moved:
                    os.unlink(new)
            return False
        if self.fd is not None:
            os.close(self.fd)
        self.fd, self.end = fd, len(data)
        return True


# ---------- the worlds ----------

def now():
    return time.time_ns() // 1000000


class Quiet(list):
    """The log of a real world: only tests ask what was acted."""
    def append(self, line):
        pass


class RealStore(ref.FakeStore):
    def __init__(self, path):
        self.log, self.journal = Quiet(), Journal(path)
        self.entries = self.journal.entries
        self.begin()

    def time(self):
        return now()

    def begin(self):
        self.old, self.n = None, len(self.entries)

    def changed(self):
        return self.old is not None or len(self.entries) > self.n

    def erase(self, fn, root, who, no):
        old = self.entries.copy()
        super().erase(fn, root, who, no)
        self.old = self.old or old
        return no

    def drop(self):
        if self.old is not None:
            self.entries = self.old
        del self.entries[self.n:]
        self.old = None

    def keep(self):
        return self.journal.add(self.entries[self.n:]) if self.old is None else self.journal.rewrite(self.entries)


CODES = {errno.ENOENT: 1, errno.EEXIST: 2, errno.ENOSPC: 5, errno.EDQUOT: 5, errno.EFBIG: 5,
         **dict.fromkeys((errno.EACCES, errno.EPERM, errno.EROFS, errno.ELOOP, errno.ENOTDIR, errno.ENAMETOOLONG, errno.EILSEQ), 3)}


class RealFiles(ref.FakeFiles):
    """A folder. Every part of a path is opened from the open folder before it, and no link is followed."""
    def __init__(self, name, folder, book):
        self.log, self.name, self.book = Quiet(), name.encode(), book
        self.top = os.open(folder, os.O_RDONLY | os.O_DIRECTORY)

    def look(self, fd, name):
        """What the name is in the open folder: its stat, or None. The list of names tells, because many disks take a for A."""
        if os.fsdecode(name) not in os.listdir(fd):
            return None
        st = os.stat(name, dir_fd=fd, follow_symlinks=False)
        if stat.S_ISLNK(st.st_mode):
            raise Fail(3)
        return st

    def folder(self, path, make=False):
        fd = os.dup(self.top)
        try:
            for part in path.split(b'/') if path else ():
                st = self.look(fd, part)
                if st is None:
                    if not make:
                        raise Fail(1)
                    os.mkdir(part, dir_fd=fd)
                    sync(fd)
                elif not stat.S_ISDIR(st.st_mode):
                    raise Fail(2 if make else 1)
                inner = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
                os.close(fd)
                fd = inner
            return fd
        except BaseException:
            os.close(fd)
            raise

    def within(self, path, work, make=False):
        """Do work(the open folder, the last part of path); what the system says becomes a code of the language."""
        parent, _, name = path.rpartition(b'/')
        try:
            for part in path.split(b'/'):   # a name that is too long gives the same Err to every verb, and only the disk knows its limit
                try:
                    os.stat(part, dir_fd=self.top, follow_symlinks=False)
                except FileNotFoundError:
                    pass
            fd = self.folder(parent, make)
            try:
                return work(fd, name)
            finally:
                os.close(fd)
        except OSError as e:
            raise Fail(CODES.get(e.errno, 6))

    def read(self, fn, root, path):
        def work(folder, name):
            self.must_be_file(self.look(folder, name))
            fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=folder)   # a pipe must not make it wait
            try:
                st = os.fstat(fd)
                self.must_be_file(st)   # it can have changed since look
                use(st.st_size)
                with open(fd, 'rb', closefd=False) as f:
                    return f.read(st.st_size)
            finally:
                os.close(fd)
        return self.within(self.full(root, path), work)

    def must_be_file(self, st):
        if not st or not stat.S_ISREG(st.st_mode):
            raise Fail(3 if st and not stat.S_ISDIR(st.st_mode) else 1)

    def list(self, fn, root, path):
        def work(fd, _):
            out = []
            for name in map(os.fsencode, os.listdir(fd)):
                mode = os.stat(name, dir_fd=fd, follow_symlinks=False).st_mode
                if stat.S_ISDIR(mode) or stat.S_ISREG(mode):
                    out.append(name + b'/' * stat.S_ISDIR(mode))
            use(sum(map(len, out)))
            return sorted(out)
        return self.within(self.full(root, path) + b'/' if path else root, work)

    def change(self, verb, fn, who, path, work, make):
        """Do work between two entries in the log of the runner."""
        def note(topic):
            self.book.begin()
            self.book.append(fn, b'', who, topic, self.name + b':' + path)
            if not self.book.keep():
                self.book.drop()
                raise Fail(6)
        note(verb)
        try:
            self.within(path, work, make)
        except Fail as f:
            note(verb + b' failed %d' % f.args)
            raise
        note(verb + b' ok')

    def new_file(self, folder, data, mode, place):
        """Write data to a new file in the folder, wait for the disk, then place(its name)."""
        name = b'.new-' + os.urandom(8).hex().encode()
        fd = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o666, dir_fd=folder)
        try:
            if mode is not None:
                os.fchmod(fd, mode)
            write(fd, data)
            sync(fd)
            place(name)
        finally:
            os.close(fd)
            try:
                os.unlink(name, dir_fd=folder)
            except FileNotFoundError:
                pass
        sync(folder)

    def create(self, fn, root, who, path, data):
        def work(folder, name):
            if self.look(folder, name):
                raise Fail(2)
            self.new_file(folder, data, None, lambda new: os.link(new, name, src_dir_fd=folder, dst_dir_fd=folder))
        self.change(b'create', fn, who, self.full(root, path), work, True)
        return len(data)

    def replace(self, fn, root, who, path, data):
        def work(folder, name):
            st = self.look(folder, name)
            self.must_be_file(st)
            self.new_file(folder, data, st.st_mode & 0o777, lambda new: os.rename(new, name, src_dir_fd=folder, dst_dir_fd=folder))
        self.change(b'replace', fn, who, self.full(root, path), work, False)
        return len(data)


class RealClock(ref.World):
    def __init__(self):
        self.log = Quiet()

    def now(self, fn, root):
        return now()


class RealRandom(RealClock):
    def bytes(self, fn, root, count):
        use(max(count, 0))
        return os.urandom(max(count, 0))


class RealGate(RealClock):
    actor = ref.FakeGate.actor


def failed_as(work, *args):
    try:
        return work(*args)
    except OSError as e:
        raise Fail(CODES.get(e.errno, 6))


class RealTerm(ref.FakeTerm):
    """The input and the output of the program. There is no buffer for the output, so a question is seen before the wait for its answer."""
    def __init__(self):
        super().__init__()
        self.log = Quiet()

    def more(self):
        return failed_as(os.read, 0, 65536)

    def put(self, data):
        failed_as(ref.put, 1, data)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *_):
        return None   # the answer 3xx itself is then the outcome


OPENER = urllib.request.build_opener(NoRedirect, urllib.request.ProxyHandler({}))


def exchange(dest, data, seconds, most):
    try:
        req = urllib.request.Request(dest.decode('ascii'), data or None, {'Content-Type': 'application/octet-stream'} if data else {})
        with OPENER.open(req, timeout=seconds) as r:
            out = r.read(most + 1)
            if len(out) > most:
                return Fail(5)
            return Fail(6) if r.length else out   # length: what was promised and did not come
    except urllib.error.HTTPError as e:
        e.close()
        return Fail(1 if e.code in (404, 410) else 3 if e.code in (401, 403) or e.code < 400 else 6)
    except (OSError, ValueError, http.client.HTTPException) as e:
        why = getattr(e, 'reason', e)
        return Fail(4 if isinstance(why, TimeoutError) else 1 if isinstance(e, ValueError) or isinstance(why, (ConnectionRefusedError, socket.gaierror)) else 6)   # ValueError: no host has a name of that form


def fetch(allowed, most, dest, data, wait):
    """Send data to dest and return the answer, or raise Fail. wait counts for everything together."""
    if not ref.dest_ok(dest) or not dest.startswith(tuple(allowed)):
        raise Fail(3)
    if wait <= 0:
        raise Fail(4)
    seconds, got = min(wait, 10 ** 9) / 1000, queue.SimpleQueue()
    threading.Thread(target=lambda: got.put(exchange(dest, data, seconds, most)), daemon=True).start()
    try:
        out = got.get(timeout=seconds)
    except queue.Empty:
        raise Fail(4)
    if isinstance(out, Fail):
        raise out
    return out


class RealNet(ref.FakeNet):
    def __init__(self, allowed, most):
        self.log, self.allowed, self.most = Quiet(), allowed, most

    def send(self, dest, data, wait):
        out = fetch(self.allowed, self.most, dest, data, wait)
        use(len(out))
        return out


class RealPost(ref.FakePost):
    """waiting holds the requests without an answer: number -> (where the answer goes, until when it waits)."""
    def __init__(self, allowed, most, events):
        self.log, self.allowed, self.most, self.events, self.waiting = Quiet(), allowed, most, events, {}
        self.begin()

    def begin(self):
        self.held, self.answered, self.dropped = [], set(), False

    def drop(self):
        self.held, self.answered, self.dropped = [], set(), True

    def reply(self, fn, root, id_, data):
        if id_ not in self.waiting or id_ in self.answered:
            return False
        self.answered.add(id_)
        self.held.append((id_, data))
        return True

    def ask(self, fn, root, who, tag, dest, data, wait):
        self.held.append((None, tag, dest, data, wait))
        return tag

    def answer(self, id_, text):
        self.waiting.pop(id_)[0].put(text)

    def fail(self, id_):
        if id_ in self.waiting:
            self.answer(id_, FAILED % 500)

    def send_held(self):
        for id_, *rest in self.held:
            if id_ is not None:
                self.answer(id_, *rest)
            else:   # shortcut: one thread for each ask; a pool when a service asks more than some hundred at once
                threading.Thread(target=self.asked, args=rest, daemon=True).start()

    def asked(self, tag, *rest):
        try:
            got = fetch(self.allowed, self.most, *rest)
        except Fail as f:
            got = f
        self.events.put(('Answer', tag, got))


# ---------- the service ----------

class Within(io.RawIOBase):
    """Reads a connection until one point in time, however slowly the bytes come."""
    def __init__(self, sock, end):
        self.sock, self.end = sock, end

    def readable(self):
        return True

    def readinto(self, room):
        left = self.end - time.monotonic()
        if left <= 0:
            raise TimeoutError
        self.sock.settimeout(left)
        return self.sock.recv_into(room)


REQUEST_LINE = re.compile(rb'[!-~]+ [!-~]+ HTTP/[1-9][0-9]*\.[0-9]+\r?\n')
HEADER_LINE = re.compile(rb"[!#$%&'*+.^_`|~0-9A-Za-z-]+:[\t -~\x80-\xff]*\r?\n")


class Handler(http.server.BaseHTTPRequestHandler):
    """One connection: read one request, hand it to the round, write the one answer."""
    default_request_version = 'HTTP/1.0'   # HTTP/0.9 would send an answer without its code

    def setup(self):
        super().setup()
        self.rfile = io.BufferedReader(Within(self.connection, time.monotonic() + self.timeout))

    def parse_request(self):
        """Check each line as it was received: the library stops at a header line that it cannot read, and hides the rest."""
        self.command, self.request_version, lines = None, self.default_request_version, []
        if not REQUEST_LINE.fullmatch(self.raw_requestline):
            return self.send_error(400)
        while (line := self.rfile.readline(65537)) not in (b'\r\n', b'\n'):
            lines.append(line)
            if len(line) > 65536 or len(lines) > 100:   # the library says 431 to these
                break
            if not HEADER_LINE.fullmatch(line):
                return self.send_error(400)
        rest, self.rfile = self.rfile, io.BytesIO(b''.join(lines) + b'\r\n')
        try:
            return super().parse_request()
        finally:
            self.rfile = rest

    def from_here(self):
        """False for a page of another place, and for a name that another place made to lead here."""
        port, get = self.server.server_address[1], self.headers.get_all
        ends = [f':{port}'] + [''] * (port == 80)   # a browser leaves :80 out
        host = get('Host', [])
        return (host in [[name + end] for name in ('127.0.0.1', 'localhost') for end in ends] and get('Origin', []) in ([], ['http://' + host[0]])
                and (self.command == 'GET' or 'cross-site' not in get('Sec-Fetch-Site', [])))

    def take(self):
        path = self.requestline.split(' ')[1]   # self.path is not what was received: // at its start is made /
        lengths = self.headers.get_all('Content-Length', [] if self.command in ('POST', 'PUT') else ['0'])
        if not self.from_here():
            return self.send_error(403)
        if path[0] != '/':
            return self.send_error(400)
        if len(path) > 2048:
            return self.send_error(414)
        if len(lengths) != 1 or not re.fullmatch('[0-9]{1,18}', lengths[0]) or 'Transfer-Encoding' in self.headers:
            return self.send_error(411)
        if int(lengths[0]) > self.server.most:
            return self.send_error(413)
        body = self.rfile.read(int(lengths[0]))
        if len(body) < int(lengths[0]):
            return self.send_error(400)
        back = queue.SimpleQueue()
        self.server.events.put(('Request', f'{self.command} {path}\n'.encode() + body, (back, time.monotonic() + self.server.wait)))
        self.answer(back.get())

    do_GET = do_POST = do_PUT = do_DELETE = take

    def answer(self, text):
        """Write a text of the form CODE TYPE, a line feed and the body."""
        head, _, body = text.partition(b'\n')
        code, kind = head.split(b' ')
        self.connection.settimeout(self.timeout)   # reading left it with what was left
        self.send_response_only(int(code))   # send_response would tell which server and Python this is
        self.send_header('Date', self.date_time_string())
        self.send_header('Content-Type', TYPES[kind] + '; charset=utf-8' * (kind != b'png'))
        if code not in (b'204', b'304'):   # these two never have a body, and HTTP lets them say no length
            self.send_header('Content-Length', str(len(body)))
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        if self.command != 'HEAD':
            self.wfile.write(body)

    def send_error(self, code, message=None, explain=None):
        self.answer(FAILED % (405 if code == 501 else code))

    def log_message(self, *_):
        pass


class Server(socketserver.ThreadingTCPServer):
    allow_reuse_address = daemon_threads = True
    request_queue_size = CONNECTIONS

    def __init__(self, port, opts, events):
        self.wait, self.most, self.events = opts.wait / 1000, opts.most, events
        self.slots = threading.BoundedSemaphore(CONNECTIONS)
        super().__init__(('127.0.0.1', port), type('Limited', (Handler,), {'timeout': self.wait}))

    def process_request(self, *a):
        self.slots.acquire()
        super().process_request(*a)

    def process_request_thread(self, *a):
        try:
            super().process_request_thread(*a)
        finally:
            self.slots.release()

    def handle_error(self, *_):
        pass   # the other side went away


def say(lines):
    try:
        ref.put(2, ('\n'.join(lines) + '\n').encode('utf-8', 'backslashreplace'))
    except OSError:
        pass


def fresh_round():
    del STACK[:]
    USED[0] = 0   # shortcut: what the state of a service holds is not counted, only what one round makes
    ref.RUN.update(count=0, fail=0, note='')


def serve(fns, state, caps, opts, server, events, stopping):
    """Call turn for each event until something is in stopping. Only this thread runs the program."""
    turn = fns[ref.key('turn')]
    worlds = [caps[n] for n in turn['params'][2:]]
    post, store = [next((c.world for c in worlds if isinstance(c.world, w)), None) for w in (RealPost, RealStore)]
    waiting, last = post.waiting if post else {}, 0
    tick = time.monotonic() + opts.tick / 1000 if opts.tick else None

    def event(name, *vals):
        return Val(CTX['cases'][name][0], list(vals))

    while not stopping:
        clock = time.monotonic()
        for id_ in [i for i, (_, end) in waiting.items() if end <= clock]:
            post.answer(id_, FAILED % 504)
        if tick and tick <= clock:
            tick, e, id_ = clock + opts.tick / 1000, event('Tick', now()), None
        else:
            due = min([end for _, end in waiting.values()] + [tick] * bool(tick), default=None)
            try:
                got = events.get(timeout=None if due is None else due - clock)
            except queue.Empty:
                continue
            id_ = None
            if stopping:
                events.put(got)   # refused below, with all the others
                break
            if got[0] == 'Answer':
                e = event('Answer', got[1], ref.fault(got[2].args[0]) if isinstance(got[2], Fail) else Val(OK, [ref.given('raw', got[2])]))
            else:
                last = id_ = last + 1
                waiting[id_] = got[2]
                if got[2][1] <= time.monotonic():
                    continue   # it waited too long before its turn
                e = event('Request', id_, ref.given('raw', got[1]))
        fresh_round()
        ref.LATE[:] = [time.monotonic() + opts.wait / 1000]
        if store:
            store.journal.error = ''
        try:
            state = ref.one_round(fns, ref.key('turn'), [state, e] + worlds, turn['pos'])
            if store and store.journal.error:
                say([f'journal {store.journal.path}: the round was not written: {store.journal.error}'])
        except (ref.Stop, ref.Limit) as x:
            say(x.lines)
        except RecursionError:
            say(['limit', 'what: program-too-large'])
        except MemoryError:
            say(['limit', 'what: out-of-storage'])
        finally:
            del ref.LATE[:]
        if post and post.dropped:
            post.fail(id_)
        elif post:
            post.send_held()
    for id_ in list(waiting):
        post.fail(id_)
    end, free = time.monotonic() + 1, 0   # let the answers go out
    while server and free < CONNECTIONS and time.monotonic() < end:
        while not events.empty():
            got = events.get()
            if got[0] == 'Request':
                got[2][0].put(FAILED % 500)
        free += server.slots.acquire(timeout=.02)
    return 0


# ---------- launching ----------

def inside(path, folder):
    """Whether the file would lie in the folder. Compares what is there, because one folder can have many spellings."""
    path = os.path.dirname(os.path.realpath(path))
    while True:
        if os.path.exists(path) and os.path.samefile(path, folder):
            return True
        if path == os.path.dirname(path):
            return False
        path = os.path.dirname(path)


def read_grants(opts, asked, where):
    """The grants of the command line by parameter, after every check that touches nothing."""
    def bad(name, why, want):
        raise NoStart('grant-bad', where, f'the grant for {name} {why}', want, 'the command line')
    grants = {}
    for g in opts.grant:
        name, _, value = g.partition('=')
        if name not in asked:
            raise NoStart('grant-unknown', where, f'the program asks for no {name}', 'grants for ' + (', '.join(asked) or 'nothing: it takes no capability'), 'the command line')
        grants.setdefault(name, []).append(value)
    missing = [f'--grant {n}={FORM[t]}' for n, t in asked.items() if n not in grants]
    missing += ['--log FILE'] if 'files' in asked.values() and ref.CTX['logged'] and not opts.log else []
    if missing:
        raise NoStart('grant-missing', where, 'the program asks for ' + ', '.join(f'{n} ({t})' for n, t in asked.items()) + '; not granted: ' + ', '.join(missing),
                      ' '.join(missing), 'the command line')
    for name, t in asked.items():
        vals, want = grants[name], f'--grant {name}={FORM[t]}'
        ports = [v for v in vals if t == 'post' and re.fullmatch('[0-9]{1,5}', v) and int(v) < 65536]
        places = [v for v in vals if v not in ports]
        if t in ('net', 'post'):
            for v in places:
                m = START.match(os.fsencode(v))
                if not m or m.end() != len(os.fsencode(v)):
                    bad(name, f'is {v}', f'--grant {name}=http://HOST/ or https://HOST/, one for each place')
            if t == 'post' and len(ports) != 1:
                bad(name, f'has {len(ports)} ports', want + ' once, and http://HOST/ or https://HOST/ for each place that ask may reach')
        elif len(vals) != 1:
            bad(name, 'is given more than once', want)
        elif t in ('clock', 'random', 'gate', 'term') and vals != [t] or not vals[0]:
            bad(name, f'is {vals[0] or "empty"}', want)
        elif t == 'files' and not os.path.isdir(vals[0]):
            bad(name, f'is {vals[0]}, which is not a folder', want)
        grants[name] = (ports, [os.fsencode(v) for v in places]) if t == 'post' else [os.fsencode(v) for v in vals] if t == 'net' else vals[0]
    kept = [grants[n] for n, t in asked.items() if t == 'store'] + [opts.log] * bool(opts.log)
    for f in kept:
        if os.path.realpath(f).casefold().endswith(('.rewrite', '.lock')):   # casefold: many disks take a for A
            raise NoStart('grant-bad', where, f'{f} has a name that ends in .rewrite or .lock, which are the files beside a journal', 'another name', 'the command line')
    for n, t in asked.items():
        for f in kept if t == 'files' else ():
            if inside(f, grants[n]):
                bad(n, f'holds {f}, which the program could then change', 'a journal and a log outside every granted folder')
    return grants


def open_store(path, where):
    try:
        return RealStore(path)
    except Damaged as e:
        raise NoStart('journal-damaged', f'{path} byte {e.args[0]}', e.args[1], 'a journal as its writer left it', 'a copy of the file from before the damage')
    except BlockingIOError:
        raise NoStart('journal-busy', path, 'another program has it open', 'one writer at a time', 'stop the other program')
    except OSError as e:
        raise NoStart('grant-bad', where, f'{path} cannot be used: {e.strerror or e}', 'a journal file, or a name for a new one', 'the command line')


def launch(argv):
    """Run a program with what the command line grants. Returns the exit code."""
    for fd in 0, 1, 2:   # one that is closed would become the next file that is opened, such as the journal
        try:
            os.fstat(fd)
        except OSError:
            os.open(os.devnull, os.O_RDONLY if fd else os.O_WRONLY)   # the wrong way round, so that using it fails
    ap = argparse.ArgumentParser(prog='ref.py', allow_abbrev=False)
    ap.add_argument('--grant', action='append', metavar='NAME=VALUE')
    ap.add_argument('--log', metavar='FILE')
    ap.add_argument('--tick', type=int, default=0, metavar='MS')
    ap.add_argument('--wait', type=int, default=10000, metavar='MS')
    ap.add_argument('--most', type=int, default=2 ** 20, metavar='BYTES')
    ap.add_argument('file')
    opts = ap.parse_args(argv)
    if opts.tick < 0 or opts.wait <= 0 or opts.most < 0 or max(opts.tick, opts.wait, opts.most) > 10 ** 9:
        ap.error('--tick, --wait and --most take 0 to 1000000000, and --wait more than 0')
    del STACK[:]
    ref.start()
    try:
        fns = ref.check(ref.read(ref.text(opts.file)))
        service = ref.key('turn') in fns
        first = fns[ref.key('start' if service else 'main')]
        asked = dict(zip(first['params'], first['ptypes']))
        if service:
            turn = fns[ref.key('turn')]
            asked = {**dict(list(zip(turn['params'], turn['ptypes']))[2:]), **asked}
        elif not all(t in FORM for t in asked.values()):
            asked = {}
        asked = {str(n): t for n, t in asked.items()}
        where = f"{'start and turn' if service else 'main'} at {ref.at(first['pos'])}"
        grants = read_grants(opts, asked, where)
        if service and 'post' not in asked.values() and not opts.tick:
            raise NoStart('grant-missing', where, 'the service takes no post, so only ticks can reach it; not granted: --tick MS', '--tick MS', 'the command line')

        events, server, caps = queue.SimpleQueue(), None, {}
        for n, t in asked.items():
            if t == 'post':
                try:
                    server = Server(int(grants[n][0][0]), opts, events)
                except OSError as e:
                    raise NoStart('grant-bad', where, f'port {grants[n][0][0]} of 127.0.0.1 cannot be used: {e.strerror}', 'a free port, or 0 for any', 'the command line')
        book = open_store(opts.log, where) if 'files' in asked.values() and opts.log else None
        for n, t in asked.items():
            g = grants[n]
            if t == 'files':
                try:
                    caps[n] = Cap(RealFiles(n, g, book))
                except OSError as e:
                    raise NoStart('grant-bad', where, f'the folder {g} cannot be opened: {e.strerror}', f'--grant {n}=DIR', 'the command line')
                continue
            if t == 'actor':
                caps[n] = Val(ref.ACTOR, [ref.given('seq', os.fsencode(g))])
                continue
            caps[n] = Cap(RealNet(g, opts.most) if t == 'net' else open_store(g, where) if t == 'store'
                          else RealPost(g[1], opts.most, events) if t == 'post' else {'clock': RealClock, 'random': RealRandom, 'gate': RealGate, 'term': RealTerm}[t]())
        fresh_round()
        out = ref.one_round(fns, ref.key('start' if service else 'main'), [caps[n] for n in first['params']], first['pos'])
        if ref.parts(first['ret'])[0] == 'res':
            if out.case is ERR:
                STACK.append([ref.key('start' if service else 'main'), first['pos'], 'body'])
                what = ref.to_bytes(out.vals[0].vals[1], first['body'], {}, 'what of the Err', 'the Err that it ends with')
                try:
                    ref.put(2, what)
                except OSError:
                    pass
                return 2
            out = out.vals[0]
        if not service:
            return 0
        stopping = []
        for s in (signal.SIGTERM, signal.SIGINT):
            signal.signal(s, lambda *_: (stopping.append(True), events.put(('Stop',))))   # the event ends the wait for one
        if server:
            threading.Thread(target=server.serve_forever, daemon=True).start()
        ref.put(1, b'ready' + (b' 127.0.0.1:%d' % server.server_address[1] if server else b'') + b'\n')
        return serve(fns, out, caps, opts, server, events, stopping)
    except ref.Reject as e:
        ref.put(1, ('\n'.join(e.lines) + '\n').encode('utf-8'))
        return 2
    except ref.NotOpened:
        say(['cut off'])
        return 2
    except ref.Stop as e:
        say(e.lines)
        return 1
    except (ref.Limit, NoStart) as e:
        say(e.lines)
    except RecursionError:
        say(['limit', 'what: program-too-large'])
    except MemoryError:
        say(['limit', 'what: out-of-storage'])
    return 3
