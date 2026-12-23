#!/usr/bin/env python3
"""The programs of tests/native-act.py whose main has capabilities, made by mw, on a Windows machine that ssh reaches and that has Python.

Usage: windows-act.py MW HOST FOLDER [PART ...]   FOLDER is there and ours, with / between its parts; everything goes into FOLDER/act.
The parts of native-act.py run here as they are: core/ref.py works on this machine, and each run of a program goes to the other one
with the files it needs, and what it left comes back. So a journal goes from one system to the other at every turn. The last parts
are only for Windows: names, a listing, links, rights, a network share that leads back to the machine, writers, channels, what is refused, a console, and the app of examples/food. One program at a time (two where one waits for a lock), 20 seconds each;
what takes longer is ended by its number. What section 12.8 says otherwise for Windows stands in otherwise()."""
import hashlib, os, pickle, re, stat, struct, subprocess, sys, threading, time, zlib


# ---- on Windows: windows-act.py serve FOLDER answers one request after the other
def full(path):
    return '\\\\?\\' + os.path.abspath(path)


def put(base, entries, blobs):
    for rel, kind, data in entries:
        p = full(base + '/' + rel) if rel else full(base)
        if kind == 'dir': os.makedirs(p, exist_ok=True)
        elif kind == 'file':
            with open(p, 'wb') as f: f.write(blobs[data])
        elif kind == 'same': os.link(full(base + '/' + data), p)
        elif kind == 'link': os.symlink(data.replace('/', '\\'), p, os.path.isdir(os.path.join(os.path.dirname(p), data)))


def is_link(p):
    return bool(os.lstat(p).st_file_attributes & 0x400)


def gone(p):
    if not os.path.lexists(p): return
    if is_link(p) or not os.path.isdir(p):
        try: os.unlink(p)
        except PermissionError:
            if os.path.isdir(p): os.rmdir(p)
            else: os.chmod(p, 0o600); os.unlink(p)
    else:
        for n in os.listdir(p): gone(p + '\\' + n)
        os.rmdir(p)


def look(base, blobs, only=None):
    out = []
    def walk(p, rel):
        for n in sorted(os.listdir(p)):
            q, r = p + '\\' + n, rel + n
            if only and not rel and not any(n == o or n.startswith(o + '.') for o in only): continue
            if is_link(q): out.append((r, 'link', ''))
            elif os.path.isdir(q): out.append((r, 'dir', '')); walk(q, r + '/')
            else:
                with open(q, 'rb') as f: data = f.read()
                h = hashlib.sha256(data).digest()
                out.append((r, 'file', h if h in blobs else data)); blobs[h] = data
    if os.path.isdir(full(base)): walk(full(base), '')
    return out


def swapper(base):
    """The folder base/box/d and the link base/l to the outside change places until told to stop; then it says how often."""
    over, rounds, made = [], [], []
    def go():
        while not over:
            for a, b in (('box/d', 'box/x'), ('l', 'box/d'), ('box/d', 'l'), ('box/x', 'box/d')):
                while True:   # refused while the program has something in it open
                    try: os.rename(full(base + '/' + a), full(base + '/' + b)); break
                    except PermissionError: time.sleep(0)
                    except FileExistsError:   # create made the folder while the name was free: out of the way with it
                        made.append(1)
                        try: os.rename(full(base + '/box/d'), full(f'{base}/made{len(made)}'))
                        except OSError: time.sleep(0)
            rounds.append(1)
    t = threading.Thread(target=go); t.start()
    return lambda: (over.append(1), t.join(), len(rounds))[2]


def short(p):
    import ctypes
    room = ctypes.create_unicode_buffer(9999)
    ctypes.windll.kernel32.GetShortPathNameW(full(p), room, 9999)
    return room.value.split('\\')[-1]


def link(kind, to, at):
    import _winapi
    if kind == 'junction':   # it can only be made to what is there
        there_ = os.path.isdir(to)
        if not there_: os.mkdir(to)
        _winapi.CreateJunction(os.path.abspath(to), os.path.abspath(at))
        if not there_: os.rmdir(to)
    else: os.symlink(os.path.abspath(to), os.path.abspath(at), os.path.isdir(to))


def race(line, base):
    """The program runs while the folder and the link change places: its end, and how often they did."""
    p = subprocess.Popen(line, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=0x4000)
    stop = swapper(base)
    try: o, e = p.communicate(timeout=20)
    except subprocess.TimeoutExpired: p.kill(); o, e = p.communicate()
    return p.returncode, o, e, stop()


def console(line, typed, wide=400):
    """The program in a console that nobody sees, with typed = [(what must be shown before, how often), text] ...: its end and all that is shown."""
    import ctypes, msvcrt
    from ctypes import wintypes as w
    k = ctypes.WinDLL('kernel32', use_last_error=True)
    k.CreatePseudoConsole.argtypes = [w.DWORD, w.HANDLE, w.HANDLE, w.DWORD, ctypes.POINTER(w.HANDLE)]
    k.ClosePseudoConsole.argtypes = [w.HANDLE]
    k.UpdateProcThreadAttribute.argtypes = [ctypes.c_void_p, w.DWORD, ctypes.c_size_t, w.HANDLE, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_void_p]
    class Start(ctypes.Structure):   # STARTUPINFOEXW
        _fields_ = [('size', w.DWORD), ('names', ctypes.c_void_p * 3), ('numbers', w.DWORD * 8), ('words', w.WORD * 2), ('more', ctypes.c_void_p), ('ends', w.HANDLE * 3), ('list', ctypes.c_void_p)]
    class Made(ctypes.Structure):
        _fields_ = [('process', w.HANDLE), ('thread', w.HANDLE), ('pid', w.DWORD), ('tid', w.DWORD)]
    (its_in, ours), (shows, its_out) = os.pipe(), os.pipe()
    pc = w.HANDLE()
    r = k.CreatePseudoConsole(200 << 16 | wide, msvcrt.get_osfhandle(its_in), msvcrt.get_osfhandle(its_out), 0, ctypes.byref(pc))
    if r: raise OSError(f'CreatePseudoConsole {r:x}')
    size = ctypes.c_size_t()
    k.InitializeProcThreadAttributeList(None, 1, 0, ctypes.byref(size))
    room = ctypes.create_string_buffer(size.value)
    k.InitializeProcThreadAttributeList(room, 1, 0, ctypes.byref(size))
    k.UpdateProcThreadAttribute(room, 0, 0x20016, pc, ctypes.sizeof(w.HANDLE), None, None)
    k.SetConsoleCtrlHandler(None, False)   # ssh starts us deaf to Ctrl-C, and what we start would be so too
    start, made = Start(), Made()
    start.size, start.list, start.numbers[7] = ctypes.sizeof(Start), ctypes.addressof(room), 0x100   # its ends are not ours but those of the console
    if not k.CreateProcessW(None, ctypes.create_unicode_buffer(line), None, None, False, 0x80000 | 0x4000, None, None, ctypes.byref(start), ctypes.byref(made)): raise ctypes.WinError(ctypes.get_last_error())
    os.close(its_in); os.close(its_out)
    shown = bytearray()
    def look_on():
        try:
            while part := os.read(shows, 65536):
                shown.extend(part)
                if b'\x1b[c' in part: os.write(ours, b'\x1b[?62c')   # it asks what sort of terminal this is
        except OSError: pass
    t = threading.Thread(target=look_on); t.start()
    end, late = time.time() + 40, False
    k.WaitForSingleObject.argtypes = [w.HANDLE, w.DWORD]
    try:
        for (word, times), text in typed:
            while bytes(shown).count(word) < times and time.time() < end and k.WaitForSingleObject(made.process, 0): time.sleep(.01)
            if text is None: break   # the window is closed
            for i in range(0, len(text), 1000): os.write(ours, text[i:i + 1000])
        if typed and typed[-1][1] is None: k.ClosePseudoConsole(pc); pc = None; end = time.time() + 10
        late = k.WaitForSingleObject(made.process, max(0, int((end - time.time()) * 1000))) != 0
        if late: k.TerminateProcess(made.process, 99)
        rc = w.DWORD(); k.GetExitCodeProcess(made.process, ctypes.byref(rc))
    finally:
        if pc: k.ClosePseudoConsole(pc)
        t.join(10); os.close(ours); os.close(shows); k.CloseHandle(made.process); k.CloseHandle(made.thread)
    return 'late' if late else rc.value, bytes(shown)


def pieces(line, parts, shut=False):
    """The program with an input that is written part by part, an empty one too; shut: nobody reads its output any more."""
    import _winapi, msvcrt
    p = subprocess.Popen(line, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=0x4000)
    if shut: p.stdout.close(); p.stdout = None
    for part in parts: _winapi.WriteFile(msvcrt.get_osfhandle(p.stdin.fileno()), part); time.sleep(.05)
    try: out, err = p.communicate(timeout=20)
    except subprocess.TimeoutExpired: p.kill(); p.communicate(); return 'late', b'', b''
    return p.returncode, out, err


def cut(line, data, wait):
    """The program is killed so many seconds after it was started; its line waits for it."""
    p = subprocess.Popen(line, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x4000)
    p.stdin.write(data); p.stdin.flush(); time.sleep(wait); p.kill(); p.stdin.close()
    return p.wait(20)


def started(line, ends=None, data=b''):
    """The program with these three channels: True is a file, a number stands for itself, as 0 or a handle that is closed, and a text is a
    socket that gives data and then its end: "socket", or "overlapped" as most programs make one. No ends: DETACHED_PROCESS."""
    import ctypes, msvcrt, socket
    how, files, given, both_ = None, [], [], []
    if ends:
        how, values = subprocess.STARTUPINFO(dwFlags=0x100), []
        for i, end in enumerate(ends):
            if end is True:
                files.append(open(f'end{i}', 'w+b'))
                if i == 0: files[0].write(data); files[0].seek(0)
                end = msvcrt.get_osfhandle(files[-1].fileno()); given.append(end)
            elif isinstance(end, str):
                make = ctypes.WinDLL('ws2_32').WSASocketW; make.restype = ctypes.c_size_t
                with socket.create_server(('127.0.0.1', 0)) as s:
                    its = socket.socket(2, 1, 6, make(2, 1, 6, None, 0, 0)) if end == 'socket' else socket.socket()
                    its.connect(s.getsockname()); ours, _ = s.accept()
                both_ += [its, ours]; end = its.fileno(); given.append(end)
            values.append(end)
        for h in given: os.set_handle_inheritable(h, True)
        how.hStdInput, how.hStdOutput, how.hStdError = values
        if given: how.lpAttributeList = {'handle_list': given}
    p = subprocess.Popen(line, startupinfo=how, creationflags=0x4000 | (0 if ends else 8))
    if both_:
        its, ours = both_; its.close()
        try:
            for i in range(0, len(data), 3): ours.sendall(data[i:i + 3]); time.sleep(.02)
        except ConnectionError: pass   # the program has ended without it
        ours.close()
    try: rc = p.wait(20)
    except subprocess.TimeoutExpired: p.kill(); p.wait(); rc = 'late'
    said = [b'', b'', b'']
    for f in files: f.seek(0); said[int(f.name[3:])] = f.read(); f.close(); os.unlink(f.name)
    return rc, said[1], said[2]


held = []


def hold(path, share, region=False):
    """The file is open here as another program would have it: share 1 lets others read, 2 write, 4 delete it; region locks all its bytes."""
    import ctypes
    from ctypes import wintypes as w
    k = ctypes.WinDLL('kernel32', use_last_error=True)
    k.CreateFileW.restype = w.HANDLE
    k.CreateFileW.argtypes = [w.LPCWSTR, w.DWORD, w.DWORD, ctypes.c_void_p, w.DWORD, w.DWORD, w.HANDLE]
    k.LockFile.argtypes = [w.HANDLE, w.DWORD, w.DWORD, w.DWORD, w.DWORD]; k.CloseHandle.argtypes = [w.HANDLE]
    h = k.CreateFileW(full(path), 0x80000000, share, None, 3, 0x2000000, None)
    if h == w.HANDLE(-1).value: raise ctypes.WinError(ctypes.get_last_error())
    held.append(lambda: k.CloseHandle(h))
    if region and not k.LockFile(h, 0, 0, 0xffffffff, 0): raise ctypes.WinError(ctypes.get_last_error())


def deny(path, what):
    """Nobody may do what with it, in the letters of icacls."""
    def icacls(*more): subprocess.run(['icacls', os.path.abspath(path), *more], capture_output=True).check_returncode()
    icacls('/deny', f'*S-1-1-0:({what})'); held.append(lambda: icacls('/remove:d', '*S-1-1-0'))


def sddl(path, new=None, read=True):
    """Who may do what with it, as a text with everything in it; new: that is made so before."""
    import ctypes
    from ctypes import wintypes as w
    api, made, size = ctypes.WinDLL('advapi32', use_last_error=True), ctypes.c_void_p(), w.DWORD()
    def good(r):
        if not r: raise ctypes.WinError(ctypes.get_last_error())
    if new:
        good(api.ConvertStringSecurityDescriptorToSecurityDescriptorW(ctypes.c_wchar_p(new), 1, ctypes.byref(made), None))
        good(api.SetFileSecurityW(ctypes.c_wchar_p(full(path)), 4, made))
    if not read: return
    room, text = ctypes.create_string_buffer(1 << 17), ctypes.c_wchar_p()
    good(api.GetFileSecurityW(ctypes.c_wchar_p(full(path)), 4, room, len(room), ctypes.byref(size)))
    good(api.ConvertSecurityDescriptorToStringSecurityDescriptorW(room, 1, 4, ctypes.byref(text), None))
    return text.value


def free():
    while held: held.pop()()


def two(line, data):
    """The second is started while the first waits for its line."""
    p = subprocess.Popen(line, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, creationflags=0x4000)
    first = p.stdout.read(len('อยากกินอะไร> '.encode()))
    second = subprocess.run(line, input=data, capture_output=True, timeout=20, creationflags=0x4000)
    out, err = p.communicate(data, timeout=20)
    return (p.returncode, first + out, err), (second.returncode, second.stdout, second.stderr)


def serve(root):
    sys.stdout.flush()
    inp, out = sys.stdin.buffer, os.fdopen(os.dup(1), 'wb')
    os.makedirs(root + '/act', exist_ok=True); os.chdir(root + '/act')
    blobs, running = {}, {}
    flags = 0x4000   # below normal priority
    try: answer(inp, out, blobs, running, flags)
    finally:
        for p in running.values(): p.kill()
        free()


def answer(inp, out, blobs, running, flags):
    while head := inp.read(8):
        what, *a = pickle.loads(zlib.decompress(inp.read(struct.unpack('<Q', head)[0])))
        try:
            if what == 'blobs':
                for b in a[0]: blobs[hashlib.sha256(b).digest()] = b
                r = None
            elif what == 'put': gone(full(a[0])) if a[2] else None; os.makedirs(full(a[0]), exist_ok=True); [gone(full(a[0] + '/' + e[0])) for e in a[1] if not a[2]]; put(a[0], a[1], blobs); r = None
            elif what == 'look': r = look(a[0], blobs, a[1])
            elif what == 'gone': r = gone(full(a[0]))
            elif what == 'run':
                line, data, cwd = a
                p = subprocess.Popen(line, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, creationflags=flags)
                try: o, e = p.communicate(data, timeout=20); r = p.returncode, o, e
                except subprocess.TimeoutExpired: p.kill(); o, e = p.communicate(); r = 'late', o, e
            elif what == 'begin':
                p = subprocess.Popen(a[0], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=flags)
                running[p.pid] = p; r = p.pid
            elif what == 'kill': running[a[0]].kill(); r = None
            elif what == 'wait': r = running.pop(a[0]).wait(20)
            elif what == 'eval': r = eval(a[0], globals(), {'a': a[1:]})
        except Exception as e:
            r = RuntimeError(f'{what}: {type(e).__name__} {e}')
        data = zlib.compress(pickle.dumps(r), 1)
        out.write(struct.pack('<Q', len(data)) + data); out.flush()


if sys.argv[1:2] == ['serve']:
    serve(sys.argv[2]); sys.exit()

# ---- here
if len(sys.argv) < 4:
    sys.exit(__doc__)
MW, HOST, FOLDER, *PARTS = sys.argv[1:]
HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
subprocess.run(['scp', '-q', os.path.abspath(__file__), f'{HOST}:{FOLDER}/windows-act.py'], check=True)
far = subprocess.Popen(['ssh', HOST, f'python -X utf8 {FOLDER}/windows-act.py serve {FOLDER}'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
turn, sent, seen_there = threading.RLock(), set(), {}
ROOT = FOLDER + '/act'


def ask(*request):
    with turn:
        data = zlib.compress(pickle.dumps(request), 1)
        far.stdin.write(struct.pack('<Q', len(data)) + data); far.stdin.flush()
        r = pickle.loads(zlib.decompress(far.stdout.read(struct.unpack('<Q', far.stdout.read(8))[0])))
    if isinstance(r, RuntimeError): raise r
    return r


def blob(data):
    h = hashlib.sha256(data).digest()
    with turn:
        if h not in sent:
            ask('blobs', [data]); sent.add(h); seen_there[h] = data
    return h


def entries(top, only=None):
    out, first = [], {}
    if os.path.isdir(top) and not only: os.chmod(top, 0o700)
    def walk(p, rel):
        for n in sorted(os.listdir(p)):
            q, r = os.path.join(p, n), rel + n
            if only and not rel and not any(n == o or n.startswith(o + '.') for o in only): continue
            st = os.lstat(q)
            if stat.S_ISLNK(st.st_mode): out.append((r, 'link', os.readlink(q).replace(TMP, ROOT + '/t')))
            elif stat.S_ISDIR(st.st_mode): os.chmod(q, 0o700); out.append((r, 'dir', '')); walk(q, r + '/')
            elif stat.S_ISREG(st.st_mode):
                os.chmod(q, 0o600)
                if (st.st_dev, st.st_ino) in first: out.append((r, 'same', first[st.st_dev, st.st_ino]))
                else: first[st.st_dev, st.st_ino] = r; out.append((r, 'file', blob(open(q, 'rb').read())))
    if os.path.isdir(top): walk(top, '')
    return sorted(out, key=lambda e: e[1] == 'link')


def back(entries_):
    return [(r, k, d if k != 'file' or len(d) != 32 or d not in seen_there else seen_there[d]) for r, k, d in entries_]


def remember(entries_):
    for r, k, d in entries_:
        if k == 'file' and not (len(d) == 32 and d in seen_there):
            h = hashlib.sha256(d).digest(); sent.add(h); seen_there[h] = d
    return entries_


class Skip(Exception):
    pass


def there(p):
    return p.replace(TMP, ROOT + '/t').replace(HOME, ROOT + '/x')


def is_exe(cmd):
    return isinstance(cmd[0], str) and os.path.isfile(cmd[0]) and open(cmd[0], 'rb').read(2) == b'MZ'


def command(cmd):
    try: words = [w.decode() if isinstance(w, bytes) else w for w in cmd]
    except UnicodeDecodeError: raise Skip('a name that is no UTF-8')
    exe = blob(open(words[0], 'rb').read())
    name = exe.hex()[:16] + '.exe'
    if name not in placed:
        ask('put', 'x', [(name, 'file', exe)], False); placed.add(name)
    line = subprocess.list2cmdline([ROOT + '/x/' + name] + [there(w) for w in words[1:]])
    if len(line) > 32000: raise Skip('a longer command line than there is')
    return line


placed, skipped = set(), {}


def mentioned(cmd):
    """The folders and names below TMP that a command speaks of."""
    out = {}
    for w in cmd[1:]:
        w = os.fsdecode(w)
        if TMP in w:
            p = w[w.index(TMP):]
            if os.path.isdir(p): out.setdefault(p, None)
            elif out.get(os.path.dirname(p), 1): out.setdefault(os.path.dirname(p), []).append(os.path.basename(p))
    return out


def sync_there(folders):
    for p, only in folders.items(): ask('put', there(p), entries(p, only), only is None)
    return folders


def sync_back(folders):
    for p, only in folders.items():
        got = {r: (k, d) for r, k, d in back(remember(ask('look', there(p), only)))}
        for n in os.listdir(p):
            if n not in got and (only is None or any(n == o or n.startswith(o + '.') for o in only)) and os.path.isfile(p + '/' + n) and not os.path.islink(p + '/' + n): os.unlink(p + '/' + n)
        for r, (k, d) in got.items():
            if k == 'dir': os.makedirs(p + '/' + r, exist_ok=True)
            if k == 'file' and not os.path.islink(p + '/' + r) and not (os.path.exists(p + '/' + r) and open(p + '/' + r, 'rb').read() == d):
                with open(p + '/' + r, 'wb') as f: f.write(d)


def run(cmd, **more):
    if not is_exe(cmd):
        rc, out, err = here_run(cmd, **more)
        return rc, out, b'limit' if cmd == [MW] and err.startswith(b'limit\nwhy: ') else err
    data = more.get('input') or (os.pread(more['stdin'].fileno(), 1 << 20, 0) if hasattr(more.get('stdin'), 'read') else b'')
    with turn:
        folders = sync_there({more['cwd']: None} if 'cwd' in more else mentioned(cmd))
        rc, out, err = ask('run', command(cmd), data, there(more['cwd']) if 'cwd' in more else None)
        sync_back(folders)
    return rc, out, err.replace((ROOT + '/t').encode(), TMP.encode())


class Popen:
    def __init__(self, cmd, **more):
        with turn:
            self.folders = sync_there(mentioned(cmd))
            self.pid, self.dead = ask('begin', command(cmd)), False
    def kill(self):
        ask('kill', self.pid); self.dead = True
    def wait(self):
        rc = ask('wait', self.pid); sync_back(self.folders)
        self.returncode = -9 if self.dead and rc == 1 else rc
        return self.returncode


class Enough(Exception):
    pass


class Processes:   # what native-act.py finds under the name subprocess
    DEVNULL, PIPE = subprocess.DEVNULL, subprocess.PIPE
    def run(cmd, **more):
        if not is_exe(cmd): return subprocess.run(cmd, **more)
        return subprocess.CompletedProcess(cmd, run(cmd)[0])
    def Popen(cmd, **more):
        if not is_exe(cmd): raise Enough   # the second writers of opening(); those of here are in killed()
        return Popen(cmd, **more)


source = open(HOME + '/tests/native-act.py').read().split('\nfor part in (paths')[0]
argv, sys.argv = sys.argv, ['native-act.py', MW]
act = {'__name__': 'act', '__file__': HOME + '/tests/native-act.py'}
exec(compile(source, 'native-act.py', 'exec'), act)
sys.argv = argv
from concurrent.futures import ThreadPoolExecutor
TMP, here_run, check, made_here, seen, REF, real = (act[n] for n in ('TMP', 'run', 'check', 'compiled', 'seen', 'REF', 'real'))


def compiled(name, text):
    if b'(par ' in (text if isinstance(text, bytes) else text.encode()):   # not made for Windows
        check(subprocess.run([MW], input=text if isinstance(text, bytes) else (act['SHARED'] + text).encode(), capture_output=True).stderr.startswith(b'limit\n'), 'par is a limit')
        return None, None
    return made_here(name, text)


act.update(run=run, compiled=compiled, subprocess=Processes, pool=ThreadPoolExecutor(2))
UNLIKE = re.compile('x(pipe|sock|hidden|closed|names|enter|fixed)')


def otherwise(name, args, log_args, res):
    """What Windows gives instead of what macOS gives: the result to be expected, or Skip."""
    words = [os.fsdecode(a) for a in args]
    if any(UNLIKE.search(w) for w in words if w.startswith('p=')) or name.startswith(('grants',)) and any('closed' in w for w in words) or name in ('pipe', 'closed folder', 'closed file', 'hidden folder', 'a folder that does not open'):
        raise Skip('rights and kinds of files as macOS has them')
    if name in ('link to a new one', 'link to a lock'):   # a link to nothing names no journal; the lock beside it was made
        return 3, b'', b'limit\nwhat: grant-bad\nwhere: main at 27:1\nwhy: @/box/../db cannot be used: Too many levels of symbolic links\nwant: a journal file, or a name for a new one\nfix: the command line\n', {'box': '', 'db': '', 'db.lock': b''}
    path = next((w[3:] for w in words if w.startswith('p=x')), '')
    if name.startswith(('read', 'list', 'create', 'replace')) and any(part.endswith('.') for part in path.split('/')) and res[0] == 2:
        return 2, b'', b'E3 not allowed', None
    return res


def both(name, prog, args, make=act['tree'], want=None, log_args=('--log', '@/../log'), plain=False, shut='', set_may=False, **more):
    if prog[1] is None:
        skipped['par'] = skipped.get('par', 0) + 1
        return
    top = act['tempfile'].mkdtemp(dir=TMP)
    if 'preexec_fn' in more:
        skipped['limits set by the shell'] = skipped.get('limits set by the shell', 0) + 1
        return
    try:
        res = []
        for kind in ('ref', 'exe'):
            d = os.path.join(top, kind)
            os.mkdir(d)
            make(d + '/box')
            grants = [x for a in args for x in ('--grant', a if plain else a.replace('@', d + '/box') if isinstance(a, str) else a.replace(b'@', (d + '/box').encode()))]
            log = [a.replace('@', d + '/box') for a in log_args]
            if kind == 'ref':
                line = [sys.executable, REF, *grants, *log, prog[0]]
                rc, out, err = here_run(['sh', '-c', 'exec "$@" ' + ' '.join(f'{x}>&-' for x in shut), 'sh', *line] if shut else line, **more)
                left = {r: v[1] for r, v in seen(d).items()}
                links = {r for r, v in seen(d).items() if v[0].startswith('0o12')}
            else:
                line = command([prog[1], *grants, *log])
                with turn:
                    ask('put', there(d), entries(d), True)
                    data = more.get('input') or b''
                    rc, out, err = ask('eval', 'started(*a)', line, [0 if x in shut else True for x in '012'], data) if shut else ask('run', line, data, None)
                    after = back(remember(ask('look', there(d), None)))
                    ask('gone', there(d))
                left = {r: act['untimed'](v) if k == 'file' else '' for r, k, v in after}
                err = err.replace(b'//?/', b'')
            if rc == 1:
                err = re.sub(b', called from .*', b'', b'\n'.join(err.split(b'\n')[:3]))
            res.append((rc, out, err.replace((d if kind == 'ref' else there(d)).encode(), b'@'), left))
        ref = otherwise(name, args, log_args, res[0])
        if ref[3] is None: ref = (*ref[:3], res[1][3])
        plain_left = {r: '' if r in links else v for r, v in ref[3].items()}
        ref = (*ref[:3], plain_left)
        got = (*res[1][:3], dict(res[1][3]))
        for r in list(got[3]):
            if r.split('/')[-1] in ('pipe', 'sock'): del got[3][r]
        for r in list(ref[3]):
            if r.split('/')[-1] in ('pipe', 'sock'): del ref[3][r]
        if set_may and ref[2] != got[2] and act['set_around'](prog, ref[2], got[2]):
            got = (*got[:2], ref[2], got[3])
        if ref[2] != got[2] and b'grant-bad' in ref[2]:   # the words of the system for why a file did not open
            cut = lambda e: re.sub(rb'(cannot be (used|opened): ).*', rb'\1', e)
            if cut(ref[2]) == cut(got[2]): words.setdefault((ref[2].split(b'\n')[3][-60:], got[2].split(b'\n')[3][-60:]), name); got = (*got[:2], ref[2], got[3])
        if ref[3] != got[3]:
            got = (*got[:3], {k: v for k, v in got[3].items() if ref[3].get(k) != v}); ref = (*ref[:3], {k: v for k, v in ref[3].items() if res[1][3].get(k) != v})
        check(ref == got, name, *[(a, b) for a, b in zip(ref, got) if a != b])
    except Skip as e:
        skipped[str(e)] = skipped.get(str(e), 0) + 1
    finally:
        act['shutil'].rmtree(top, ignore_errors=True)


words = {}
act['both'] = both
act['every'] = lambda jobs: [f.result() for f in [act['pool'].submit(both, *j[:4], **(j[4] if len(j) > 4 else {})) for j in jobs]]


# ---- only for Windows: what must come out is written here, from section 12.8
E1, E2, E3 = b'E1 not found', b'E2 already there', b'E3 not allowed'
TEXT = {'a.txt': b'hello', 'in/b.txt': b'b', 'Case.txt': b'case', 'a long name.text': b'long', 'a long folder/x': b'x', 'ไทย.txt': b'thai', 'ก' * 255: b'255'}


def base_of(name, files=TEXT):
    """A new folder there with box, which holds the files, and outside, which holds a secret."""
    here = f'{TMP}/{name}'
    for rel, data in {**{'box/' + r: d for r, d in files.items()}, 'outside/secret': b'SECRET'}.items(): put_at.append((f'{rel}', data))
    out = [(d, 'dir', '') for d in sorted({r[:i] for r, _ in put_at for i in range(len(r)) if r[i] == '/'})] + [(r, 'file', blob(d)) for r, d in put_at]
    put_at.clear()
    ask('put', there(here), out, True)
    return there(here)


put_at = []


def left(base):
    return {r: d if k == 'file' else k for r, k, d in back(remember(ask('look', base, None))) if not r.startswith('log')}


def runs(prog, base, *grants, log=True):
    line = subprocess.list2cmdline([command([prog[1]])] + [w for g in grants for w in ('--grant', g.replace('@', base))] + (['--log', base + '/log'] if log else []))
    rc, out, err = ask('run', line, b'', None)
    return (rc, err)


def verbs():
    change = act['CHANGE']
    return {'read': compiled('read', act['READ']), 'list': compiled('list', act['LIST']), 'create': compiled('create', change.replace('VERB', 'create')), 'replace': compiled('replace', change.replace('VERB', 'replace'))}


def does(all_, base, verb, path):
    rc, err = runs(all_[verb], base, 'disk=@/box', 'p=x' + path, *(['d=xnew'] if verb in ('create', 'replace') else []))
    return err if rc == 2 else (rc, err)


def names():
    all_, base = verbs(), base_of('names')
    before = left(base)
    devices = ['CON', 'con', 'PRN', 'AUX', 'NUL', 'nul.txt', 'Nul.tar.gz', 'NUL .txt', 'COM0', 'COM1', 'com9.log', 'LPT1', 'lpt9.x.y', 'COM\u00b9', 'LPT\u00b2.txt', 'COM\u00b3', 'CONIN$', 'conout$']
    marks = [f'a{c}b' for c in ':*?"<>|\\\x01\x1f'] + ['a.txt:s', 'a.txt::$DATA', ':s', 'C:', 'C:/a.txt', 'C:\\a.txt', '..\\outside\\secret', '\\\\?\\C:\\x', '//?/C:/x', '\\??\\C:\\x']
    ends_ = ['a.txt.', 'a.txt ', 'a.txt. .', 'a.', '...', 'in./b.txt', 'in /b.txt', 'in/b.txt ', ' ']
    for p in devices + marks + ends_ + ['in/' + d for d in ('NUL', 'con.txt', 'COM1')] + ['NUL/x', 'in::$INDEX_ALLOCATION/b.txt', 'ก' * 256]:
        for verb in all_:
            got = does(all_, base, verb, p)
            check(got == E3, f'{verb} {p[:30]!r}', got)
        got = does(all_, base, 'create', 'new/' + p)
        check(got == E3, f'create below a new folder {p[:30]!r}', got)
    check(left(base) == before, 'names that are none leave nothing', set(left(base)) ^ set(before))
    # names of the listing only: other case, and the short names of 8 and 3 letters
    folder, file = (ask('eval', 'short(a[0])', f'{base}/box/{n}') for n in ('a long folder', 'a long name.text'))
    others = ['CASE.TXT', 'case.txt', 'IN/b.txt', 'in/B.TXT', 'A LONG NAME.TEXT']
    if '~' in folder + file: others += [file, folder + '/x', file.lower()]
    else: skipped['short names, which this disk does not make'] = 1
    for p in others:
        for verb, want in (('read', E1), ('replace', E1), ('list', E1), ('create', E2)):
            got = does(all_, base, verb, p)
            check(got == want, f'{verb} {p!r}', got)
    check(left(base) == before, 'other spellings leave nothing', set(left(base)) ^ set(before))
    # near such names, long and Thai ones
    deep = '/'.join(['โฟลเดอร์' * 12] * 5) + '/ลึก.txt'
    fine = ['CONSOLE', 'COM', 'COM10', 'NULL', '.con', 'x.con', 'con-1', '.a', '..a', ' a', 'a..b', 'ข' * 255, 'ใหม่/ไฟล์ 1.txt', deep, '😀.txt', "a'b%PATH%&^", 'é', 'e\u0301']
    for p in fine:
        for verb, want in (('read', E1), ('create', b'0000000003.'), ('read', b'new.'), ('create', E2), ('replace', b'0000000003.')):
            got = does(all_, base, verb, p)
            check(got == want, f'{verb} {p[:30]!r}', got)
    now = left(base)
    check({r: d for r, d in now.items() if d != 'dir' and r not in before} == {'box/' + p: b'new' for p in fine}, 'the names on the disk', set(now) ^ set(before))
    got = does(all_, base, 'list', '')
    top = {p.split('/')[0] + '/' * ('/' in p) for p in [*TEXT, *fine]}
    check(got[:-1].split(b'|')[0] == b'%010d' % len(top) and set(got.decode()[:-1].split('|')[1:]) == top, 'list of them', got[:300])
    # the names of a journal go through the rules of the system once, so what it opens is what is judged
    notes = compiled('names_notes', act['NOTES'])
    for db, want in {'CON': 3, 'NUL': 3, 'COM1': 3, 'x:y': 3, 'x.lock.': 3, 'x.LOCK ': 3, 'x.rewrite. .': 3, 'x.lock::$DATA': 3, 'none/db': 3, 'สมุด': 0, 'box/../db2': 0}.items():
        base = base_of('names', {'a': b''})
        rc, err = runs(notes, base, 'db=@/' + db, 'by=mali', 'ops=a1', 'end=ok', log=False)
        now = {r for r in left(base) if r not in ('box', 'box/a', 'outside', 'outside/secret')}
        check(rc == want and (rc == 0 or err.startswith(b'limit\nwhat: grant-bad\n')) and now == ({db.split('/')[-1], db.split('/')[-1] + '.lock'} if want == 0 else set()), f'journal {db}', rc, err, now)
    two = compiled('names_two', '(fn main ((db store) (d files)) (res int) (ensures true) (Ok (do db size)))')
    base = base_of('names', {'a': b''})
    ask('put', base, [('a long folder', 'dir', '')], False)
    folder = ask('eval', 'short(a[0])', base + '/a long folder')
    for spelled in ['A LONG FOLDER', 'a long folder.', 'a long folder/../a long folder'] + [folder] * ('~' in folder):
        for db, d in ((f'@/{spelled}/db', '@/a long folder'), ('@/a long folder/db', f'@/{spelled}')):
            rc, err = runs(two, base, 'db=' + db, 'd=' + d, log=False)
            check(rc == 3 and err.startswith(b'limit\nwhat: grant-bad\n') and not [r for r in left(base) if 'db' in r], f'journal inside, {db} {d}', rc, err)


def links():
    all_ = verbs()
    for kind in ('junction', 'symbolic link'):
        base = base_of('links')
        for to, at in {'outside': 'out', 'box/in': 'inside', 'box/none': 'nothing', 'box': 'in/up'}.items(): ask('eval', 'link(*a)', kind, f'{base}/{to}', f'{base}/box/{at}')
        if kind != 'junction': ask('eval', 'link(*a)', kind, base + '/outside/secret', base + '/box/file'); ask('eval', 'link(*a)', kind, base + '/box/a.txt', base + '/box/same')
        before = left(base)
        for p in ['out', 'out/secret', 'out/new', 'out/x/new', 'inside', 'inside/b.txt', 'nothing', 'nothing/x', 'in/up', 'in/up/a.txt'] + ['file', 'same'] * (kind != 'junction'):
            for verb in all_:
                got = does(all_, base, verb, p)
                check(got == E3, f'{kind}: {verb} {p}', got)
        check(left(base) == before, kind + ': nothing changed', set(left(base)) ^ set(before))
        got = does(all_, base, 'list', '')
        check(set(got.decode()[:-1].split('|')[1:]) == {p.split('/')[0] + '/' * ('/' in p) for p in TEXT}, kind + ': list leaves them out', got[:300])
        # a folder that is granted, or that holds a journal, may be reached by one: then the place it leads to is judged
        ask('eval', 'link(*a)', kind, base + '/box', base + '/to box')
        rc, err = runs(all_['read'], base, 'disk=@/to box', 'p=xa.txt')
        check((rc, err) == (2, b'hello.'), kind + ' to the granted folder', rc, err)
        two = compiled('links_two', '(fn main ((db store) (d files)) (res int) (ensures true) (Ok (do db size)))')
        for db, d in (('to box/db', 'box'), ('box/db', 'to box'), ('to box/in/db', 'box')):
            rc, err = runs(two, base, 'db=@/' + db, 'd=@/' + d, log=False)
            check(rc == 3 and err.startswith(b'limit\nwhat: grant-bad\n') and not [r for r in left(base) if r.endswith(('/db', '.lock'))], f'{kind}: journal inside {db} {d}', rc, err)
        # changed while in use
        racer = compiled('racer', '''(fn code ((r (res raw))) int (ensures true) (match r ((Ok b) (check s b (and (> (len s) 0) (= (at s 0) 105)) 0 9)) ((Err f) (get f code))))
(fn done_code ((r (res int))) int (ensures true) (match r ((Ok _) 0) ((Err f) (get f code))))
(fn main ((d files) (w actor)) (res int) (ensures true)
  (loop i 0 3000 ((good 0) (refused 0))
    (let r (code (do d read "d/f")))
    (let c (if (= (% i 5) 0) (done_code (do d create w (loop k 0 3 ((o "d/n") (v i)) (next (push o (+ 48 (% v 10))) (/ v 10)) o) "x")) 0))
    (let e (if (= (% i 5) 1) (done_code (do d replace w "d/f" "inside again")) 0))
    (done (= r 9) (say "OUT"))
    (next (if (= r 0) (+ good 1) good) (+ refused (+ (if (= r 3) 1 0) (if (or (= c 3) (= e 3)) 1 0))))
    (say (push (push (number good) 32) (at (number (if (> refused 9) 9 refused)) 9))))))''')
        base = base_of('race', {'d/f': b'inside'})
        ask('put', base, [], False)
        ask('eval', 'link(*a)', kind, base + '/outside', base + '/l')
        ask('eval', 'open(a[0], "w").write("SECRET")', base + '/outside/f')
        line = subprocess.list2cmdline([command([racer[1]]), '--grant', f'd={base}/box', '--grant', 'w=x', '--log', base + '/log'])
        rc, _, err, rounds = ask('eval', 'race(*a)', line, base)
        now = left(base)
        outside = {r: d for r, d in now.items() if r.startswith('outside/')}
        check(rc == 2 and err[:10].isdigit() and 0 < int(err[:10]) < 3001 and err[11:12] != b'0' and rounds > 9 and outside == {'outside/f': b'SECRET', 'outside/secret': b'SECRET'}, f'{kind} for a folder in use', rc, err, rounds, outside)
        print(f'{kind} in the place of a folder in use: {rounds} times, {err[:10].decode()} of 3001 reads found the folder, at least {err[11:12].decode()} actions met the link, none went outside')


def rights():
    """replace keeps who may do what with a file and its marks; a journal is its owner's alone."""
    all_, base = verbs(), base_of('rights')
    file = base + '/box/a.txt'
    told = "subprocess.run(['icacls', os.path.abspath(a[0])], capture_output=True).stdout, os.lstat(a[0]).st_file_attributes & 7"
    ask('eval', "subprocess.run(['icacls', os.path.abspath(a[0]), '/inheritance:r', '/grant', '*S-1-3-4:F', '*S-1-1-0:R'], capture_output=True).check_returncode()", file)
    ask('eval', "subprocess.run(['attrib', '+R', '+H', os.path.abspath(a[0])]).check_returncode()", file)
    before = ask('eval', told, file)
    got = does(all_, base, 'replace', 'a.txt')
    after = ask('eval', told, file)
    check(got == b'0000000003.' and left(base)['box/a.txt'] == b'new' and before[1] == 3 and before == after and before[0] != ask('eval', told, base + '/box/Case.txt')[0], 'replace keeps rights and marks', got, before, after)
    many = lambda n: ''.join(f'(A;;FR;;;S-1-5-21-1-2-3-{1000 + i})' for i in range(n))
    for name, dacl in {'its own 3': 'D:P(A;;FA;;;OW)' + many(3), 'its own 500': 'D:P(A;;FA;;;OW)' + many(500), 'its own 1821, the most there can be': 'D:P(A;;FA;;;OW)(A;;FR;;;WD)' + many(1819), '500 and those of the folder': 'D:' + many(500) + '(A;ID;FA;;;OW)(A;ID;FA;;;WD)'}.items():
        base = base_of('rights', {'a.txt': b'old'})
        before = ask('eval', 'sddl(*a)', base + '/box/a.txt', dacl)
        got = does(all_, base, 'replace', 'a.txt')
        after = ask('eval', 'sddl(*a)', base + '/box/a.txt')
        check(got == b'0000000003.' and left(base) == {**left(base), 'box/a.txt': b'new'} and len(left(base)) == 4 and before.count('(') == dacl.count('(') and before == after, f'replace keeps rights: {name}', got, before[:60], after[:60], before.count('('), after.count('('))
    base = base_of('rights', {'a.txt': b'old'})
    before = left(base)
    ask('eval', 'sddl(*a)', base + '/box/a.txt', 'D:P(A;;0x1500C1;;;OW)', False)   # all but reading who may do what
    got = does(all_, base, 'replace', 'a.txt')
    ask('eval', 'sddl(*a)', base + '/box/a.txt', 'D:P(A;;FA;;;OW)')
    check(got == E3 and left(base) == before, 'rights that cannot be read: the old file stays', got, set(left(base)))
    base = base_of('rights')
    notes = compiled('rights_notes', act['NOTES'])
    for ops in ('a1', 'a2|e1'):   # a new one, and one written anew
        rc, err = runs(notes, base, 'db=@/db', 'by=mali', 'ops=' + ops, 'end=ok', log=False)
        lines = ask('eval', "subprocess.run(['icacls', os.path.abspath(a[0]), '/save', os.path.abspath('acl')], capture_output=True).returncode, open('acl', encoding='utf-16-le').read()", base + '/db')
        check(rc == 0 and lines[0] == 0 and lines[1].count('(A;') == 1 and ';;;OW)' in lines[1], 'only the owner may open the journal', rc, err, lines)
    ask('gone', 'acl')


def listing():
    """A folder tells every name in it, also those that no program may use and those that are shut; using them is refused."""
    all_, base = verbs(), base_of('listing', {'a.txt': b'a', 'shut.txt': b's', 'shut/x': b'x'})
    odd = ['aux.c', 'con.txt', 'nul.tar.gz', 'dot.', 'blank ']
    ask('eval', "[open(full(a[0]) + '\\\\' + n, 'w').close() for n in a[1]], os.mkdir(full(a[0]) + '\\\\com1')", base + '/box', odd)
    ask('eval', 'link(*a)', 'junction', base + '/outside', base + '/box/to')
    try:
        for n in ('shut.txt', 'shut'): ask('eval', 'deny(*a)', f'{base}/box/{n}', 'F')
        got = does(all_, base, 'list', '')
        used = {(verb, n): does(all_, base, verb, n) for n in odd + ['com1', 'to', 'shut.txt'] for verb in ('read', 'create', 'replace', 'list')}
    finally: ask('eval', 'free()')
    want = sorted(n.encode() for n in odd + ['a.txt', 'com1/', 'shut.txt', 'shut/'])
    check(got == b'%010d|' % len(want) + b'|'.join(want) + b'.', 'every name is told, a link is not', got, want)
    for (verb, n), e in used.items():
        if n != 'shut.txt' or verb == 'read': check(e == E3, f'{verb} {n!r}', e)


def share():
    """The same folder by the way of the network: files work, and a journal is refused, for there nothing takes the place of an open file."""
    all_, base = verbs(), base_of('share')
    net = f'//localhost/{base[0]}$' + base[2:]
    if base[1] != ':' or not ask('eval', 'os.path.isdir(a[0])', net): raise Skip('a share that leads back to this machine')
    def there_(verb, path):
        rc, err = runs(all_[verb], base, f'disk={net}/box', 'p=x' + path, *(['d=xnew'] if verb in ('create', 'replace') else []))
        return err if rc == 2 else (rc, err)
    ok, before = b'0000000003.', left(base)
    dacl = ask('eval', 'sddl(*a)', base + '/box/a.txt', 'D:P(A;;FA;;;OW)' + ''.join(f'(A;;FR;;;S-1-5-21-1-2-3-{1000 + i})' for i in range(500)))
    ask('eval', "subprocess.run(['attrib', '+R', os.path.abspath(a[0])]).check_returncode()", base + '/box/Case.txt')
    for verb, path, want in (('read', 'a.txt', b'hello.'), ('create', 'n.txt', ok), ('create', 'n.txt', E2), ('create', 'nd/deep/u2', ok), ('read', 'nd/deep/u2', b'new.'), ('replace', 'a.txt', ok), ('replace', 'in/b.txt', ok),
                             ('replace', 'Case.txt', E3), ('replace', 'none', E1), ('read', 'A.TXT', E1), ('read', 'nul.txt', E3), ('list', 'nd', b'0000000001|deep/.')):
        got = there_(verb, path)
        check(got == want, f'on a share: {verb} {path}', got)
    check(left(base) == {**before, 'box/n.txt': b'new', 'box/nd': 'dir', 'box/nd/deep': 'dir', 'box/nd/deep/u2': b'new', 'box/a.txt': b'new', 'box/in/b.txt': b'new'}, 'on a share: what is there', left(base))
    check(ask('eval', 'sddl(*a)', base + '/box/a.txt') == dacl and ask('eval', 'os.lstat(a[0]).st_file_attributes & 7', base + '/box/Case.txt') == 1, 'on a share: rights and marks are kept')
    ask('eval', 'hold(*a)', base + '/box/a.txt', 7)
    try: got = there_('replace', 'a.txt')
    finally: ask('eval', 'free()')
    check(got == E3 and left(base)['box/a.txt'] == b'new' and not [r for r in left(base) if '.new-' in r], 'on a share: a file that is open is not replaced', got)
    notes, before = compiled('share_notes', act['NOTES']), left(base)
    for ops in ('aone|atwo', 'e1', 'athree'):
        rc, err = runs(notes, base, f'db={net}/db', 'by=mali', 'ops=' + ops, 'end=ok', log=False)
        check(rc == 3 and err.startswith(b'limit\nwhat: grant-bad\n') and b'network share' in err and left(base) == before, f'a journal on a share, {ops}', rc, err, set(left(base)) - set(before))


def writers():
    """Two programs and one journal: the second does not start, and a killed one leaves no lock."""
    slow = compiled('slow', '(fn main ((db store) (t clock)) (res int) (ensures true) (let from (do t now) (loop i 0 1000000000 ((r (Ok 1))) (done (> (do t now) (+ from 3000)) r) (next r))))')
    base = base_of('writers', {})
    line = subprocess.list2cmdline([command([slow[1]]), '--grant', f'db={base}/db', '--grant', 't=clock'])
    for killed_ in (False, True):
        pid = ask('begin', line)
        ask('eval', '[time.sleep(.01) for _ in range(500) if not os.path.exists(a[0]) or os.path.getsize(a[0]) < 8]', base + '/db')
        ask('eval', 'time.sleep(.3)')
        rc, out, err = ask('run', line, b'', None)
        check(rc == 3 and err.startswith(b'limit\nwhat: journal-busy\n'), 'a second writer', rc, err)
        if killed_: ask('kill', pid)
        rc = ask('wait', pid)
        check(rc == (1 if killed_ else 0), 'the first writer', rc)
    rc, out, err = ask('run', line, b'', None)
    check((rc, err) == (0, b''), 'after a killed one', rc, err)
    # what is not made for Windows is a limit, never a file
    for what, text in {'net': '(fn main ((n net)) (res int) (ensures true) (Ok 1))'}.items():
        p = subprocess.run([MW], input=text.encode(), capture_output=True)
        check((p.returncode, p.stdout, p.stderr.split(b'\n')[0]) == (2, b'', b'limit'), what + ' is a limit', p.returncode, p.stdout[:20], p.stderr)


ECHO = '''(fn main ((me term) (w actor)) (res int) (ensures true)
  (loop i 1 200 ((n 0))
    (let text (match (do me line w) ((Ok r) (check s r true (push s 10) "?")) ((Err f) (push "E" (+ 48 (get f code))))))
    (try b (do me say w SAID))
    (done (and (= (len text) 2) (= (at text 0) 69)) (Ok (+ n b)))
    (next (+ n b))
    (Ok n)))'''
SPLIT = '''(fn each ((me term) (w actor) (s seq)) (res int) (ensures true)
  (loop i 0 (- (len s) 1) ((n (Ok 0))) (done (match n ((Ok _) false) ((Err _) true)) n) (next (do me say w (push "" (at s i))))))\n''' + ECHO.replace('(do me say w SAID)', '(each me w text)')
WHOLE = '''(fn main ((me term) (w actor)) (res int) (ensures true)
  (loop i 1 2000 ((all ""))
    (let text (match (do me line w) ((Ok r) (check s r true (push s 10) "")) ((Err f) "")))
    (done (= (len text) 0) (do me say w all))
    (next (loop k 0 (- (len text) 1) ((o all)) (next (push o (at text k)))))
    (Ok 0)))'''
ECHO = ECHO.replace('SAID', 'text')


def plain(shown):
    """What a console showed, without its orders: the title, colours, and where the cursor goes."""
    shown = re.sub(rb'\x1b\[(\d*)C', lambda m: b' ' * int(m[1] or 1), shown)   # blanks can be shown as a move to the right,
    shown = re.sub(rb'\x1b\[\d+;1H', b'\n', shown)   # and an empty line as one to the next
    return re.sub(rb'\x1b\][^\x07\x1b]*(\x07|\x1b\\)|\x1b\[[0-?]*[ -/]*[@-~]|\x1b[=>78]', b'', shown)


def in_console():
    """What a person types and sees: a line of Thai, letters of two units, long lines, the ends of the input; then pipes and files."""
    echo, split, whole = compiled('echo', ECHO), compiled('split', SPLIT), compiled('whole', WHOLE)
    raw_echo = compiled('raw_echo', '(fn main ((r raw)) seq (ensures true) (check s r true s "none"))')
    line = lambda prog, *more: command([prog[1]]) if prog is raw_echo else subprocess.list2cmdline([command([prog[1]]), '--grant', 'me=term', '--grant', 'w=mali'])
    base = base_of('console', {})
    # what is typed, byte for byte, in a file; the first word waits for nothing
    def typed(name, keys, want, prog=echo):
        rc, shown = ask('eval', 'console(*a)', f'cmd /d /c "{line(prog)} > {base}/out"'.replace('/', '\\').replace('cmd \\d \\c', 'cmd /d /c'), [((b'', 0), keys)])
        got = left(base).get('out')
        check((rc, got) == (0, want), 'typed: ' + name, rc, got and (len(got), len(want), got[:200]), shown[-300:])
    thai = 'น้ำพริกปลาทู ฿60 ก็ได้ 😀🍜'.encode()
    typed('Thai', thai + b'\r\x1a\r', thai + b'\nE1')
    typed('nothing, then empty lines', b'\r\r\x1a\r', b'\n\nE1')
    typed('an end at once', b'\x1a\r', b'E1')
    typed('Ctrl-Z in a line', b'ab\x1acd\r\x1a\r', b'ab\x1acd\nE1')
    typed('what is wiped out', 'กขค'.encode() + b'\x7f\x7f' + 'ง'.encode() + b'\r\x1a\r', 'กง\nE1'.encode())
    for n in (7997, 7998, 7999, 8000, 8001):
        text = b'a' * n + '😀ก'.encode()
        typed(f'a letter of two units behind {n}', text + b'\r' + b'b\r\x1a\r', text + b'\nb\nE1')
    typed('Ctrl-Z where the next piece begins', b'a' * 8000 + b'\x1ab\r\x1a\r', b'a' * 8000 + b'\x1ab\nE1')
    typed('20000 Thai letters', 'ก'.encode() * 20000 + b'\r\x1a\r', 'ก'.encode() * 20000 + b'\nE1')
    for name, keys, want in (('Thai', thai + b'\r\rb\r\x1a\r', thai + b'\n\nb\n'), ('an end at once', b'\x1a\r', b''), ('Ctrl-Z in a line', b'ab\x1acd\r\x1a\r', b'ab\x1acd\n'),
                             ('20000 Thai letters', 'ก'.encode() * 20000 + b'\r\x1a\r', 'ก'.encode() * 20000 + b'\n'), ('Ctrl-Z where the next piece begins', b'a' * 8000 + b'\x1ab\r\x1a\r', b'a' * 8000 + b'\x1ab\n'),
                             *((f'a letter of two units behind {n}', b'a' * n + '😀ก\r\x1a\r'.encode(), b'a' * n + '😀ก\n'.encode()) for n in (7997, 7998, 7999, 8000))):
        typed('without grants, ' + name, keys, want, raw_echo)
    # what is shown: from a file, so nothing is typed
    def shows(name, prog, text, want):
        ask('put', base, [('in', 'file', blob(text))], False)
        rc, shown = ask('eval', 'console(*a)', f'cmd /d /c "{line(prog)} < {base}/in"'.replace('/', '\\').replace('cmd \\d \\c', 'cmd /d /c'), [])
        got = plain(shown).replace(b'\r\n', b'\n')
        check(rc == 0 and got.strip(b'\n') == want.strip(b'\n'), 'shown: ' + name, rc, len(got), len(want), got[:300], shown[:600])
    shows('Thai', echo, thai + b'\n', thai + b'\nE1')
    shows('one byte at a time', split, thai + b'\n', thai + b'\nE1')
    shows('bytes that are no text', split, b'a\xffb\xe0\xb8\nc\n', 'a\ufffdb\ufffd\nc\nE1'.encode())
    many = b''.join(('%04d ' % i).encode() + ('กขคงจ😀' * 6).encode() + b'\n' for i in range(700))
    shows('%d bytes at once' % len(many), whole, many, many)
    for k in range(4):   # held bytes and 8000 new ones, all of one unit
        text = (b'a' * 99 + b'\n') * 79 + b'a' * (96 + k) + '😀'.encode() + (b'b' * 99 + b'\n') * 82 + b'END\n'
        shows(f'a letter at {7996 + k} and more than 8000 units behind it', whole, text, text)
        shows(f'without grants, a letter at {7996 + k}', raw_echo, text, text)
    for i in range(4): shows(f'without grants, {len(many) + i} bytes', raw_echo, b'a' * i + many, b'a' * i + many)
    shows('without grants, bytes that are no text', raw_echo, b'a\xffb\xe0\xb8\nc\n', 'a\ufffdb\ufffd\nc'.encode())
    shows('without grants, 9000 bytes that are no text', raw_echo, b'\x80' * 300 + b'\n' + b'\x80' * 8700, ('\ufffd' * 300 + '\n' + '\ufffd' * 8700).encode())
    # what a program tells by itself is on a console what it is in a file
    deep = '(fn low ((a int) (b int)) int (ensures true) (/ a b)) (fn mid ((a int)) int (ensures true) (+ 1 (low a (- a 7)))) '
    for name, text, code, more in (('a value', '(fn main () int (ensures true) -9223372036854775807)', 0, []), ('a stop', deep + '(fn main () int (ensures true) (+ 1 (mid 7)))', 1, []),
                                   ('a stop with the input', deep + '(fn main ((r raw)) seq (ensures true) (push "" (mid 7)))', 1, []), ('a stop with grants', deep + '(fn main ((me term) (w actor)) (res int) (ensures true) (Ok (+ 1 (mid 7))))', 1, ['me=term', 'w=mali']),
                                   ('grants that are missing', deep + '(fn main ((me term) (w actor)) (res int) (ensures true) (Ok 1))', 3, ['me=term'])):
        told = subprocess.list2cmdline([command([compiled(name.replace(' ', '_'), text)[1]])] + [w for g in more for w in ('--grant', g)])
        rc, out, err = ask('run', told, b'', None)
        got, shown = ask('eval', 'console(*a)', f'cmd /d /c "{told} < nul"'.replace('/act', '\\act').replace('/x/', '\\x\\'), [])
        check(rc == got == code and out + err and b''.join(plain(shown).split()) == b''.join((out + err).split()), 'on a console: ' + name, rc, out, err, got, shown)
    chat = compiled('chat', act['CHAT'])
    refuses = compiled('refuses', '(fn main ((r raw)) seq (ensures true) (refuse "ข้าว ฿60 😀"))')
    for page in (437, 874, 65001):   # whatever the console takes for its code page, and it stays that
        rc, shown = ask('eval', 'console(*a)', f'cmd /d /c "chcp {page} >nul & {line(chat)} & chcp"'.replace('/act', '\\act').replace('/x/', '\\x\\'), [((b'name?', 1), thai + b'\r'), ((b'name?', 2), b'\x1a\r')])
        text = plain(shown).replace(b'\r\n', b'\n')
        check(b'name? ' + thai + b'\n' + thai + b'!\n' in text and str(page).encode() in text.split(b'E1!')[-1], f'code page {page}', rc, text)
        for prog, want in ((raw_echo, thai + b'\n' + thai), (refuses, thai + '\nข้าว ฿60 😀'.encode())):   # the first line is what the console shows of the typing
            exe = command([prog[1]])
            rc, shown = ask('eval', 'console(*a)', f'cmd /d /c "chcp {page} >nul & {exe} & chcp"'.replace('/act', '\\act').replace('/x/', '\\x\\'), [((b'', 0), thai + b'\r\x1a\r')])
            text = plain(shown).replace(b'\r\n', b'\n')
            check(re.sub(rb'\s*\^Z\s*', b'\n', text).strip().startswith(want) and str(page).encode() in text[-40:], f'without grants, code page {page}', rc, text, want)
    rc, shown = ask('eval', 'console(*a)', line(raw_echo), [((b'', 0), b'ab'), ((b'ab', 1), b'\x03')])
    check(rc == 0xC000013A, 'Ctrl-C ends one without grants', rc, shown)
    # a talk, as a person has it, and the end of it by Ctrl-C
    rc, shown = ask('eval', 'console(*a)', line(chat), [((b'name?', 1), 'มะลิ\r'.encode()), ((b'name?', 2), b'one\r'), ((b'name?', 3), b'\x1a\r')])
    check(rc == 2 and plain(shown).replace(b'\r\n', b'\n') .count(b'E1!\n') == 3 and 'name? มะลิ\nมะลิ!\nname? one\none!\n'.encode() in plain(shown).replace(b'\r\n', b'\n'), 'a talk', rc, shown)
    rc, shown = ask('eval', 'console(*a)', line(chat), [((b'name?', 1), b'ab\x03')])
    check(rc == 0xC000013A, 'Ctrl-C ends it', rc, shown)
    # pipes: an empty message is no end, and a reader who is gone is an error
    exe = command([raw_echo[1]])
    for parts in ([b'a', b'', b'b'], [b'', b'', b'ab'], [b'ab', b''], [b'']):
        want = b''.join(parts)
        got = ask('eval', 'pieces(*a)', exe, parts)
        check(got == (0, want, b''), f'a program without grants, parts {parts}', got)
        got = ask('eval', 'pieces(*a)', line(echo), parts)
        check(got == (0, (want + b'\n' if want else b'') + b'E1', b''), f'line, parts {parts}', got)
    got = ask('eval', 'pieces(*a)', exe, [b'x'], True)
    check(got[0] == 3 and got[2].startswith(b'limit'), 'nobody reads the output', got)
    got = ask('eval', 'pieces(*a)', line(echo), [b'x\n'], True)
    check(got[0] == 2 and got[2] == b'cut off', 'nobody reads what is said', got)


def channels():
    """An input that is a socket, and channels that are missing or closed: closed() of native-act.py has the first of them."""
    raw_echo, echo = compiled('raw_echo', '(fn main ((r raw)) seq (ensures true) (check s r true s "none"))'), compiled('echo', ECHO)
    exe = command([raw_echo[1]])
    talks = subprocess.list2cmdline([command([echo[1]]), '--grant', 'me=term', '--grant', 'w=mali'])
    for data in (b'abcdefg', b''):
        got = ask('eval', 'started(*a)', exe, ['socket', True, True], data)
        check(got == (0, data, b''), f'socket, {data}, without grants', got)
        got = ask('eval', 'started(*a)', talks, ['socket', True, True], data)
        check(got == (0, (data + b'\n' if data else b'') + b'E1', b''), f'socket, {data}, line', got)
        # the system refuses a plain read of such a one: an error, not a wait
        got = ask('eval', 'started(*a)', exe, ['overlapped', True, True], data)
        check(got[:2] == (3, b'') and got[2].startswith(b'limit'), f'overlapped socket, {data}, without grants', got)
        got = ask('eval', 'started(*a)', talks, ['overlapped', True, True], data)
        check(got == (0, b'E6', b''), f'overlapped socket, {data}, line', got)
    # an answer that nobody can get is a limit
    for ends, want in (([True, 0, True], (3, b'')), ([0, True, True], (3, b'')), ([True, True, 0], (0, b'ab')), ([True, 0, 0], (3, b'')), ([0, 0, 0], (3, b'')), (None, (3, b''))):
        got = ask('eval', 'started(*a)', exe, ends, b'ab')
        check(got[:2] == want and (want[0] == 0 or not ends or ends[2] == 0 or got[2].startswith(b'limit')), f'without grants, channels {ends}', got)
    got = ask('eval', 'started(*a)', talks)
    check(got[0] == 2, 'a talk without a console', got)
    # numbers that are no channel, one of which the journal may get
    prog = compiled('shut', '(fn main ((db store) (w actor)) (res int) (ensures true) (let n (do db size) (try m (do db append w "t" "x") (Ok (/ 1 (- n 1))))))')
    base = base_of('channels', {})
    line = subprocess.list2cmdline([command([prog[1]]), '--grant', f'db={base}/db', '--grant', 'w=x'])
    rc = ask('eval', 'started(*a)', line)[0]
    now = left(base)['db']
    check(rc == 0, 'a journal without a console', rc)
    for ends in [None] + [[v, v, v] for v in range(4, 0x300, 4)] + [[0, v, 0] for v in range(4, 0x100, 4)]:
        rc = ask('eval', 'started(*a)', line, ends)[0]
        check((rc, left(base)['db']) == (1, now), f'a stop with channels {ends}', rc)
    for v in range(0x40, 0x200, 4):   # the journal is made while they stand
        ask('eval', 'os.unlink(a[0])', base + '/db')
        rc = ask('eval', 'started(*a)', line, [v, v, v])[0]
        check(rc == 0 and len(left(base)['db']) == len(now), f'a new journal with channels {v}', rc)


def refused():
    """What the rights of Windows close to us, and what another program has open: an ordinary error, and nothing is lost."""
    all_, base = verbs(), base_of('refused')
    before = left(base)
    data, ok, new = 'RD,WD,AD,X,DE', b'0000000003.', b'new'
    def tries(name, path, shut, **want):
        for verb in ('read', 'list', 'create', 'replace'):
            if verb not in want: continue
            for where, w in want[verb].items():
                ask('eval', shut[0] + '(*a)', f'{base}/box/{path}', *shut[1:])
                try: got = does(all_, base, verb, where)
                finally: ask('eval', 'free()')
                now = left(base)
                check(got == w, f'{name}: {verb} {where!r}', got)
                check(now == (before if w != ok else {**before, 'box/' + where: new}), f'{name}: {verb} {where!r}, what is left', set(now) ^ set(before))
                if now != before: base_of('refused')
    whole = does(all_, base, 'list', '')
    # shut: what the file or folder is closed for
    tries('no reading', 'a.txt', ('deny', 'RD'), read={'a.txt': E3}, list={'': whole}, create={'a.txt': E2})
    tries('nothing', 'a.txt', ('deny', data), read={'a.txt': E3}, list={'': whole}, create={'a.txt': E2})
    for what in ('RD', data):   # replace needs the folder, not the file: the new one is as closed as the old one was
        ask('eval', 'deny(*a)', base + '/box/a.txt', what)
        try: got, then = does(all_, base, 'replace', 'a.txt'), does(all_, base, 'read', 'a.txt')
        finally: ask('eval', 'free()')
        now = left(base)
        check((got, then) == (ok, E3) and now == {**before, 'box/a.txt': new} and does(all_, base, 'read', 'a.txt') == b'new.', f'replace of a file that is closed for {what}', got, then, set(now) ^ set(before))
        base_of('refused')
    tries('no listing', 'in', ('deny', 'RD'), read={'in/b.txt': E3}, list={'': whole, 'in': E3}, create={'in/n': E3}, replace={'in/b.txt': E3})
    tries('no new files', 'in', ('deny', 'WD'), read={'in/b.txt': b'b.'}, create={'in/n': E3}, replace={'in/b.txt': E3})
    tries('no new folders', 'in', ('deny', 'AD'), create={'in/x/n': E3})
    tries('held', 'a.txt', ('hold', 0), read={'a.txt': E3}, list={'': whole}, create={'a.txt': E2}, replace={'a.txt': E3})
    tries('held, others read', 'a.txt', ('hold', 1), read={'a.txt': b'hello.'}, replace={'a.txt': E3})
    tries('held, others read and write', 'a.txt', ('hold', 3), read={'a.txt': b'hello.'}, replace={'a.txt': E3})
    tries('held, others do all', 'a.txt', ('hold', 7), read={'a.txt': b'hello.'}, replace={'a.txt': ok})
    tries('locked bytes', 'a.txt', ('hold', 7, True), read={'a.txt': b'E6 cut off'}, replace={'a.txt': ok})
    # a journal: the same in front of every start; whatever happens, afterwards it holds the rounds that ended well
    notes = compiled('refused_notes', act['NOTES'])
    def note(ops, end='ok'): return runs(notes, base, 'db=@/db', 'by=mali', 'ops=' + ops, 'end=' + end, log=False)
    BAD, BUSY = b'grant-bad', b'journal-busy'
    for name, path, shut, starts, erases in (
            ('no reading', 'db', ('deny', 'RD'), BAD, None), ('no writing', 'db', ('deny', 'WD,AD'), BAD, None), ('nothing', 'db', ('deny', data), BAD, None),
            ('the lock, nothing', 'db.lock', ('deny', data), BAD, None), ('held', 'db', ('hold', 0), BAD, None), ('held, others read', 'db', ('hold', 1), BAD, None),
            ('the lock, held', 'db.lock', ('hold', 0), BAD, None), ('locked bytes', 'db', ('hold', 7, True), BAD, None), ('the lock, locked', 'db.lock', ('hold', 7, True), BUSY, None),
            ('held, others read and write', 'db', ('hold', 3), None, False), ('held, others do all', 'db', ('hold', 7), None, True), ('no new files beside it', '', ('deny', 'WD'), None, False)):
        base = base_of('refused', {'a.txt': b''})
        first = note('aone|atwo')
        was = left(base)['db']
        def shut_in(ops):
            ask('eval', shut[0] + '(*a)', f'{base}/{path}', *shut[1:])
            try: return note(ops)
            finally: ask('eval', 'free()')
        got = shut_in('athree')
        if starts:
            check(got[0] == 3 and got[1].startswith(b'limit\nwhat: ' + starts) and left(base)['db'] == was, f'journal, {name}', got)
        else:
            check(got == (0, b'') and left(base)['db'].startswith(was) and left(base)['db'] != was, f'journal, {name}: append', got)
            was, got = left(base)['db'], shut_in('e1')
            check(got == (0, b'') and b'one' not in left(base)['db'] if erases else got[0] == 2 and b'cut off' in got[1] and left(base)['db'] == was, f'journal, {name}: erase', got)
        had = note('r1', 'x')[1]
        check(first == (0, b'') and (b',o,ne' in had) == (not erases) and b',t,wo' in had and (b',t,hree' in had) == (not starts), f'journal, {name}: what it holds', first, had)
        got, now = note('afour'), left(base)
        check(got == (0, b'') and note('r1', 'x')[1].startswith(had[:-1]) and b'four' in now['db'] and set(now) == {'box', 'box/a.txt', 'outside', 'outside/secret', 'db', 'db.lock'}, f'journal, {name}: afterwards', got, set(now))
    # a new journal where nobody may make one, and one left over by a killed program that cannot be taken away
    base = base_of('refused', {'a.txt': b''})
    ask('eval', 'deny(*a)', base, 'WD')
    try: got = note('aone')
    finally: ask('eval', 'free()')
    check(got[0] == 3 and got[1].startswith(b'limit\nwhat: grant-bad\n') and 'db' not in left(base), 'a new journal where none may be', got)
    note('aone'); was = left(base)['db']
    ask('put', base, [('db.rewrite', 'file', blob(b'half'))], False)
    ask('eval', 'hold(*a)', base + '/db.rewrite', 0)
    try: got = note('atwo')
    finally: ask('eval', 'free()')
    now = left(base)['db']
    check(got[0] == 3 and got[1].startswith(b'limit\nwhat: grant-bad\n') and now == was, 'a .rewrite that is held', got, now)
    got = note('athree')
    check(got == (0, b'') and left(base)['db'].startswith(now) and 'db.rewrite' not in left(base), 'a .rewrite afterwards', got)


def food():
    """The app of examples/food as a person has it: what it says, what it remembers, killed, twice at once, and its start by food.cmd."""
    joined = subprocess.run([sys.executable, REF, '--grant', 'root=' + HOME, '--grant', 'out=term', '--grant', 'start=examples/food/app', HOME + '/tools/join-joined.mlt'], capture_output=True, check=True).stdout
    app, grants = compiled('food', joined), ['me=term', 'db=@/../db', 't=clock', 'dice=random', 'by=me']
    ask_, past = 'อยากกินอะไร> '.encode(), 'ประวัติ'.encode()
    # what does not hang on the clock and the dice is the same as core/ref.py says
    for name, text in {'help': 'ช่วย\n', 'an unknown word': 'ข้าว พิซซ่า\n', 'nothing fits': 'ข้าว 0\n', 'nothing fits, too hot': 'ของหวาน เผ็ดมาก', 'no history': 'ประวัติ\n', 'CR LF': 'ช่วย\r\n', 'too long': 'ก' * 2000 + '\n', 'nobody there': ''}.items():
        both('food: ' + name, app, grants, lambda d: os.mkdir(d), stdin=None, input=text.encode())
    both('food: no text', app, grants, lambda d: os.mkdir(d), stdin=None, input=b'\xff\xe0\n')
    base = base_of('food', {})
    line = subprocess.list2cmdline([command([app[1]])] + [w for g in grants for w in ('--grant', g.replace('@/..', base))])
    def says(text):
        rc, out, err = ask('run', line, text.encode() + b'\n', None)
        check(rc == 0 and err == b'' and out.startswith(ask_), 'food: ' + text, rc, out, err)
        return out[len(ask_):].decode()
    def names(text):
        return [l.split('  ', 1)[1] for l in text.splitlines()] if '  ' in text else []
    eaten = []
    for wish, rounds, fits in (('ข้าว 60 ไม่เผ็ด', 25, lambda k, p, h: k == 'ข้าว' and p <= 60 and h == 'ไม่เผ็ด'), ('', 25, lambda *a: True), ('กับข้าว45', 25, lambda k, p, h: k == 'กับข้าว' and p <= 45), ('เผ็ดมาก', 25, lambda k, p, h: h == 'เผ็ดมาก')):
        for _ in range(rounds):
            first, second, *rest = says(wish).splitlines()
            kind, price, heat = second.split(' · ')
            check(first.startswith('มื้อนี้กิน ') and fits(kind, int(price.split()[0]), heat) and not rest, f'food: a dish for {wish!r}', first, second, rest)
            check(not eaten or first[11:] != eaten[-1], 'food: another dish than the last', eaten[-1:], first)
            eaten.append(first[11:])
    check(len(set(eaten[50:75])) > 1, 'food: of a few dishes more than one comes', set(eaten[50:75]))
    told = says('ประวัติ')
    check(names(told) == eaten[:-11:-1], 'food: the last ten, newest first', told, eaten[-10:])
    # the same journal here
    here = act['tempfile'].mkdtemp(dir=TMP)
    open(here + '/db', 'wb').write(left(base)['db'])
    rc, out, err = here_run([sys.executable, REF, *[w for g in grants for w in ('--grant', g.replace('@/..', here))], app[0]], stdin=None, input=past + b'\n')
    check((rc, out[len(ask_):].decode(), err) == (0, told, b''), 'food: the history that core/ref.py tells from the journal', rc, out, err)
    # killed: what was there is there, and at most the dish of the killed one more
    more = 0
    before = names(told)
    for i in range(60):
        rc = ask('eval', 'cut(*a)', line, b'\n', i / 4000)
        now = names(says('ประวัติ'))
        check(now == before or now[1:] == before[:9], f'food: killed after {i / 4} ms', rc, before, now)
        more += now != before; before = now
    print(f'food killed 60 times: {more} dishes were remembered, the journal was whole each time')
    first, second = ask('eval', 'two(*a)', line, b'\n')
    check(first[0] == 0 and first[1].startswith(ask_ + 'มื้อนี้กิน '.encode()) and second[0] == 3 and second[2].startswith(b'limit\nwhat: journal-busy\n'), 'food: two at the same time', first, second)
    # as somebody starts it by a double click, from a folder with a blank and Thai letters in its name
    with open(HOME + '/examples/food/food.cmd', 'rb') as f: start = f.read()
    check(start.isascii() and start.count(b'\n') == start.count(b'\r\n'), 'food.cmd has lines as Windows has them')
    folder = 'อาหาร ของ ฉัน (1) & เพื่อน'
    ask('put', base + '/' + folder, [('food.cmd', 'file', blob(start)), ('food.exe', 'file', blob(open(app[1], 'rb').read()))], True)
    clicked = f'cmd /d /c ""{base}/{folder}/food.cmd""'.replace(base, base.replace('/', '\\')).replace(folder + '/', folder + '\\').replace('/' + folder, '\\' + folder)
    question = ask_.strip()
    rc, shown = ask('eval', 'console(*a)', clicked, [((question, 1), 'ข้าว 60 ไม่เผ็ด\r'.encode()), ((b'Press any key', 1), b' '), ((question, 2), past + b'\r'), ((b'Press any key', 2), None)])
    text = plain(shown).replace(b'\r\n', b'\n').decode()
    dish = re.search('มื้อนี้กิน (.*)\n(ข้าว · \\d+ บาท · ไม่เผ็ด)\n', text)
    now = left(base)
    check(rc != 'late' and dish and re.search(r'\d\d/\d\d/\d{4} \d\d:\d\d  ' + dish[1] + '\n', text) and set(r for r in now if r.startswith(folder + '/')) == {folder + '/' + n for n in ('food.cmd', 'food.exe', 'food.journal', 'food.journal.lock')}, 'food.cmd', rc, text, set(now))
    check(ask('eval', "b'food.exe' in subprocess.run(['tasklist'], capture_output=True).stdout") is False, 'a closed window leaves no program')


def main():
    parts = ['paths', 'grants', 'ends', 'order', 'values', 'steps', 'journal', 'opening', 'damage', 'killed', 'names', 'listing', 'links', 'rights', 'share', 'writers', 'term', 'closed', 'channels', 'refused', 'console', 'food']
    act.update(names=names, listing=listing, share=share, links=links, rights=rights, writers=writers, console=in_console, food=food, channels=channels, refused=refused)
    for name in parts:
        if PARTS and name not in PARTS: continue
        began, had = time.time(), act['count']
        try: act[name]()
        except Enough: print(name, 'ends here where native-act.py starts programs of its own or a terminal; writers() has the second writers')
        except Skip as e: skipped[str(e)] = skipped.get(str(e), 0) + 1; print(name, 'ended by', e)
        print(f"{name}: {act['count'] - had} checks, {time.time() - began:.0f} s", flush=True)
    print('left out:', skipped)
    for (a, b), n in words.items(): print('  words:', n, a, b)
    ask('gone', 't'); ask('gone', 'x')
    act['shutil'].rmtree(TMP, ignore_errors=True)
    print(f"{act['count'] - len(act['bad'])}/{act['count']} checks agree")
    return bool(act['bad'])


sys.exit(main())
