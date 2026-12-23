"""A server on 127.0.0.1 for the tests of fetch and ask. The path says how it answers; seen holds what came, without the headers that name the sender."""
import re, socket, ssl, subprocess, threading, time


class Far:
    def __init__(self, tls=None):
        self.s, self.seen, self.tls, self.now, self.most = socket.create_server(('127.0.0.1', 0), backlog=128), [], tls, 0, 0
        self.port, self.lock = self.s.getsockname()[1], threading.Lock()
        threading.Thread(target=self.go, daemon=True).start()

    def go(self):
        while True:
            threading.Thread(target=self.one, args=self.s.accept()[:1], daemon=True).start()

    def one(self, c):
        with self.lock:
            self.now += 1
            self.most = max(self.most, self.now)
        try:
            with c:
                c.settimeout(20)
                self.talk(self.tls.wrap_socket(c, server_side=True) if self.tls else c)
        except (OSError, ValueError):
            pass
        with self.lock:
            self.now -= 1

    def talk(self, c):
        got = b''
        while b'\r\n\r\n' not in got:
            more = c.recv(65536)
            if not more:
                return
            got += more
        head, body = got.split(b'\r\n\r\n', 1)
        names = {n.lower(): v for n, v in (h.split(b': ', 1) for h in head.split(b'\r\n')[1:])}
        size = int(names.get(b'content-length', 0))
        while len(body) < size:
            more = c.recv(65536)
            if not more:
                break
            body += more
        line = head.split(b'\r\n')[0]
        self.seen.append((line, sorted((n, v) for n, v in names.items() if n != b'user-agent'), body))
        path = line.split(b' ')[1]
        how, _, rest = re.split(rb'[?#]', path[1:])[0].partition(b'/')
        ok = b'HTTP/1.1 200 OK\r\n'
        if how == b'size':
            c.sendall(ok + b'Content-Length: %d\r\n\r\n' % int(rest) + bytes(i * 7 % 256 for i in range(int(rest))))
        elif how == b'open':   # the end of the connection is the end of the answer
            c.sendall(ok + b'\r\n' + b'o' * int(rest))
        elif how == b'echo':
            c.sendall(ok + b'Content-Length: %d\r\n\r\n' % len(body) + body)
        elif how == b'code':
            c.sendall(b'HTTP/1.1 ' + rest + b' Said\r\nLocation: /size/3\r\nContent-Length: 4\r\n\r\ncode')
        elif how == b'stuck':   # the head of an answer whose body never comes
            c.sendall(b'HTTP/1.1 ' + rest + b' Said\r\nContent-Length: 4\r\n\r\n')
            c.recv(1)
        elif how == b'large':
            c.sendall(b'HTTP/1.1 ' + rest + b' Said\r\n\r\n' + b'l' * 300000)
        elif how == b'cut':
            c.sendall(ok + b'Content-Length: 99\r\n\r\ncut')
        elif how == b'chunks':
            c.sendall(ok + b'Transfer-Encoding: chunked\r\nTrailer: X-T\r\n\r\n3\r\nabc\r\n2\r\nde\r\n0\r\nX-T: tail\r\n\r\n')
        elif how == b'badchunk':
            c.sendall(ok + b'Transfer-Encoding: chunked\r\n\r\n3\r\nabc\r\nzz\r\n')
        elif how == b'continue':
            c.sendall(b'HTTP/1.1 100 Continue\r\n\r\n' + ok + b'Content-Length: 2\r\n\r\nhi')
        elif how == b'nothing':
            pass
        elif how == b'noise':
            c.sendall(b'what is this\r\n\r\n')
        elif how == b'silent':
            c.recv(1)
        elif how == b'drip':   # never still for long, and never done
            c.sendall(ok + b'\r\n')
            for _ in range(200):
                c.sendall(b'.')
                time.sleep(.05)
        elif how == b'wait':
            time.sleep(int(rest) / 1000)
            c.sendall(ok + b'Content-Length: 4\r\n\r\nlate')
        else:
            c.sendall(ok + b'Content-Length: 5\r\n\r\nplain')


def self_signed(folder):
    subprocess.run(['/usr/bin/openssl', 'req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-keyout', folder + '/key', '-out', folder + '/cert', '-days', '2', '-subj', '/CN=127.0.0.1'],
                   check=True, capture_output=True, timeout=60)
    tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    tls.load_cert_chain(folder + '/cert', folder + '/key')
    return tls


def children(pid):
    """The processes that pid started and that are not reaped: (pid, state)."""
    rows = [r.split() for r in subprocess.run(['ps', '-axo', 'pid=,ppid=,stat='], capture_output=True, text=True, timeout=30).stdout.splitlines()]
    return [(int(p), s) for p, parent, s in rows if int(parent) == pid]


def until(good, seconds):
    end = time.time() + seconds
    while time.time() < end:
        if good():
            return True
        time.sleep(.03)
    return good()
