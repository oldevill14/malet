#!/usr/bin/env python3
"""Read executables for Windows strictly: every number in the headers, the sections, the imports, and that the code stays inside.
Usage: pe.py FILE ...   Exit 1 at the first file that is not as it should be."""
import struct, sys

LAYER = ['GetStdHandle', 'ReadFile', 'WriteFile', 'VirtualAlloc', 'ExitProcess', 'GetLastError']   # what the layer itself calls
TIMES = ['VirtualProtect', 'GetTickCount64', 'AcquireSRWLockExclusive', 'ReleaseSRWLockExclusive', 'SetEvent', 'WaitForSingleObject', 'Sleep']   # the layer for the time of a round
WANTED = [('KERNEL32.dll', LAYER + ['VirtualFree', 'AddVectoredExceptionHandler', 'GetCommandLineW', 'WideCharToMultiByte', 'MultiByteToWideChar', 'GetConsoleMode',
                                   'ReadConsoleW', 'WriteConsoleW', 'GetFileType', 'GetFileInformationByHandle', 'CloseHandle', 'DuplicateHandle', 'FlushFileBuffers',
                                   'LockFile', 'SetFileInformationByHandle', 'GetFinalPathNameByHandleW', 'GetFullPathNameW', 'GetSystemTimePreciseAsFileTime', 'GetNamedPipeInfo']),
          ('ntdll.dll', ['NtCreateFile', 'NtQueryDirectoryFile', 'NtSetInformationFile', 'RtlDosPathNameToNtPathName_U', 'RtlNtStatusToDosError', 'NtQuerySecurityObject', 'NtSetSecurityObject']),
          ('bcrypt.dll', ['BCryptGenRandom']),
          ('KERNEL32.dll', TIMES + ['CreateEventW', 'CreateThread', 'SetConsoleCtrlHandler']),
          ('WS2_32.dll', ['WSAStartup', 'WSASocketW', 'setsockopt', 'bind', 'listen', 'getsockname', 'accept', 'ioctlsocket', 'recv', 'send', 'shutdown', 'closesocket', 'WSAPoll'])]   # a second time, so that no function changes its number


def check(b):
    def u(form, at):
        return struct.unpack_from('<' + form, b, at)
    def text(rva, size=None):   # bytes at a place in memory, through the sections
        for name, vsize, va, raw, at in sections:
            if va <= rva < va + vsize:
                assert rva - va < raw, 'a place that is not in the file'
                return b[at + rva - va:at + raw] if size is None else b[at + rva - va:at + rva - va + size]
        raise AssertionError(f'{rva:x} is in no section')
    assert b[:2] == b'MZ' and len(b) % 512 == 0
    pe, = u('I', 60)
    assert pe % 8 == 0 and b[pe:pe + 4] == b'PE\0\0'
    machine, count, _, symbols, how_many, opt_size, flags = u('HHIIIHH', pe + 4)
    assert (machine, count, symbols, how_many, opt_size) == (0x8664, 2, 0, 0, 240)
    assert flags == 0x23   # no relocations, executable, large addresses
    o = pe + 24
    magic, _, code, data, bss, entry, base_of_code, base, align, file_align = u('HHIIIIIQII', o)
    assert (magic, bss, align, file_align) == (0x20b, 0, 4096, 512) and base % 65536 == 0
    os_major, os_minor, _, _, sub_major, sub_minor, win32, image, headers, checksum, subsystem, dll = u('HHHHHHIIIIHH', o + 40)
    assert (os_major, os_minor, sub_major, sub_minor, win32, checksum, subsystem) == (6, 0, 6, 0, 0, 0, 3)
    assert dll == 0x8100   # no code in data, aware of terminal servers; not movable, as there are no relocations
    stack, stack_now, heap, heap_now, loader, dirs = u('QQQQII', o + 72)
    assert stack == stack_now and stack % 4096 == 0 and heap >= heap_now and (loader, dirs) == (0, 16)
    directory = [u('II', o + 112 + 8 * i) for i in range(16)]
    assert all(d == (0, 0) for i, d in enumerate(directory) if i not in (1, 12))
    sections, end, file_end = [], 4096, headers
    assert headers == 512 >= o + 240 + 80
    assert not any(b[o + 240 + 80:headers])
    for i in range(count):
        name, vsize, va, raw, at, r, l, nr, nl, kind = struct.unpack_from('<8sIIIIIIHHI', b, o + 240 + 40 * i)
        assert va == end and at == file_end and raw % 512 == 0 and 0 < vsize <= raw < vsize + 512 and (r, l, nr, nl) == (0, 0, 0, 0)
        assert (name.rstrip(b'\0'), kind) == [(b'.data', 0xc0000040), (b'.text', 0x60000020)][i]
        sections.append((name, vsize, va, raw, at))
        end, file_end = va + (vsize + 4095) // 4096 * 4096, at + raw
    assert end == image and file_end == len(b)
    assert (data, code, base_of_code) == (sections[0][3], sections[1][3], sections[1][2])
    # imports: for each library two equal lists of names, the second of which is its part of the table that the loader fills
    rva, size = directory[1]
    table, whole = directory[12]
    assert size == 20 * (len(WANTED) + 1) and text(rva + size - 20, 20) == bytes(20) and table % 8 == 0
    first = table
    for i, (library, functions) in enumerate(WANTED):
        names, stamp, chain, called, part = struct.unpack('<5I', text(rva + 20 * i, 20))
        n = 8 * (len(functions) + 1)
        assert (stamp, chain, part) == (0, 0, first) and text(called).split(b'\0')[0].decode() == library and text(names, n) == text(part, n)
        places = struct.unpack(f'<{len(functions) + 1}Q', text(part, n))
        assert places[-1] == 0 and all(p % 2 == 0 and text(p, 2) == b'\0\0' for p in places[:-1])
        assert [text(p + 2).split(b'\0')[0].decode() for p in places[:-1]] == functions
        first += n
    assert first == table + whole
    # the section of code: n words, the table, then the layer, which begins with eleven jumps and where the program starts
    _, vsize, va, _, at = sections[1]
    n = (entry - va) // 8
    assert (entry - va) % 16 == 0 and 0 < n and entry < va + vsize
    s = b[at:at + vsize]
    assert all(s[8 * n + 5 * i] == 0xe9 and 0 < struct.unpack_from('<i', s, 8 * n + 5 * i + 1)[0] < 4096 for i in range(11)) and s[8 * n + 55] == 0xcc
    start = 8 * n + 5 + struct.unpack_from('<i', s, 8 * n + 1)[0]
    pages = (start + 4096) // 4096 * 4096   # the translation has pages of its own, from which the right to run can be taken
    for i in range(n):
        to = 4 * i + struct.unpack_from('<i', s, 4 * n + 4 * i)[0]
        assert to == 8 * n + 55 or to >= pages and to < vsize, f'word {i} leads outside'
    calls = {}   # each call through the table of the system goes to one of the functions
    layer = s[8 * n:struct.unpack_from('<i', s, 8 * n + 1)[0] + 8 * n + 512]
    for i in range(len(layer) - 5):
        if layer[i:i + 2] == b'\xff\x15':
            to = entry + i + 6 + struct.unpack_from('<i', layer, i + 2)[0]
            if table <= to < table + whole and (to - table) % 8 == 0:
                calls[(to - table) // 8] = 1
    names = [f for _, functions in WANTED for f in functions + ['']]
    assert sorted(calls) == sorted(names.index(f) for f in LAYER + TIMES + ['VirtualFree', 'WideCharToMultiByte', 'MultiByteToWideChar', 'GetConsoleMode', 'ReadConsoleW', 'WriteConsoleW', 'GetNamedPipeInfo']), calls
    return n


if __name__ == '__main__':
    for path in sys.argv[1:]:
        with open(path, 'rb') as f:
            print(path, 'words', check(f.read()))
