#!/usr/bin/env python3
"""The programs of the conformance suites, made by mw, on a Windows machine that ssh reaches: bytes on both channels and exit code.
Usage: windows.py MW HOST FOLDER [DIR ...]   FOLDER is there and ours, with / between its parts; everything goes into FOLDER/run.
One program at a time, below normal priority, 10 seconds each; one that takes longer is ended by its number and counts as wrong.
Exit 1 when a program disagrees."""
import base64, os, subprocess, sys, tarfile, tempfile

HOME = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HOME + '/tests')
import pe, suite

RUN = r'''
$ErrorActionPreference = 'Stop'
Set-Location 'FOLDER'
if (Test-Path run) { Remove-Item -Recurse run }
tar -xf run.tar
Set-Location run
$codes = foreach ($x in Get-ChildItem *.exe | Sort-Object Name) {
  $n = $x.BaseName
  $p = New-Object System.Diagnostics.Process
  $p.StartInfo.FileName = $env:ComSpec
  $p.StartInfo.Arguments = "/d /c .\$n.exe <$n.in >$n.out 2>$n.err"
  $p.StartInfo.UseShellExecute = $false
  $p.StartInfo.WorkingDirectory = $PWD.Path
  [void]$p.Start()
  try { $p.PriorityClass = 'BelowNormal' } catch { }
  if ($p.WaitForExit(10000)) { "$n $($p.ExitCode)" } else { taskkill /T /F /PID $p.Id | Out-Null; "$n late" }
}
$codes | Out-File -Encoding ascii codes.txt
tar -cf ../back.tar codes.txt *.out *.err
'''


def main(mw, host, folder, *dirs):
    suite.X86 = True
    wanted = []   # name, exit code, file 1, file 2
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(tmp + '/run.tar', 'w') as tar:
            os.mkdir(tmp + '/run')
            for d in dirs or suite.FOLDERS:
                for line in open(d + '/expect.txt'):
                    if not line.strip():
                        continue
                    name, want = line.strip().split(' ', 1)
                    source, base, more = suite.contents(f'{d}/{name}'), f'{d}/{name}'[:-4], []
                    if os.path.basename(d.rstrip('/')) == 'conformance-act' or want.split()[0] in ('pass', 'fail'):
                        want, *more = suite.outcome(source)
                    code, out, err = suite.run([mw], source)
                    granted = want == 'limit' and code == 0 and suite.takes_granted(source)   # nothing is granted here; tests/windows-act.py grants
                    if want in ('reject', 'limit') and not granted or suite.has_par(source) and code:
                        assert code == 2 and not out, (name, code, err)
                        continue
                    assert code == 0, (name, code, err)
                    pe.check(out)
                    n = f'{len(wanted):05}'
                    right = (3, b'', b'limit\nwhat: grant-missing') if granted else suite.expected(source, want, base, more[0] if more else suite.contents(base + '.out'))[0]
                    wanted.append((os.path.basename(d.rstrip('/')), name, *right))
                    for end, data in (('.exe', out), ('.in', suite.contents(base + '.in'))):
                        with open(f'{tmp}/run/{n}{end}', 'wb') as f:
                            f.write(data)
            tar.add(tmp + '/run', 'run')
        subprocess.run(['scp', '-q', tmp + '/run.tar', f'{host}:{folder}/'], check=True)
        script = base64.b64encode(RUN.replace('FOLDER', folder).encode('utf-16-le')).decode()
        done = subprocess.run(['ssh', host, f'powershell -NoProfile -NonInteractive -EncodedCommand {script}'], capture_output=True)
        if done.returncode:
            sys.exit(done.stderr.decode('utf-8', 'replace'))
        subprocess.run(['scp', '-q', f'{host}:{folder}/back.tar', tmp + '/'], check=True)
        with tarfile.open(tmp + '/back.tar') as tar:
            tar.extractall(tmp + '/back', filter='data')
        codes = dict(line.split() for line in open(tmp + '/back/codes.txt'))
        good, all_of = {}, {}
        for i, (suite_name, name, *right) in enumerate(wanted):
            n = f'{i:05}'
            got = [codes.get(n), suite.contents(f'{tmp}/back/{n}.out'), suite.contents(f'{tmp}/back/{n}.err')]
            right[0] = str(right[0])
            if right[2] == b'limit\nwhat: grant-missing': got[2] = b'\n'.join(got[2].split(b'\n')[:2])
            all_of[suite_name] = all_of.get(suite_name, 0) + 1
            good[suite_name] = good.get(suite_name, 0) + (got == right)
            if got != right:
                print('FAIL', name, got[0], got[1][:80], got[2][:99], 'want', right[0], right[1][:80], right[2][:99])
    for name in all_of:
        print(f'{name}: {good[name]}/{all_of[name]}')
    return good != all_of


sys.exit(main(*sys.argv[1:])) if len(sys.argv) > 3 else sys.exit(__doc__)
