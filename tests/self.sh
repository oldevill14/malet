#!/bin/sh
# The compiler compiles itself: G1 (run by ref.py) = G2 (run by G1) = G3 (run by G2), byte for byte.
# The hand-written seed reaches the same bytes through compiler/boot.mlt, an older compiler that is never edited:
# seed06 makes it run, it compiles compiler.mlt, and that program compiles compiler.mlt once more.
# Then G2 takes the conformance cases, the fuzz programs, and programs that show storage is given back.
# Usage: tests/self.sh [FUZZ_COUNT]   Exit 1 at the first disagreement.
set -e
cd "$(dirname "$0")/.."
src=$PWD/compiler/compiler.mlt
boot=$PWD/compiler/boot.mlt
tmp=$(mktemp -d)
echo "output in $tmp"
python3 core/ref.py --in "$src" "$src" >"$tmp/G1"
chmod +x "$tmp/G1"
"$tmp/G1" <"$src" >"$tmp/G2"
chmod +x "$tmp/G2"
"$tmp/G2" <"$src" >"$tmp/G3"
cmp "$tmp/G1" "$tmp/G2"
# the same bytes again, starting from the hand-written seed instead of ref.py
(cd seed && ./build.sh seed06) >"$tmp/seed.txt"
seed=$PWD/seed/seed06
(cd "$tmp" && "$seed" <"$boot" && ./out <"$src" >S0 && chmod +x S0 && ./S0 <"$src" >S1)
cmp "$tmp/S1" "$tmp/G2"
cmp "$tmp/G2" "$tmp/G3"
codesign --verify "$tmp/G2"
echo "fixed point $(shasum -a 256 "$tmp/G2" | cut -c1-64)"
tests/runtime.sh
python3 tests/suite.py -v --with "$tmp/G2"
python3 tests/std/run.py --with "$tmp/G2"
python3 tests/native-act.py "$tmp/G2" </dev/null
python3 tests/native-service.py "$tmp/G2" </dev/null
python3 core/real-test/run.py --kills 20 --native "$tmp/G2" </dev/null

# Checking: the programs of this compiler never use a box again that was given back, fill it with 0x77 instead,
# end with exit 10 when one is used, and with exit 9 when anything but the answer is still held at the end.
# This compiler itself stops when it would give back a box at a place that some way reaches without making it.
sed "s/^(fn checking .*/(fn checking () bool (ensures true) true)/" "$src" >"$tmp/checking.mlt"
! cmp -s "$src" "$tmp/checking.mlt"
"$tmp/G2" <"$tmp/checking.mlt" >"$tmp/check"
chmod +x "$tmp/check"
"$tmp/check" <"$src" >"$tmp/checked"
chmod +x "$tmp/checked"
"$tmp/checked" <"$src" | cmp - "$tmp/G2"
python3 tests/suite.py -v --with "$tmp/check"
python3 tests/std/run.py --with "$tmp/check"
python3 tests/native-act.py "$tmp/check" checking </dev/null
python3 tests/native-service.py "$tmp/check" checking </dev/null
python3 tests/fuzz-data.py "$tmp/check" --seed 3 --count 1500 </dev/null
python3 tests/fuzz-data.py "$tmp/check" --form --seed 5 --count 1500 </dev/null
python3 tests/fuzz-data.py "$tmp/check" --ways --seed 5 --count 1000 </dev/null

# par starts workers only for work that is big enough; these two compilers, one of them checking, start them always.
for from in "$src" "$tmp/checking.mlt"; do
  sed "s/^(fn par_wait .*/(fn par_wait () int (ensures true) -1)/" "$from" >"$tmp/eager.mlt"
  ! cmp -s "$from" "$tmp/eager.mlt"
  "$tmp/G2" <"$tmp/eager.mlt" >"$tmp/eager"
  chmod +x "$tmp/eager"
  python3 tests/suite.py -v --with "$tmp/eager" core/conformance-par
  python3 tests/fuzz-data.py "$tmp/eager" --par --seed 4 --count 1000 </dev/null
done
python3 tests/par.py "$tmp/G2"

# the compiler with the reasons in it: the same executables, the reports of ref.py, programs of more than 1 MB
compiler/build.sh "$tmp/mc" x86-here
"$tmp/mc" <"$src" | cmp - "$tmp/G2"
python3 tests/native-test.py "$tmp/mt"
python3 tests/explain.py "$tmp/mc" 2000 </dev/null
python3 tests/large.py "$tmp/mc" </dev/null
# programs for x86-64: the .exe is read strictly, the same code runs here in the other wrapping, and the compiler so made writes the same bytes
# (tests/windows.py runs them on a Windows machine)
"$tmp/mw" <"$src" >"$tmp/G2.exe"
python3 tests/pe.py "$tmp/G2.exe"
python3 tests/suite.py -v --x86 --with "$tmp/x86-here"
"$tmp/x86-here" <"$src" >"$tmp/x86"
chmod +x "$tmp/x86"
"$tmp/x86" <"$src" | cmp - "$tmp/G2"
# and with the long way to every stop in programs of every size
sed 's/(if (> (len near_enough) 0) (made_file near_enough)/(if false ""/; s/(if (<= base (REACH)) (set code/(if false (set code/' "$tmp/checking.mlt" >"$tmp/gaps.mlt"
[ "$(diff "$tmp/checking.mlt" "$tmp/gaps.mlt" | grep -c '^>')" = 2 ]
"$tmp/G2" <"$tmp/gaps.mlt" >"$tmp/gaps"
chmod +x "$tmp/gaps"
python3 tests/suite.py -v --with "$tmp/gaps"
python3 tests/fuzz-data.py "$tmp/gaps" --ways --seed 8 --count 500 </dev/null

# Storage given back is used again: each program would need gigabytes otherwise. PROGRAM ANSWER BYTES
small() {
  echo "$1" | "$tmp/G2" >"$tmp/$4"
  chmod +x "$tmp/$4"
  /usr/bin/time -l "$tmp/$4" </dev/null >"$tmp/out" 2>"$tmp/err"
  peak=$(awk '/peak memory footprint/ { print $1 }' "$tmp/err")
  [ "$(cat "$tmp/out")" = "value $2" ]
  [ "$peak" -lt "$3" ]
  echo "$4: $peak bytes at most"
}
small '(data P (P (a int) (b seq))) (fn main () int (ensures true) (loop i 1 100000000 ((n 0)) (let p (P (a i) (b "xy")) (next (bxor n (get p a))))))' 100000000 4000000 made-and-dropped
small '(fn main () int (ensures true) (let s (loop i 1 1000000 ((s "")) (next (push s i))) (loop i 0 999999 ((t s)) (next (set t i (+ i (at t i)))) (at t 999999))))' 1999999 40000000 million-pushes-and-sets
small '(fn main () int (ensures true) (let m (loop i 1 1000000 ((m (empty (map int int)))) (next (mput m (% (* i 7919) 1000003) i))) (+ (len m) (at m 500))))' 1993184 100000000 million-puts
small '(fn main () int (ensures true) (len (loop i 1 10000000 ((m (empty (map int int)))) (next (mdel (mput m i i) (- i 10))))))' 10 4000000 put-and-taken-out

# Spilling: a compiler that hands out only registers 0, 9 and 20, or none, passes the cases,
# and the compiler built by it still writes the same bytes.
for few in '(or (= x 0) (or (= x 9) (= x 20)))' false; do
  sed "s/^(fn usable .*/(fn usable ((x int)) bool (ensures true) $few)/" "$src" >"$tmp/few.mlt"
  ! cmp -s "$src" "$tmp/few.mlt"
  "$tmp/G2" <"$tmp/few.mlt" >"$tmp/few"
  chmod +x "$tmp/few"
  "$tmp/few" <"$src" >"$tmp/spilled"
  chmod +x "$tmp/spilled"
  "$tmp/spilled" <"$src" | cmp - "$tmp/G2"
  python3 tests/suite.py --with "$tmp/few"
  python3 tests/fuzz-data.py "$tmp/few" --seed 2 --count 500 </dev/null
done

echo '(fn main () int (ensures true) (loop i 0 9223372036854775807 ((n 0) (s "")) (next (len s) (push s i))))' |
  "$tmp/G2" >"$tmp/endless"
chmod +x "$tmp/endless"
rc=0
out=$("$tmp/endless" 2>"$tmp/err") || rc=$?
[ "$rc$out$(cat "$tmp/err")" = 3limit ]
echo "storage used up: limit, exit 3"

# an answer that cannot be delivered is a limit too, for both forms of main
# while a stop stays a stop: the exit code tells what happened even when the message is lost
want=3limit
for p in '(fn main () int (ensures true) 5)' '(fn main () bool (ensures true) (= 1 1))' \
  '(fn main ((x raw)) seq (ensures true) "hi")' '(fn main () int (ensures true) (/ 1 0))'; do
  case $p in *'/ 1 0'*) want=$(printf '1what: divide-by-zero\nwhere: 1:32 main body') ;; esac
  echo "$p" | "$tmp/G2" >"$tmp/lost"
  chmod +x "$tmp/lost"
  rc=0
  python3 -c 'import os,sys,subprocess as s
r, w = os.pipe(); os.close(r)
sys.exit(abs(s.run(sys.argv[1], stdin=s.DEVNULL, stdout=w).returncode))' "$tmp/lost" 2>"$tmp/err" || rc=$?
  [ "$rc$(cat "$tmp/err")" = "$want" ]
  rc=0
  "$tmp/lost" </dev/null >&- 2>"$tmp/err" || rc=$?
  [ "$rc$(cat "$tmp/err")" = "$want" ]
done
echo "nobody reads the answer: limit, exit 3; a stop stays exit 1 and says its place"

# fuzz.py wants a compiler that writes ./out, prints reject with exit 2, and exits 3 for a limit
cat >"$tmp/as-seed" <<END
#!/bin/sh
err=\$("$tmp/G2" 2>&1 >out)
rc=\$?
[ \$rc = 0 ] && exec chmod +x out
[ "\$rc \$err" = "2 limit" ] && exit 3
echo "\$err"
exit \$rc
END
chmod +x "$tmp/as-seed"
python3 core/fuzz.py --compiler "$tmp/as-seed" --workers 3 --count "${1:-1000}"
python3 core/fuzz.py --compiler "$tmp/as-seed" --workers 3 --wide --count "${1:-1000}"
python3 core/fuzz.py --compiler "$tmp/as-seed" --workers 3 --shapes --count "${1:-1000}"
python3 tests/fuzz-data.py "$tmp/G2" --count 1500 </dev/null
python3 tests/fuzz-data.py "$tmp/G2" --form --seed 6 --count 1500 </dev/null
python3 tests/form.py --with "$tmp/G2"
python3 tests/fuzz-data.py "$tmp/G2" --ways --count 1000 </dev/null
