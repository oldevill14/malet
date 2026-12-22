#!/bin/sh
# The compiler compiles itself: G1 (run by ref.py) = G2 (run by G1) = G3 (run by G2), byte for byte.
# Then G2 takes the conformance cases (those with map must end as limit), the fuzz programs, and a program that never stops storing.
# Usage: tests/self.sh [FUZZ_COUNT]   Exit 1 at the first disagreement.
set -e
cd "$(dirname "$0")/.."
src=$PWD/compiler/compiler.mlt
tmp=$(mktemp -d)
echo "output in $tmp"
python3 core/ref.py --in "$src" "$src" >"$tmp/G1"
chmod +x "$tmp/G1"
"$tmp/G1" <"$src" >"$tmp/G2"
chmod +x "$tmp/G2"
"$tmp/G2" <"$src" >"$tmp/G3"
cmp "$tmp/G1" "$tmp/G2"
# the same file again, starting from the hand-written seed instead of ref.py
(cd seed && ./build.sh seed06) >"$tmp/seed.txt"
seed=$PWD/seed/seed06
(cd "$tmp" && "$seed" <"$src" && ./out <"$src" >S1)
cmp "$tmp/S1" "$tmp/G2"
cmp "$tmp/G2" "$tmp/G3"
codesign --verify "$tmp/G2"
echo "fixed point $(shasum -a 256 "$tmp/G2" | cut -c1-64)"
python3 tests/suite.py -v --with "$tmp/G2"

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
  case $p in *'/ 1 0'*) want=1 ;; esac
  echo "$p" | "$tmp/G2" >"$tmp/lost"
  chmod +x "$tmp/lost"
  rc=0
  python3 -c 'import os,sys,subprocess as s
r, w = os.pipe(); os.close(r)
sys.exit(abs(s.run(sys.argv[1], stdin=s.DEVNULL, stdout=w).returncode))' "$tmp/lost" 2>"$tmp/err" || rc=$?
  [ "$rc$(cat "$tmp/err")" = $want ]
  rc=0
  "$tmp/lost" </dev/null >&- 2>"$tmp/err" || rc=$?
  [ "$rc$(cat "$tmp/err")" = $want ]
done
echo "nobody reads the answer: limit, exit 3; a stop stays exit 1"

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
python3 tests/fuzz-data.py "$tmp/G2" --count 1500 </dev/null
