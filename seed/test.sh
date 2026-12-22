#!/bin/sh
# Checks for the seeds. Each program a seed writes must be validly signed and return the expected value.
cd "$(dirname "$0")"
fail=0
check() { # check SEED INPUT EXPECTED
  rm -f out
  printf '%s\n' "$2" | "./$1"
  codesign --verify out 2>/dev/null || { echo "FAIL $1 '$2': signature"; fail=1; return; }
  ./out; got=$?
  [ "$got" = "$3" ] && echo "ok $1 '$2' = $3" || { echo "FAIL $1 '$2': got $got, want $3"; fail=1; }
}
for n in 0 7 42 200 255; do check seed02 "$n" "$n"; done
echo 42 | ./seed02 && cmp -s out seed01 && echo "ok seed02: output for 42 is byte-for-byte seed01" || { echo "FAIL seed02: differs from seed01"; fail=1; }
# seed03: expected value = the expression worked out by the shell, kept to 0..255 like an exit value
for e in '2 + 5 * 8' '7' '1+2+3' '10 - 3' '2*3*4' '2*3 + 4*5 - 6' '  100 -  1*1  ' '3 - 5' '200 + 100' '16*16' '12*12 - 100*1 + 0*9'; do
  check seed03 "$e" "$(( ($e) & 255 ))"
done
rm -f out
exit $fail
