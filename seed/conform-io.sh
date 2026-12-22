#!/bin/sh
# Run a seed against ../core/conformance-io: ./conform-io.sh seed06 [-v]
# For each case: outcome, every byte on both channels and the exit code must be as in ../docs/03-core-spec.md section 1.
# A main without input prints "value N" or "stop" on standard output; a data main says "stop" on the error channel.
cd "$(dirname "$0")"
seed="$PWD/$1"; dir="$PWD/../core/conformance-io"; tmp=$(mktemp -d) || exit 1; cd "$tmp" || exit 1; : > empty; good=0; n=0
while read -r name want; do
  [ -n "$name" ] || continue
  n=$((n+1)); c="$dir/${name%.mlt}"; in=empty; [ -e "$c.in" ] && in="$c.in"
  rm -f out o e; "$seed" < "$dir/$name" > o 2> e; rc=$?
  if [ $rc = 0 ]; then codesign --verify out 2>/dev/null || echo "FAIL $name: signature"; ./out < "$in" > o 2> e; rc=$?; fi
  case $want in
    output) cmp -s o "$c.out" && [ ! -s e ] && [ $rc = 0 ];;
    refuse) cmp -s e "$c.out" && [ ! -s o ] && [ $rc = 2 ];;
    reject) printf 'reject\n' | cmp -s - o && [ ! -s e ] && [ $rc = 2 ] && [ ! -e out ];;
    stop) if grep -Eq '\(fn main *\( *\)' "$dir/$name"; then a=o; b=e; else a=e; b=o; fi
          printf 'stop\n' | cmp -s - $a && [ ! -s $b ] && [ $rc = 1 ];;
    *) printf '%s\n' "$want" | cmp -s - o && [ ! -s e ] && [ $rc = 0 ];;
  esac && good=$((good+1)) || { [ "${2:-}" = -v ] && echo "FAIL $name: want $want, exit $rc: $(head -c 60 o | tr -d '\000')$(head -c 60 e | tr -d '\000')"; }
done < "$dir/expect.txt"
rm -f out o e empty; rmdir "$tmp"
echo "conformance-io $good/$n"; [ $good = $n ]
