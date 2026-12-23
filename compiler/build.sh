#!/bin/sh
# Builds the compiler ./mc from the seed: program on stdin, executable on stdout, the reason of a reject on stderr.
# Beside it ./mt: program on stdin, on stdout an executable that runs the tests of the program as core/ref.py --test does.
# Usage: compiler/build.sh [FILE]   writes FILE, or mc at the root of the repository, and mt in the same folder
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
to=${1:-$here/mc}
case $to in /*) ;; *) to=$PWD/$to ;; esac
work=$(mktemp -d)
trap 'mv "$work" "${TMPDIR:-/tmp}/old-$(basename "$work")"' EXIT
(cd "$here/seed" && ./build.sh seed06)
cd "$work"
"$here/seed/seed06" <"$here/compiler/boot.mlt"          # the seed writes ./out
chmod +x out
./out <"$here/compiler/compiler.mlt" >first
chmod +x first
./first <"$here/compiler/compiler.mlt" >second            # first would need more than 4 GB for the whole
chmod +x second
# joined MORE: the compiler with the reasons in it, and with the fakes of the tests in it when MORE is not empty
joined() {
  echo '(file tools/explain)'
  echo '(export why)'
  sed '/^(fn main /,$d' "$here/tools/explain.mlt"
  if [ "$1" ]; then echo '(file compiler/fakes)'; cat "$here/compiler/fakes.mlt"; fi
  echo '(file compiler/compiler)'
  echo '(use tools/explain)'
  if [ "$1" ]; then echo '(use compiler/fakes)'; fi
  sed "s/^(fn reason .*/(fn reason ((s seq)) seq (ensures true) (explain.why s))/${1:+
    s/^(fn fakes .*/(fn fakes ((runner bool)) seq (ensures true) (fakes.text runner))/}" "$here/compiler/compiler.mlt"
}
joined '' >whole.mlt
./second <whole.mlt >mc
joined tests >tests.mlt
./second <tests.mlt >mt
chmod +x mc mt
mv mc "$to"
mv mt "$(dirname "$to")/mt"
