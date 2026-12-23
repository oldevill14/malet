#!/bin/sh
# Builds the compiler ./mc from the seed: program on stdin, executable on stdout, the reason of a reject on stderr.
# Usage: compiler/build.sh [FILE]   writes FILE, or mc at the root of the repository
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
{ echo '(file tools/explain)'
  echo '(export why)'
  sed '/^(fn main /,$d' "$here/tools/explain.mlt"
  echo '(file compiler/compiler)'
  echo '(use tools/explain)'
  sed 's/^(fn reason .*/(fn reason ((s seq)) seq (ensures true) (explain.why s))/' "$here/compiler/compiler.mlt"
} >whole.mlt
./second <whole.mlt >mc
chmod +x mc
mv mc "$to"
