#!/bin/sh
# Builds the compiler ./mc from the seed: program on stdin, executable on stdout, the reason of a reject on stderr.
# Beside it ./mt: program on stdin, on stdout an executable that runs the tests of the program as core/ref.py --test does.
# And ./mw: program on stdin, on stdout an .exe for Windows on x86-64; par and a main with capabilities are a limit.
# Usage: compiler/build.sh [FILE [x86-here]]   writes FILE, or mc at the root of the repository, and mt and mw in the same folder;
# with x86-here also a file of that name, for tests/suite.py --x86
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
# joined MORE: the compiler with the reasons in it; MORE is empty, or fakes for the fakes of the tests, or x86 for the files of Windows,
# or x86-here for the same code in a file that runs here, only to test it
joined() {
  echo '(file tools/explain)'
  echo '(export why)'
  sed '/^(fn main /,$d' "$here/tools/explain.mlt"
  more=${1%-here}
  if [ "$more" ]; then echo "(file compiler/$more)"; cat "$here/compiler/$more.mlt"; fi
  echo '(file compiler/compiler)'
  echo '(use tools/explain)'
  if [ "$more" ]; then echo "(use compiler/$more)"; fi
  case $1 in
    fakes) line='s/^(fn fakes .*/(fn fakes ((runner bool)) seq (ensures true) (fakes.text runner))/' ;;
    x86 | x86-here)
      windows=true; [ "$1" = x86 ] || windows=false
      line="s/^(fn made_file .*/(fn made_file ((code seq)) seq (ensures true) (x86.made code (STOP_CODE) (STOP_INSIDE_CODE) $windows))/
        s/^(fn limit_told .*/(fn limit_told () seq (ensures true) (x86.told))/" ;;
    *) line= ;;
  esac
  sed -e 's/^(fn reason .*/(fn reason ((s seq)) seq (ensures true) (explain.why s))/' -e "$line" "$here/compiler/compiler.mlt"
}
folder=$(dirname "$to")
for made in mc: mt:fakes mw:x86 ${2:+$2:$2}; do
  joined "${made#*:}" >whole.mlt
  ./second <whole.mlt >made
  chmod +x made
  if [ "$made" = mc: ]; then mv made "$to"; else mv made "$folder/${made%%:*}"; fi
done
