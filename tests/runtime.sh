#!/bin/sh
# The words of the run-time in compiler/compiler.mlt are what compiler/assemble.mlt makes of compiler/runtime.asm.
# The assembler is compiled by the hand-written seed and compiler/boot.mlt: no word it writes was needed to make it.
# Usage: tests/runtime.sh [write]   write: first put the new words into compiler.mlt.   Exit 1 at a difference.
set -e
cd "$(dirname "$0")/.."
src=compiler/compiler.mlt
tmp=$(mktemp -d)
(cd seed && ./build.sh seed06) >"$tmp/seed.txt"
seed=$PWD/seed/seed06
boot=$PWD/compiler/boot.mlt
(cd "$tmp" && "$seed" <"$boot")
"$tmp/out" <compiler/assemble.mlt >"$tmp/assemble"
chmod +x "$tmp/assemble"
"$tmp/assemble" <compiler/runtime.asm >"$tmp/words"

# compiler.mlt with these words between its two notes
[ "$(grep -c '^(note "From here to the next note: written by assemble.mlt' $src)" = 1 ]
[ "$(grep -c '^(note "Up to here.")' $src)" = 1 ]
sed '/^(note "From here to the next note: written by assemble.mlt/q' $src >"$tmp/new"
cat "$tmp/words" >>"$tmp/new"
sed -n '/^(note "Up to here.")/,$p' $src >>"$tmp/new"
if [ "$1" = write ]; then cat "$tmp/new" >$src; fi
cmp "$tmp/new" $src

# the places of the routines: the assembler has checked the numbers in runtime.asm, compiler.mlt must have the same
awk '$1 == "place" { print "(fn " $2 " () int (ensures true) " $4 ")" }
  $1 == "-place" { plain[$2] = $4 }
  $1 == "+place" { print "(fn " $2 " () int (ensures true) " ($2 in plain ? "(if (checking) " $4 " " plain[$2] ")" : $4) ")" }' \
  compiler/runtime.asm >"$tmp/places"
[ "$(grep -c '^(fn [A-Z_]*_CODE ()' $src)" = "$(grep -c . "$tmp/places")" ]
while read -r line; do
  grep -qxF "$line" $src || { echo "compiler.mlt needs: $line"; exit 1; }
done <"$tmp/places"
echo "runtime.asm gives the words of compiler.mlt"

python3 core/ref.py --in compiler/runtime.asm compiler/assemble.mlt | cmp - "$tmp/words"
python3 tests/runtime-words.py "$tmp/assemble"
