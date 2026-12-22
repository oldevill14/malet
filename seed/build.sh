#!/bin/sh
# Turn a hand-written NAME.hex into the program NAME, fill in the hashes of pages 0 and 1
# in its signature (lines 00004073/00004083 and 00004093/000040a3 of NAME.hex) and check
# the signature. A seed whose page 1 is empty gets the all-zero-page hash there.
# Usage: ./build.sh seed03
set -eu
name="$1"
cd "$(dirname "$0")"
make() { sed -e 's/#.*$//' -e '/^[[:space:]]*$/d' -e 's/[[:space:]]*$//' "$name.hex" | xxd -r - "$name.new"; mv "$name.new" "$name"; chmod +x "$name"; }
fill() { # fill PAGE LINE1 LINE2
  h=$(dd if="$name" bs=4096 skip="$1" count=1 2>/dev/null | shasum -a 256 | cut -d' ' -f1)
  a=$(echo "$h" | cut -c1-32 | sed 's/../& /g;s/ $//'); b=$(echo "$h" | cut -c33-64 | sed 's/../& /g;s/ $//')
  sed -i '' -e "s/^$2: .*/$2: $a/" -e "s/^$3: .*/$3: $b/" "$name.hex"
}
make
fill 0 00004073 00004083
fill 1 00004093 000040a3
make
codesign --verify "$name" && echo "$name: built, signature valid"
