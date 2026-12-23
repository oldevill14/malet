#!/bin/sh
# Test the joining of files (ref.py --root): the program made from shop/, and the reports for wrong folders.
cd "$(dirname "$0")"
bad=0; n=0; tmp=$(mktemp -d)
join() { python3 ../ref.py --root "$1" "$2" > "$tmp/out" 2> "$tmp/err"; }
fail() { bad=$((bad+1)); echo "FAIL $*"; }
rejected() { # ROOT PATH WHAT WHERE WHY
  n=$((n+1)); join "$1" "$2"; rc=$?
  got=$(sed -n '2,4p' "$tmp/err"); want=$(printf 'what: %s\nwhere: %s\nwhy: %s' "$3" "$4" "$5")
  { [ $rc = 2 ] && [ ! -s "$tmp/out" ] && [ "$got" = "$want" ]; } || fail "$1 $2: exit $rc, $got"
}
n=$((n+1)); join shop app && cmp "$tmp/out" shop.expect || fail "shop app: the program is not shop.expect"
n=$((n+1)); [ "$(python3 ../ref.py "$tmp/out")" = "value 360" ] || fail "shop app: the program does not give 360"
rejected circle app unknown-file a/y:3:6 'a/x uses a/y uses a/x'
rejected circle self unknown-file self:1:6 'self uses self'
rejected missing app unknown-file app:2:6 'there is no file shop/price.mlt under the root folder'
rejected missing nothing unknown-file nothing:0:1 'there is no file nothing.mlt under the root folder'
rejected missing dots bad-name dots:1:6 '../missing/app is not a path'
rejected missing absolute bad-name absolute:1:6 '/etc/hosts is not a path'
rejected missing ../shop/app bad-name ../shop/app:0:1 '../shop/app is not a path'
rejected letters app unknown-file app:1:6 'there is no file shop/Price.mlt under the root folder'
rejected inside app bad-form app:2:1 'a file form in a file'
rejected inside indented bad-form indented:1:2 'a file form in a file'
rejected brackets app unbalanced-brackets b:2:1 'const K is not closed before the end of the file: 1 ) missing'
# links are made here, because not every system keeps them in a copy of the repository
mkdir "$tmp/root" "$tmp/root-outside"
printf '(export K)\n(const K 1)\n' > "$tmp/root-outside/b.mlt"
cp brackets/app.mlt "$tmp/root/app.mlt"
printf '(use d/b)\n(fn main () int (ensures true) b.K)\n' > "$tmp/root/folder.mlt"
ln -s ../root-outside/b.mlt "$tmp/root/b.mlt"; ln -s ../root-outside "$tmp/root/d"
rejected "$tmp/root" app unknown-file app:1:6 'b.mlt leads outside the root folder'
rejected "$tmp/root" folder unknown-file folder:1:6 'd/b.mlt leads outside the root folder'
mkdir "$tmp/root/real"; cp "$tmp/root-outside/b.mlt" "$tmp/root/real/b.mlt"; ln -s real "$tmp/root/e"
printf '(use e/b)\n(fn main () int (ensures true) b.K)\n' > "$tmp/root/within.mlt"
n=$((n+1)); join "$tmp/root" within || fail "a link that stays under the root is refused"
# pins: the folder pinned/ is right; each copy of it gets one fault
n=$((n+1)); join pinned app && [ "$(python3 ../ref.py "$tmp/out")" = "value 140" ] || fail "pinned app does not give 140"
n=$((n+1)); join pinned pins:app && cmp "$tmp/out" pinned/pins || fail "pinned pins:app: the lines are not those of pins"
n=$((n+1)); (cd pinned && sed 's/ .*//' pins; sed 's/.* //; s/$/.mlt/' pins | xargs shasum -a 256 | sed 's/ .*//') | sort | uniq -c | grep -qv ' 2 ' && fail "the lines of pins are not those of shasum"
pins() { rm -f "$tmp/p/pins"; mkdir -p "$tmp/p"; cp -R pinned/ "$tmp/p"; }
round=$(sed -n '1s/ .*//p' pinned/pins); vat=$(sed -n '2s/ .*//p' pinned/pins); form='this line is not HASH PATH and a line feed'
pins; sed 1d pinned/pins > "$tmp/p/pins"
rejected "$tmp/p" app pin-missing lib/money/vat:1:6 "pins has no line for lib/money/round, and lib/money/round.mlt has $round"
n=$((n+1)); join "$tmp/p" pins:app && cmp "$tmp/out" pinned/pins || fail "pins:app looks at the old pins"
pins; sed "2s/^$vat/$round/" pinned/pins > "$tmp/p/pins"
rejected "$tmp/p" app pin-differs pins:2:1 "lib/money/vat.mlt now has $vat"
pins; echo "$vat lib/other" >> "$tmp/p/pins"; echo "$vat zoo/none" >> "$tmp/p/pins"
n=$((n+1)); join "$tmp/p" app || fail "lines for files that are not joined are refused"
pins; sed -n '2p;1p' pinned/pins | sort -r -k2 > "$tmp/p/pins"
rejected "$tmp/p" app bad-pins pins:2:1 'lib/money/round is not after lib/money/vat'
pins; echo "$vat own" >> "$tmp/p/pins"; rejected "$tmp/p" app bad-pins pins:3:1 "$form"
pins; printf '%s zoo/a' "$vat" >> "$tmp/p/pins"; rejected "$tmp/p" app bad-pins pins:3:1 "$form"
pins; tr a-f A-F < pinned/pins > "$tmp/p/pins"; rejected "$tmp/p" app bad-pins pins:1:1 "$form"
pins; rm -f "$tmp/p/pins"; ln -s nowhere "$tmp/p/pins"; rejected "$tmp/p" app bad-pins pins:0:1 'pins is a link or cannot be read'
n=$((n+1)); join ../.. tools/join && cmp "$tmp/out" ../../tools/join-joined.mlt || fail "tools/join-joined.mlt is not tools/join.mlt joined: python3 core/ref.py --root . tools/join > tools/join-joined.mlt"
echo "$((n-bad))/$n joining tests pass"
[ $bad = 0 ]
