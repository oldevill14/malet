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
echo "$((n-bad))/$n joining tests pass"
[ $bad = 0 ]
