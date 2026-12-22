#!/bin/sh
# Run a seed against the conformance suite: ./conform.sh seed04 [-v]
# For each case: the seed reads the .mlt file; if it wrote "out", run it; the printed line
# must equal the line in expect.txt. Prints agreement per kind (v- value, s- stop, r- reject).
cd "$(dirname "$0")"
seed="$PWD/$1"; dir=../core/conformance; tmp=$(mktemp -d); cd "$tmp"
ok_v=0; ok_s=0; ok_r=0; n_v=0; n_s=0; n_r=0
while read -r name want; do
  [ -n "$name" ] || continue
  k=${name%%-*}; eval "n_$k=\$((n_$k+1))"
  rm -f out
  got=$("$seed" < "$OLDPWD/$dir/$name"); rc=$?
  [ $rc = 0 ] && { if codesign --verify out 2>/dev/null; then got=$(./out); else got="bad output file"; fi; }
  [ $rc -gt 2 ] && got="seed exit $rc"
  if [ "$got" = "$want" ]; then eval "ok_$k=\$((ok_$k+1))"; elif [ "${2:-}" = -v ]; then echo "FAIL $name: want '$want', got '$got'"; fi
done < "$OLDPWD/$dir/expect.txt"
rm -f out; rmdir "$tmp"
echo "value $ok_v/$n_v  stop $ok_s/$n_s  reject $ok_r/$n_r  total $((ok_v+ok_s+ok_r))/$((n_v+n_s+n_r))"
