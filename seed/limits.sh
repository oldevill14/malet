#!/bin/sh
# Input, size limits and output file of a seed: ./limits.sh seed04 (or seed05, seed06). A program that is too big must
# give exit 3 and no output file: never "reject", never a program with a wrong value.
seed="$(cd "$(dirname "$0")" && pwd)/$1"; tmp=$(mktemp -d) || exit 1; cd "$tmp" || exit 1
case $1 in # last sizes that fit: + in one expression, accumulators next to one let, in the third of three loops (the first two have $two), characters
  seed04) code=90 far=98 names=118 two=40 slots=40 chars=1023;;
  seed05) code=7258 far=7400 names=1020 two=340 slots=336 chars=65535 funcs=512;;
  seed06) code=20139 far=20700 names=1020 two=340 slots=336 chars=131071 funcs=768 op=/;;   # (+ 1 1) of the longest input would fit
  *) echo "no limits known for $1"; exit 1;;
esac
rep() { i=0; while [ $i -lt "$1" ]; do printf %s "$2"; i=$((i+1)); done; }
main() { printf '(fn main()int(ensures true)%s)' "$1"; }
is() { # is NAME WANT: compile standard input, run the result, compare
  rm -f out; got=$("$seed"); rc=$?
  if [ $rc = 0 ]; then got=$(./out); elif [ $rc = 3 ]; then got="exit 3"; [ -e out ] && got="exit 3 with a file"; fi
  if [ "$got" = "$2" ]; then echo "ok $1"; else echo "FAIL $1: want '$2', got '$got'"; : > fail; fi
}
names() { printf '%s\n' a b c d e f g h j k l m n o p q r s t u v w y z A B C D E F G H I J K L M N O P Q R S T U V W X Y Z; for a in a b c d e f; do for b in 0 1 2 3 4 5 6 7 8 9 A B; do echo "$a$b"; done; done; for a in a b c d e f g h j k; do for b in 0 1 2 3 4 5 6 7 8 9; do for c in 0 1 2 3 4 5 6 7 8 9; do echo "$a$b$c"; done; done; done; }
loop() { printf '(loop i 0 0(%s)(next%s))' "$(names | head -"$1" | sed 's/.*/(& x)/' | tr -d '\n')" "$(rep "$1" ' x')"; }
sum() { main "$(rep "$1" "(${op:=+} ")1$(rep "$1" ' 1)')"; }
[ "${op:=+}" = + ] && all=$((code+1)) || all=1
sum $code | is "code fits" "value $all"
sum $((code+1)) | is "code just too long" "exit 3"
sum $far | is "code far too long" "exit 3"
sum $(((chars-40)/6)) | is "code longest input" "exit 3"
rep $((chars/2)) '(+' | is "deepest nesting" "reject"
main "(let x 7$(loop $names))" | is "$((names+2)) names" "value 7"
main "(let x 7$(loop $((names+1))))" | is "$((names+3)) names" "exit 3"
slots() { main "(let x 7(+(+$(loop $two)$(loop $two))$(loop "$1")))"; }   # result, x, and N + 2 values for each loop
slots $slots | is "$((2*two+slots+8)) values" "value 21"
slots $((slots+1)) | is "$((2*two+slots+9)) values" "exit 3"
params() { printf '(fn ff(%s)int(ensures true)(- a %s))' "$(names | head -"$1" | sed 's/.*/(& int)/' | tr -d '\n')" "$(names | sed -n "$1p")"; main "(ff 9$(rep $(($1-1)) ' 2'))"; }
params 64 | is "64 parameters" "value 7"
params 65 | is "65 parameters" "exit 3"
{ main 1; rep $((chars-29)) ' '; } | is "$chars characters" "value 1"
{ main 1; rep $((chars-28)) ' '; } | is "$((chars+1)) characters" "exit 3"
{ printf '(fn f()int(ensures true)1)'; sleep 1; main '(f)'; } | is "input in two pieces" "value 1"
{ main 1; sleep 1; printf ' garbage'; } | is "bad second piece" "reject"
main 3 | "$seed"; chmod a-w out; main 99 | "$seed"
if [ "$(./out)" = "value 99" ]; then echo "ok read-only old out is replaced"; else echo "FAIL read-only old out"; : > fail; fi
rm -f out; mkdir out; main 1 | "$seed"
if [ $? = 3 ]; then echo "ok out cannot be created"; else echo "FAIL out cannot be created"; : > fail; fi
rmdir out
if [ $1 != seed04 ]; then   # seed04 has room for 39 functions in its longest input, and does not check its writes
  chain() { printf '(fn f1()int(ensures true)1)'; i=2; while [ $i -lt "$1" ]; do printf '(fn f%s()int(ensures true)(+ 1(f%s)))' $i $((i-1)); i=$((i+1)); done; main "(f$(($1-1)))"; }
  chain $funcs | is "$funcs functions, each calling the one before" "value $((funcs-1))"
  chain $((funcs+1)) | is "$((funcs+1)) functions" "exit 3"
  main 1 > in; (trap '' XFSZ; ulimit -f 100; "$seed" < in)
  if [ $? = 3 ] && [ ! -e out ]; then echo "ok out cannot be written in full"; else echo "FAIL out cannot be written in full"; : > fail; fi
  rm -f in out
fi
if [ $1 = seed06 ]; then
  text() { main "(len \"$(rep "$1" x)\")"; }
  text 1000 | is "text" "value 1000"
  text 131000 | is "text too long for the output code" "exit 3"
  fails() { # fails NAME: ./out must have said "limit" on the error channel (in e) with exit 3 (in rc)
    if [ "$(cat rc e)" = "3
limit" ]; then echo "ok $1"; else echo "FAIL $1: $(cat rc e)"; : > fail; fi; }
  main '(let s (loop i 1 1000000 ((s "")) (next (push s i))) (loop i 1 1000 ((n 0)) (next (+ n (len (push s i))))))' | "$seed"
  ./out > o 2> e; echo $? > rc; fails "storage exhausted"
  printf '(fn main((x raw))seq(ensures true)(check y x true y ""))' | "$seed"
  ./out < . > o 2> e; echo $? > rc; fails "input cannot be read"
  { sleep 1; ./out < "$seed" 2> e; echo $? > rc; } | exec true; fails "nobody reads the output"
  printf '(fn main((x raw))seq(ensures false)"")' | "$seed"
  { sleep 1; ./out < /dev/null 2>&1 > /dev/null; echo $? > rc; } | exec true
  if [ "$(cat rc)" = 1 ]; then echo "ok nobody reads the stop message"; else echo "FAIL nobody reads the stop message: $(cat rc)"; : > fail; fi
  for p in 'int(ensures true)7' 'bool(ensures true)true' 'bool(ensures true)false'; do   # the result cannot be written: "limit", never exit 0 or a signal
    echo "(fn main()$p)" | "$seed"
    ./out 2> e >&-; echo $? > rc; fails "output closed: main()$p"
    { sleep 1; ./out 2> e; echo $? > rc; } | exec true; fails "nobody reads: main()$p"
  done
  main '(/ 1 0)' | "$seed"   # a stop stays a stop when its line cannot be written
  ./out 2> e >&-; echo $? > rc
  if [ "$(cat rc e)" = 1 ]; then echo "ok stop with output closed"; else echo "FAIL stop with output closed: $(cat rc e)"; : > fail; fi
  { sleep 1; ./out 2> e; echo $? > rc; } | exec true
  if [ "$(cat rc e)" = 1 ]; then echo "ok nobody reads the stop line"; else echo "FAIL nobody reads the stop line: $(cat rc e)"; : > fail; fi
  rm -f o e rc out
fi
bad=0; [ -e fail ] && bad=1; rm -f fail; rmdir "$tmp"; exit $bad
