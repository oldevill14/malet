#!/bin/sh
# Input, size limits and output file of a seed: ./limits.sh seed04. A program that is too big must
# give exit 3 and no output file: never "reject", never a program with a wrong value.
seed="$(cd "$(dirname "$0")" && pwd)/$1"; tmp=$(mktemp -d) || exit 1; cd "$tmp" || exit 1
rep() { i=0; while [ $i -lt "$1" ]; do printf %s "$2"; i=$((i+1)); done; }
main() { printf '(fn main()int(ensures true)%s)' "$1"; }
is() { # is NAME WANT: compile standard input, run the result, compare
  rm -f out; got=$("$seed"); rc=$?
  if [ $rc = 0 ]; then got=$(./out); elif [ $rc = 3 ]; then got="exit 3"; [ -e out ] && got="exit 3 with a file"; fi
  if [ "$got" = "$2" ]; then echo "ok $1"; else echo "FAIL $1: want '$2', got '$got'"; : > fail; fi
}
names() { printf '%s\n' a b c d e f g h j k l m n o p q r s t u v w y z A B C D E F G H I J K L M N O P Q R S T U V W X Y Z; for a in a b c d e f; do for b in 0 1 2 3 4 5 6 7 8 9 A B; do echo "$a$b"; done; done; }
loop() { printf '(loop i 0 0(%s)(next%s))' "$(names | head -"$1" | sed 's/.*/(& x)/' | tr -d '\n')" "$(rep "$1" ' x')"; }
sum() { main "$(rep "$1" '(+ ')1$(rep "$1" ' 1)')"; }
sum 90 | is "code fits" "value 91"
sum 91 | is "code just too long" "exit 3"
sum 98 | is "code far too long" "exit 3"
sum 160 | is "code longest input" "exit 3"
main "(let x 7$(loop 118))" | is "120 names" "value 7"
main "(let x 7$(loop 119))" | is "121 names" "exit 3"
slots() { main "(let x 7(+(+$(loop 40)$(loop 40))$(loop "$1")))"; }   # result, x, and N + 2 values for each loop
slots 40 | is "128 values" "value 21"
slots 41 | is "129 values" "exit 3"
{ main 1; rep 994 ' '; } | is "1023 characters" "value 1"
{ main 1; rep 995 ' '; } | is "1024 characters" "exit 3"
{ printf '(fn f()int(ensures true)1)'; sleep 1; main '(f)'; } | is "input in two pieces" "value 1"
{ main 1; sleep 1; printf ' garbage'; } | is "bad second piece" "reject"
main 3 | "$seed"; chmod a-w out; main 99 | "$seed"
if [ "$(./out)" = "value 99" ]; then echo "ok read-only old out is replaced"; else echo "FAIL read-only old out"; : > fail; fi
rm -f out; mkdir out; main 1 | "$seed"
if [ $? = 3 ]; then echo "ok out cannot be created"; else echo "FAIL out cannot be created"; : > fail; fi
rmdir out; bad=0; [ -e fail ] && bad=1; rm -f fail; rmdir "$tmp"; exit $bad
