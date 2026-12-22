# Malet core: the whole manual

A program is a list of function definitions. Everything is written as `(word part part ...)`. There are no comments. The program starts at the function `main`, which takes no parameters.

Names are letters, digits and `_`, not starting with a digit. These words are reserved and cannot be used as names: `fn requires ensures let loop next if and or not true false result int bool`.

A name for a value (a parameter, or a name made by `let` or `loop`) may not be the name of the function it is in or of any earlier function, and may not be a name that is already visible at that place.

## Types

`int` is a 64-bit signed integer. A result outside that range stops the program. `bool` is `true` or `false`. Nothing converts between them.

## Functions

```
(fn NAME ((PARAM TYPE) ...) RETURN_TYPE
  (requires EXPR)
  (ensures EXPR)
  BODY)
```

- `requires`: zero or more, all before the first `ensures`. Each must be true when the function is called, or the program stops.
- `ensures`: one or more. Each must be true when the function returns, or the program stops. Inside it the name `result` is the returned value; `result` is known nowhere else.
- `BODY`: exactly one expression, the last part. Its value is returned and must have the declared type.
- A function with no parameters is written `(fn NAME () TYPE ...)`.
- A function can call only functions defined earlier in the file. It cannot call itself.

## Expressions

| Form | Meaning |
|---|---|
| `42` `-7` `true` `false` | literals |
| `NAME` | a parameter, or a name made by `let` or `loop` |
| `(+ a b)` `(- a b)` `(* a b)` `(/ a b)` `(% a b)` | exactly two ints. `/` drops the fraction (toward zero). `%` is the remainder and has the sign of `a`. Dividing by zero stops the program |
| `(= a b)` `(!= a b)` | two ints or two bools, gives a bool |
| `(< a b)` `(<= a b)` `(> a b)` `(>= a b)` | two ints, gives a bool |
| `(and a b)` `(or a b)` `(not a)` | bools. `and` and `or` look at `b` only when needed |
| `(if COND THEN ELSE)` | both branches are required and have the same type. Only the chosen one is evaluated |
| `(let NAME EXPR BODY)` | `NAME` holds the value of `EXPR` inside `BODY` only |
| `(NAME arg ...)` | call a function, one argument per parameter |
| `(loop VAR LO HI ((ACC INIT) ...) STEP)` | see below |

## Loop

`(loop VAR LO HI ((ACC INIT) ...) STEP)`

- `VAR` takes the values `LO`, `LO+1`, ... up to and including `HI`. If `HI` is less than `LO` there are no rounds. `LO`, `HI` and every `INIT` are evaluated once, before the first round, and can use only names visible outside the loop.
- Each accumulator `ACC` starts at its `INIT`. There is at least one.
- `STEP` runs once per round. It must be `(next E1 E2 ...)` with one expression per accumulator, in order, each of that accumulator's type. All of them are worked out from the old values, then become the new values. `(next ...)` may sit inside one or more `(let NAME EXPR STEP)` forms, and nowhere else.
- There is no way to leave a loop early. To stop changing, give the same values again.
- The value of the whole loop is the final value of the first accumulator.

## Example

```
(fn sum_to ((n int)) int
  (requires (>= n 0))
  (ensures (= result (/ (* n (+ n 1)) 2)))
  (loop i 1 n ((acc 0))
    (next (+ acc i))))
(fn main () int (ensures true) (sum_to 100))
```

## What the tool prints

Running a program prints `value N` (or `value true` / `value false`) for the value of `main`. It prints `reject` when the program breaks a rule and was not run, and `stop` when it ran and had to stop.

# Tasks

## t01

What the program is meant to do: clamp(x, lo, hi) keeps x inside lo..hi. score(hits, misses, bonus) is 10 per hit minus 3 per miss, plus 25 when bonus is true, kept inside 0..1000. Run as written below, `main` is meant to print `value 133`.

The program:

```
(fn clamp ((x int) (lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (and (>= result lo) (<= result hi)))
  (if (< x lo) lo (if (> x hi) hi x)))
(fn score ((hits int) (misses int) (bonus bool)) int
  (requires (>= hits 0))
  (requires (>= misses 0))
  (ensures (>= result 0))
  (let base (- (* hits 10) (* misses 3))
    (let extra (if bonus 25 0)
      (clamp (+ base bonus) 0 1000))))
(fn main () int (ensures true) (+ (score 12 4 true) (score 3 20 false)))
```

What the tool printed:

```
reject
what: wrong-type
where: 11:22 score body
why: bonus is bool
want: int for +
fix: the text at 11:22
```

## t02

What the program is meant to do: total adds three numbers. mean3 is their whole-number average. spread(a, b, c) is the average of the squared distances from mean3 (whole-number division by 3). Run as written below, `main` is meant to print `value 8`.

The program:

```
(fn total ((a int) (b int) (c int)) int
  (ensures (= result (+ a (+ b c))))
  (+ a (+ b c)))
(fn mean3 ((a int) (b int) (c int)) int
  (ensures true)
  (/ (total a b c) 3))
(fn spread ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (and (>= b 0) (>= c 0))))
  (ensures (>= result 0))
  (let m (mean3 a b c)
    (let total (+ (* (- a m) (- a m)) (+ (* (- b m) (- b m)) (* (- c m) (- c m))))
      (/ total 3))))
(fn main () int (ensures true) (spread 2 4 9))
```

What the tool printed:

```
reject
what: name-in-use
where: 11:10 spread body
why: total is the name of this function or an earlier one
want: a name that no visible value and no earlier function has
fix: rename total at 11:10 and every use of it
```

## t03

What the program is meant to do: tri(n) is 1 + 2 + ... + n. count_tri_below(limit) counts the k from 1 to limit whose tri(k) is smaller than limit. Run as written below, `main` is meant to print `value 7`.

The program:

```
(fn tri ((n int)) int
  (requires (>= n 0))
  (ensures (= result (/ (* n (+ n 1)) 2)))
  (loop i 1 n ((acc 0)) (next (+ acc i))))
(fn count_tri_below ((limit int)) int
  (requires (>= limit 0))
  (ensures (>= result 0))
  (loop k 1 limit ((count 0) (last count))
    (let t (tri k)
      (next (if (< t limit) (+ count 1) count) t))))
(fn main () int (ensures true) (count_tri_below 30))
```

What the tool printed:

```
reject
what: unknown-name
where: 8:36 count_tri_below body
why: count belongs to this loop; an INIT is worked out before the loop starts
want: only names visible outside the loop
fix: the text at 8:36
```

## t04

What the program is meant to do: fib(n) is the n-th Fibonacci number (fib(0) = 0, fib(1) = 1). fib_sum_even(n) adds the even ones among fib(1) .. fib(n). Run as written below, `main` is meant to print `value 44`.

The program:

```
(fn fib ((n int)) int
  (requires (>= n 0))
  (requires (<= n 90))
  (ensures (>= result 0))
  (loop i 1 n ((a 0) (b 1)) (next b (+ a b))))
(fn fib_sum_even ((n int)) int
  (requires (>= n 0))
  (requires (<= n 90))
  (ensures (>= result 0))
  (loop i 1 n ((sum 0) (a 0) (b 1))
    (let c (+ a b)
      (next (if (= (% b 2) 0) (+ sum b) sum) c))))
(fn main () int (ensures true) (fib_sum_even 10))
```

What the tool printed:

```
reject
what: wrong-count
where: 12:7 fib_sum_even body
why: next has 2 values
want: 3 values, one per accumulator, in order
fix: the text at 12:7
```

## t05

What the program is meant to do: is_leap(y) tells whether year y is a leap year. days_in_month(y, m) is the number of days of month m in year y. day_of_year(y, m, d) is the position of that date in its year (1 January is 1). Run as written below, `main` is meant to print `value 61`.

The program:

```
(fn is_leap ((y int)) bool
  (requires (> y 0))
  (ensures true)
  (or (and (= (% y 4) 0) (!= (% y 100) 0)) (= (% y 400) 0)))
(fn day_of_year ((y int) (m int) (d int)) int
  (requires (> y 0))
  (requires (and (>= m 1) (<= m 12)))
  (requires (and (>= d 1) (<= d 31)))
  (ensures (>= result 1))
  (+ d (loop k 1 (- m 1) ((acc 0)) (next (+ acc (days_in_month y k))))))
(fn days_in_month ((y int) (m int)) int
  (requires (> y 0))
  (requires (and (>= m 1) (<= m 12)))
  (ensures (and (>= result 28) (<= result 31)))
  (if (= m 2)
    (if (is_leap y) 29 28)
    (if (or (= m 4) (or (= m 6) (or (= m 9) (= m 11)))) 30 31)))
(fn main () int (ensures true) (day_of_year 2024 3 1))
```

What the tool printed:

```
reject
what: unknown-function
where: 10:50 day_of_year body
why: days_in_month is this function or is declared later; only earlier functions can be called
want: a function declared earlier in the file
fix: the text at 10:50
```

## t06

What the program is meant to do: isqrt(n) is the largest r with r * r <= n, for n from 0 to 1000000. is_square(n) tells whether n is a perfect square. count_squares(lo, hi) counts the perfect squares from lo to hi. Run as written below, `main` is meant to print `value 4`.

The program:

```
(fn isqrt ((n int)) int
  (requires (>= n 0))
  (ensures (<= (* result result) n))
  (requires (<= n 1000000))
  (loop i 1 1000 ((r 0)) (next (if (<= (* i i) n) i r))))
(fn is_square ((n int)) bool
  (requires (>= n 0))
  (requires (<= n 1000000))
  (ensures true)
  (let r (isqrt n) (= (* r r) n)))
(fn count_squares ((lo int) (hi int)) int
  (requires (>= lo 0))
  (requires (<= hi 1000000))
  (ensures (>= result 0))
  (loop k lo hi ((c 0)) (next (if (is_square k) (+ c 1) c))))
(fn main () int (ensures true) (count_squares 10 50))
```

What the tool printed:

```
reject
what: requires-after-ensures
where: 4:3 isqrt ensures 1
why: a requires after an ensures
want: every requires before the first ensures
fix: move the requires at 4:3 before the first ensures
```

## t07

What the program is meant to do: max2 and min2 pick the larger and the smaller of two numbers. clamp(x, lo, hi) keeps x inside lo..hi. range3 is largest minus smallest of three numbers. normalize(x, a, b, c) places x on a 0..100 scale where the smallest of a, b, c is 0 and the largest is 100, kept inside 0..100; it is 0 when a, b, c are all equal. Run as written below, `main` is meant to print `value 62`.

The program:

```
(fn max2 ((a int) (b int)) int
  (ensures (and (>= result a) (>= result b)))
  (if (> a b) a b))
(fn min2 ((a int) (b int)) int
  (ensures (and (<= result a) (<= result b)))
  (if (< a b) a b))
(fn clamp ((x int) (lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (and (>= result lo) (<= result hi)))
  (max2 lo (min2 x hi)))
(fn range3 ((a int) (b int) (c int)) int
  (ensures (>= result 0))
  (- (max2 a (max2 b c)) (min2 a (min2 b c))))
(fn normalize ((x int) (a int) (b int) (c int)) int
  (ensures (and (>= result 0) (<= result 100)))
  (let lo (min2 a (min2 b c))
    (let r (range3 a b c)
      (if (= r 0) 0 (clamp (/ (* (- x lo) 100) r) 100)))))
(fn main () int (ensures true) (normalize 7 2 10 4))
```

What the tool printed:

```
reject
what: wrong-count
where: 18:21 normalize body
why: clamp is called with 2 values
want: 3 values, one per parameter of clamp
fix: the text at 18:21
```

## t08

What the program is meant to do: mul_mod(a, b, m) is a * b modulo m for 0 <= a, b < m <= 1000000. pow_mod(base, e, m) is base to the power e, modulo m, for any e from 0 up; e can be in the hundreds. Run as written below, `main` is meant to print `value 893880`.

The program:

```
(fn mul_mod ((a int) (b int) (m int)) int
  (requires (> m 0))
  (requires (<= m 1000000))
  (requires (and (>= a 0) (< a m)))
  (requires (and (>= b 0) (< b m)))
  (ensures (and (>= result 0) (< result m)))
  (% (* a b) m))
(fn pow_mod ((base int) (e int) (m int)) int
  (requires (> m 1))
  (requires (<= m 1000000))
  (requires (>= e 0))
  (requires (>= base 0))
  (ensures (and (>= result 0) (< result m)))
  (% (loop i 1 e ((acc 1)) (next (* acc base))) m))
(fn main () int (ensures true) (pow_mod 7 200 999983))
```

What the tool printed:

```
stop
what: overflow
where: 14:34 pow_mod body, called from 15:32 main
why: (* 3909821048582988049 7) = 27368747340080916343; acc = 3909821048582988049, base = 7
want: a result from -9223372036854775808 to 9223372036854775807
fix: the expression at 14:34, or a requires of pow_mod that keeps such values out
```

## t09

What the program is meant to do: sum_range(lo, hi) adds the whole numbers from lo to hi. sum_odd_squares(n) adds the squares of the first n odd numbers: 1*1 + 3*3 + 5*5 + ... Run as written below, `main` is meant to print `value 207`.

The program:

```
(fn sum_range ((lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (= result (/ (* (+ lo hi) (+ (- hi lo) 1)) 2)))
  (loop i lo hi ((acc 0)) (next (+ acc i))))
(fn sum_odd_squares ((n int)) int
  (requires (>= n 1))
  (requires (<= n 1000))
  (ensures (= result (/ (* n (- (* 4 (* n n)) 1)) 3)))
  (loop k 1 n ((acc 0))
    (let odd (+ (* 2 k) 1)
      (next (+ acc (* odd odd))))))
(fn main () int (ensures true) (+ (sum_range 3 9) (sum_odd_squares 5)))
```

What the tool printed:

```
stop
what: ensures-false
where: 8:12 sum_odd_squares ensures 1, called from 12:51 main
why: n = 5, result = 285
want: (= result (/ (* n (- (* 4 (* n n)) 1)) 3))
fix: the body of sum_odd_squares at 9:3, or ensures 1 of sum_odd_squares
```

## t10

What the program is meant to do: pct(part, whole) is part as a whole-number percentage of whole. grade(p) turns a percentage into 4 (80 and up), 3 (65 and up), 2 (50 and up) or 1. class_grade(passed, enrolled, late) grades the share of enrolled students who passed and were not late. Run as written below, `main` is meant to print `value 4`.

The program:

```
(fn pct ((part int) (whole int)) int
  (requires (> whole 0))
  (requires (and (>= part 0) (<= part whole)))
  (ensures (and (>= result 0) (<= result 100)))
  (/ (* part 100) whole))
(fn grade ((p int)) int
  (requires (and (>= p 0) (<= p 100)))
  (ensures (and (>= result 1) (<= result 4)))
  (if (>= p 80) 4 (if (>= p 65) 3 (if (>= p 50) 2 1))))
(fn class_grade ((passed int) (enrolled int) (late int)) int
  (requires (> enrolled 0))
  (requires (and (>= passed 0) (<= passed enrolled)))
  (requires (and (>= late 0) (<= late passed)))
  (ensures (and (>= result 1) (<= result 4)))
  (grade (pct enrolled (- passed late))))
(fn main () int (ensures true) (class_grade 27 30 3))
```

What the tool printed:

```
stop
what: requires-false
where: 3:13 pct requires 2, called from 15:10 class_grade, called from 16:32 main
why: part = 30, whole = 24
want: (and (>= part 0) (<= part whole))
fix: the call at 15:10, or requires 2 of pct
```

## t11

What the program is meant to do: digits(n) is how many decimal digits n has; digits(0) is 1. digit_sum(n) adds the digits of n. avg_digit_x100(n) is 100 times the average digit of n, as a whole number. Run as written below, `main` is meant to print `value 525`.

The program:

```
(fn digits ((n int)) int
  (requires (>= n 0))
  (ensures (>= result 0))
  (loop i 1 19 ((count 0) (rest n))
    (next (if (> rest 0) (+ count 1) count) (/ rest 10))))
(fn digit_sum ((n int)) int
  (requires (>= n 0))
  (ensures (>= result 0))
  (loop i 1 19 ((sum 0) (rest n))
    (next (+ sum (% rest 10)) (/ rest 10))))
(fn avg_digit_x100 ((n int)) int
  (requires (>= n 0))
  (ensures (and (>= result 0) (<= result 900)))
  (/ (* (digit_sum n) 100) (digits n)))
(fn main () int (ensures true) (+ (avg_digit_x100 9075) (avg_digit_x100 0)))
```

What the tool printed:

```
stop
what: divide-by-zero
where: 14:3 avg_digit_x100 body, called from 15:57 main
why: (/ 0 0); n = 0
want: a divisor that is not 0
fix: the expression at 14:3, or a requires of avg_digit_x100 that keeps such values out
```

## t12

What the program is meant to do: collatz_next(n) is n / 2 when n is even and 3 * n + 1 when n is odd. collatz_steps(start) counts how many times collatz_next must be applied to reach 1, for start from 1 to 1000 (never more than 200 times). Run as written below, `main` is meant to print `value 111`.

The program:

```
(fn collatz_next ((n int)) int
  (requires (>= n 1))
  (ensures (>= result 1))
  (if (= (% n 2) 0) (/ n 2) (+ (* 3 n) 1)))
(fn collatz_steps ((start int)) int
  (requires (>= start 1))
  (requires (<= start 1000))
  (ensures (>= result 0))
  (loop i 1 200 ((steps 0) (cur start))
    (let next (collatz_next cur)
      (next (if (= cur 1) steps (+ steps 1)) (if (= cur 1) 1 next)))))
(fn main () int (ensures true) (collatz_steps 27))
```

What the tool printed:

```
reject
what: bad-name
where: 10:10 collatz_steps body
why: next is a reserved word
want: a name of letters, digits and _, not starting with a digit, not a reserved word
fix: rename next at 10:10 and every use of it
```

## t13

What the program is meant to do: gcd and lcm are the greatest common divisor and the least common multiple of two positive numbers. reduce_sum(n1, d1, n2, d2) adds the fractions n1/d1 and n2/d2, reduces the sum to lowest terms p/q, and gives p * 1000 + q. Run as written below, `main` is meant to print `value 1002`.

The program:

```
(fn gcd ((a int) (b int)) int
  (requires (and (> a 0) (> b 0)))
  (ensures (> result 0))
  (loop i 1 100 ((x a) (y b))
    (next (if (= y 0) x y) (if (= y 0) 0 (% x y)))))
(fn lcm ((a int) (b int)) int
  (requires (and (> a 0) (> b 0)))
  (requires (and (<= a 100000) (<= b 100000)))
  (ensures (>= result a))
  (let g (gcd a b) (* (/ a g) b)))
(fn reduce_sum ((n1 int) (d1 int) (n2 int) (d2 int)) int
  (requires (and (> n1 0) (> n2 0)))
  (requires (and (> d1 0) (> d2 0)))
  (requires (and (<= d1 1000) (<= d2 1000)))
  (ensures (> result 0))
  (let d (lcm d1 d2)
    (let n (+ (* n1 (/ d d1)) (* n2 (/ d d2)))
      (let g (gcd n d))
        (+ (* (/ n g) 1000) (/ d g)))))
(fn main () int (ensures true) (reduce_sum 1 6 1 3))
```

What the tool printed:

```
reject
what: wrong-count
where: 17:5 reduce_sum body
why: let has 4 parts after it
want: 3 parts after let
fix: the text at 17:5
```

## t14

What the program is meant to do: is_prime(n) tells whether n is a prime number, for n from 0 to 10000. count_primes(lo, hi) counts the primes from lo to hi. twin_count(hi) counts the k from 2 to hi where both k and k + 2 are prime. Run as written below, `main` is meant to print `value 15`.

The program:

```
(fn is_prime ((n int)) bool
  (requires (>= n 0))
  (requires (<= n 10000))
  (ensures (or (not result) (>= result 2)))
  (and (>= n 2)
    (loop d 2 100 ((ok true))
      (next (and ok (or (> (* d d) n) (!= (% n d) 0)))))))
(fn count_primes ((lo int) (hi int)) int
  (requires (>= lo 0))
  (requires (<= hi 10000))
  (ensures (>= result 0))
  (loop k lo hi ((c 0)) (next (if (is_prime k) (+ c 1) c))))
(fn twin_count ((hi int)) int
  (requires (>= hi 2))
  (requires (<= hi 9998))
  (ensures (>= result 0))
  (loop k 2 hi ((c 0))
    (next (if (and (is_prime k) (is_prime (+ k 2))) (+ c 1) c))))
(fn main () int (ensures true) (+ (count_primes 1 30) (twin_count 30)))
```

What the tool printed:

```
reject
what: wrong-type
where: 4:33 is_prime ensures 1
why: result is bool
want: int for >=
fix: the text at 4:33
```
