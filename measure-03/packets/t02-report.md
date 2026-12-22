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

# Your task

The program below is wrong. Repair it.

- Change only function bodies. Keep every function name, their order, parameters, types, every `requires` and every `ensures` exactly as they are. Do not change `main`. Do not add or remove functions.
- The conditions are right, and they are the only statement of what each function must do. Every function must meet its conditions for all inputs its `requires` allows, not only for the calls made by `main`.
- The tool stops at the first problem it meets.
- You have one attempt and cannot run anything.
- Answer with the full repaired program in one code block.

The program:

```
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 2) (<= a 10)))
  (requires (and (>= b 0) (<= b 18)))
  (ensures (>= result 1))
  (ensures
    (loop i 1 b ((ok true) (v result))
      (next
        (and ok (= (% v a) 0))
        (/ v a))))
  (ensures
    (=
      1
      (loop i 1 b ((v result))
        (next (/ v a)))))
  (loop i 1 5 ((v 1) (x a) (m b))
    (next
      (if (= (% m 2) 1) (* v x) v)
      (if (> m 0) (* x x) x)
      (/ m 2))))
(fn f2 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (and (>= result 1) (<= result 18)))
  (ensures (< n (f1 b result)))
  (ensures
    (or
      (= result 1)
      (>= n (f1 b (- result 1)))))
  (loop i 1 18 ((c 1) (m (/ n b)))
    (next (if (> m 0) (+ c 1) c) (/ m b))))
(fn f3 ((n int) (b int) (k int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (requires (and (>= k 0) (<= k 17)))
  (ensures
    (and (>= result 0) (< result b)))
  (ensures
    (let p (f1 b k)
      (=
        (% (- n (* result p)) (* p b))
        (% n p))))
  (%
    (loop i 1 k ((m n)) (next (/ m b)))
    b))
(fn f4 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (=
      result
      (loop k 0 (- (f2 n b) 1) ((s 0))
        (next (+ s (f3 n b k))))))
  (loop i 1 18 ((s 0) (m n))
    (next (+ s (% m b)) (/ m b))))
(fn f5 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (let e (- (f2 n b) 1)
      (=
        result
        (loop k 0 e ((s 0))
          (next
            (+
              s
              (*
                (f3 n b k)
                (f1 b (- e k)))))))))
  (loop i 1 (f2 n b) ((v 0) (m n))
    (next (+ (* v b) (% m b)) (/ m 10))))
(fn f6 ((n int) (b int)) bool
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (= result (= n (f5 n b))))
  (let s (f2 n b)
    (loop k 0 (- (/ s 2) 1) ((ok true))
      (next
        (and
          ok
          (= (f3 n b k) (f3 n b (- s k))))))))
(fn f7 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 3) (<= b 10)))
  (ensures
    (=
      result
      (if (= n 0)
        0
        (+ 1 (% (- n 1) (- b 1))))))
  (loop i 1 4 ((v n)) (next (f4 v b))))
(fn f8 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 200000) (<= (- b a) 40)))
  (requires (and (>= c 2) (<= c 10)))
  (ensures
    (=
      result
      (-
        (+ (- b a) 1)
        (loop k a b ((s 0))
          (next
            (if (!= (f5 k c) k) (+ s 1) s))))))
  (loop k a b ((s 0))
    (next (if (f6 k c) (+ s 1) s))))
(fn main () int
  (ensures true)
  (let p (+ (f8 95 125 10) (f8 60 70 3))
    (let q (f5 1234 7)
      (+
        (* 1000 p)
        (+
          q
          (+
            (f7 98765 8)
            (% (f1 10 17) 7)))))))
```

What the tool printed:

```
stop
what: ensures-false
where: 75:12 f6 ensures 1, called from 106:15 f8, called from 109:13 main
why: b = 10, n = 99, result = false
want: (= result (= n (f5 n b)))
fix: the body of f6 at 76:3, or ensures 1 of f6
```
