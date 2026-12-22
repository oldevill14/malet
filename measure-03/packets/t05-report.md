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
(fn f1 ((a int) (m int)) int
  (requires (and (>= m 1) (<= m 1000)))
  (requires
    (and (>= a -1000000) (<= a 1000000)))
  (ensures
    (and (>= result 0) (< result m)))
  (ensures (= (% (- a result) m) 0))
  (let r (% a m) (if (< r 0) (+ r m) r)))
(fn f2 ((a int) (b int) (m int)) int
  (requires (and (>= m 2) (<= m 1000)))
  (requires
    (and (>= a -1000) (<= a 1000)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures
    (=
      result
      (loop i 1 b ((v 1))
        (next (f1 (* v a) m)))))
  (loop i 1 6 ((v 1) (x (f1 a m)) (k b))
    (next
      (if (= (% k 2) 1) (% (* v x) m) v)
      (% (* x x) m)
      (/ k 2))))
(fn f3 ((n int) (m int)) int
  (requires (and (>= m 2) (<= m 1000)))
  (requires (and (>= n 0) (<= n 100)))
  (ensures
    (=
      result
      (loop i 1 n ((x 0) (y 1))
        (next y (% (+ x y) m)))))
  (loop i 1 (/ n 2) ((x (% n 2)) (y 1))
    (let z (% (+ x y) m)
      (next z (% (+ y z) m)))))
(fn f4 ((m int)) int
  (requires (and (>= m 2) (<= m 12)))
  (ensures
    (and (>= result 1) (<= result 72)))
  (ensures
    (and
      (= (f3 result m) 0)
      (= (f3 (+ result 1) m) 1)))
  (ensures
    (loop k 1 (- result 1) ((ok true))
      (next
        (and
          ok
          (or
            (!= (f3 k m) 0)
            (!= (f3 (+ k 1) m) 1))))))
  (loop k 1 72 ((v 0) (x 0) (y 1))
    (next
      (if (and (= v 0) (and (= x 0) (= y 1)))
        k
        v)
      y
      (% (+ x y) m))))
(fn f5 ((a int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires
    (and (>= a -1000) (<= a 1000)))
  (ensures
    (and (>= result 0) (< result m)))
  (ensures
    (if (= result 0)
      (loop k 1 (- m 1) ((ok true))
        (next
          (and ok (!= (f1 (* a k) m) 1))))
      (= (f1 (* a result) m) 1)))
  (let s (f1 a m)
    (loop k 1 (- m 1) ((v 0))
      (next (if (= (% (* k s) m) 1) k v)))))
(fn f6 ((a int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires
    (and (>= a -1000) (<= a 1000)))
  (ensures
    (and (>= result 0) (<= result 60)))
  (ensures
    (or
      (= result 0)
      (= (f2 a result m) 1)))
  (ensures
    (loop k 1 (if (= result 0) 60 (- result 1))
      ((ok true))
      (next (and ok (!= (f2 a k m) 1)))))
  (let s (f1 a m)
    (loop k 1 60 ((v 0) (x s))
      (next
        (if (= x 1) k v)
        (% (* x s) m)))))
(fn f7 ((a int) (b int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires
    (and (>= a -1000) (<= a 1000)))
  (requires
    (and (>= b -1000) (<= b 1000)))
  (ensures
    (and (>= result -1) (< result m)))
  (ensures
    (or
      (= result -1)
      (= (% (- (* a result) b) m) 0)))
  (ensures
    (loop k 0
      (if (= result -1)
        (- m 1)
        (- result 1))
      ((ok true))
      (next
        (and
          ok
          (!= (% (- (* a k) b) m) 0)))))
  (let s (f1 a m)
    (let t (f1 b m)
      (loop k 1 m ((v -1))
        (let u (- k 1)
          (next
            (if (= (% (* s u) m) t) u v)))))))
(fn f8 ((m int)) int
  (requires (and (>= m 2) (<= m 16)))
  (ensures
    (=
      result
      (loop k 1 (- m 1) ((c 0))
        (next
          (if (> (f6 k m) 0) (+ c 1) c)))))
  (loop k 1 (- m 1) ((c 0))
    (next (if (= (f5 k m) 0) c (+ c 1)))))
(fn main () int
  (ensures true)
  (let p (+ (f7 14 -6 20) (* 100 (f5 -7 26)))
    (let q (+ (f4 10) (* 100 (f6 3 14)))
      (+ (* 10000 q) (+ p (f8 9))))))
```

What the tool printed:

```
stop
what: ensures-false
where: 105:5 f7 ensures 3, called from 132:13 main
why: a = 14, b = -6, m = 20, result = 11
want: (loop k 0 (if (= result -1) (- m 1) (- result 1)) ((ok true)) (next (and ok (!= (% (- (* a k) b) m) 0))))
fix: the body of f7 at 114:3, or ensures 3 of f7
```
