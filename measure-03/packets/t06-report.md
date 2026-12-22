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
(fn f1 ((n int)) int
  (requires (and (>= n 0) (<= n 1000)))
  (ensures
    (and (>= result 0) (<= result 30)))
  (ensures
    (=
      (%
        (-
          (+ (* 7 (* n n)) (+ (* 3 n) 5))
          result)
        31)
      0))
  (let m (% n 31)
    (% (+ 5 (* m (+ 3 (* 7 m)))) 31)))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (loop k a b ((ok false))
      (next (or ok (= (f1 k) result)))))
  (ensures
    (loop k a b ((ok true))
      (next (and ok (<= (f1 k) result)))))
  (loop k a b ((v 0))
    (let t (f1 k) (next (if (> t v) t v)))))
(fn f3 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and (>= result a) (<= result b)))
  (ensures (= (f1 result) (f2 a b)))
  (ensures
    (loop k a (- result 1) ((ok true))
      (next
        (and ok (< (f1 k) (f1 result))))))
  (loop k (+ a 1) b ((v a))
    (next (if (>= (f1 k) (f1 v)) k v))))
(fn f4 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (=
      (- (+ (- b a) 1) result)
      (loop k a b ((s 0))
        (next (if (> (f1 k) c) (+ s 1) s)))))
  (loop k a b ((s 0))
    (next (if (<= (f1 k) c) (+ s 1) s))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (requires
    (and (>= c 1) (<= c (+ (- b a) 1))))
  (ensures (>= (f4 a b result) c))
  (ensures (< (f4 a b (- result 1)) c))
  (loop v 0 30 ((r 0))
    (next (if (< (f4 a b v) c) (+ v 1) r))))
(fn f6 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and
      (>= result -1)
      (< result (f2 a b))))
  (ensures
    (or
      (= result -1)
      (loop k a b ((ok false))
        (next (or ok (= (f1 k) result))))))
  (ensures
    (loop k a b ((ok true))
      (next
        (and
          ok
          (or
            (<= (f1 k) result)
            (= (f1 k) (f2 a b)))))))
  (loop k (+ a 1) b ((y -1) (x (f1 a)))
    (let t (f1 k)
      (next
        (if (> t x) x (if (> t y) t y))
        (if (> t x) t x)))))
(fn f7 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and
      (>= result 0)
      (<= result (+ (- b a) 1))))
  (ensures
    (or
      (= result 0)
      (loop k a (- (+ b 1) result) ((ok false))
        (next
          (or
            ok
            (=
              (f4 k (+ k (- result 1)) c)
              0))))))
  (ensures
    (loop k a (- b result) ((ok true))
      (next
        (and
          ok
          (> (f4 k (+ k result) c) 0)))))
  (loop k a b ((v 0) (r 0))
    (let t (if (> (f1 k) c) (+ r 1) 0)
      (next (if (> r v) r v) t))))
(fn f8 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (loop k a b ((ok false))
      (next
        (or
          ok
          (loop j k b ((hit false) (s 0))
            (let t (+ s (- (f1 j) 15))
              (next
                (or hit (= t result))
                t)))))))
  (ensures
    (loop k a b ((ok true))
      (next
        (and
          ok
          (loop j k b ((low true) (s 0))
            (let t (+ s (- (f1 j) 15))
              (next
                (and low (<= t result))
                t)))))))
  (loop k (+ a 1) b
    ((v (- (f1 a) 15)) (s (- (f1 a) 15)))
    (let t (+ (if (> s 0) s 0) (- (f1 k) 15))
      (next (if (> t v) t v) t))))
(fn main () int
  (ensures true)
  (let p (+ (f3 0 30) (* 100 (f6 5 30)))
    (let q (+ (f7 6 16 9) (* 100 (f5 3 17 6)))
      (+ (* 10000 q) (+ p (f8 5 20))))))
```

What the tool printed:

```
stop
what: ensures-false
where: 35:5 f3 ensures 3, called from 144:13 main
why: a = 0, result = 28
want: (loop k a (- result 1) ((ok true)) (next (and ok (< (f1 k) (f1 result)))))
fix: the body of f3 at 38:3, or ensures 3 of f3
```
