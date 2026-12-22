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
  (requires (and (>= a 0) (<= a 1000000)))
  (requires (and (>= b 1) (<= b 1000000)))
  (ensures (>= (* result b) a))
  (ensures (< (* (- result 1) b) a))
  (/ (+ a (- b 1)) b))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 1000000)))
  (requires (and (>= b 1) (<= b 1000000)))
  (ensures
    (<= (- (* 2 (* result b)) (* 2 a)) b))
  (ensures
    (< (- (* 2 a) (* 2 (* result b))) b))
  (let q (/ a b)
    (if (> (* 2 (% a b)) b) (+ q 1) q)))
(fn f3 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (>= b 0)))
  (requires (and (< b c) (<= c 300)))
  (ensures
    (=
      result
      (loop k (+ b 1) c ((s 0))
        (next (if (<= k a) (+ s 1) s)))))
  (if (<= a b)
    0
    (if (>= a c) (- c b) (- a b))))
(fn f4 ((a int)) int
  (requires (and (>= a 0) (<= a 300)))
  (ensures
    (=
      result
      (+
        (* 3 (f3 a 0 300))
        (+
          (* 2 (f3 a 40 300))
          (* 3 (f3 a 100 300))))))
  (if (<= a 40)
    (* 3 a)
    (if (<= a 100)
      (+ 120 (* 5 (- a 40)))
      (+ 420 (* 8 (- a 100))))))
(fn f5 ((n int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (ensures
    (and (>= result 0) (<= result 299)))
  (ensures (<= (f4 result) n))
  (ensures (> (f4 (+ result 1)) n))
  (if (<= n 120)
    (/ n 3)
    (if (<= n 520)
      (+ 40 (/ (- n 120) 5))
      (+ 100 (/ (- n 420) 8)))))
(fn f6 ((a int) (b int) (c int)) int
  (requires (and (>= b 1) (<= b 40)))
  (requires (and (>= a b) (<= a 5000)))
  (requires (and (>= c 1) (<= c b)))
  (ensures
    (= result (f1 (- a (- c 1)) b)))
  (+ (/ a b) (if (<= c (% a b)) 1 0)))
(fn f7 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 300)))
  (requires (and (>= b 0) (<= b 100)))
  (ensures
    (let s (- (* 100 result) (* (f4 a) (+ 100 b)))
      (and (<= s 50) (> s -50))))
  (let s (f4 a) (+ s (f2 (* s b) 100))))
(fn f8 ((a int) (b int) (c int)) int
  (requires (and (>= b 1) (<= b 40)))
  (requires (and (>= a b) (<= a 5000)))
  (requires (and (>= c 0) (<= c b)))
  (ensures
    (let r (% a b)
      (=
        result
        (+ (* c (/ a b)) (if (< c r) c r)))))
  (loop a 1 c ((s 0))
    (next (+ s (f6 a b a)))))
(fn f9 ((n int) (a int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (requires (and (>= a 1) (<= a 50)))
  (ensures
    (and (>= result 0) (<= result 63)))
  (ensures
    (>=
      (+
        (* result a)
        (/ (* result (- result 1)) 2))
      n))
  (ensures
    (let k (- result 1)
      (or
        (= result 0)
        (<
          (+ (* k a) (/ (* k (- k 1)) 2))
          n))))
  (loop i 1 63 ((k 0) (s 0))
    (let t (< s n)
      (next
        (if t (+ k 1) k)
        (if t (+ s (+ a k)) s)))))
(fn main () int
  (ensures true)
  (let p (f7 90 15)
    (let q (f5 450)
      (+
        (f8 p 12 (f9 100 12))
        (+
          (* 1000 q)
          (+ (f7 50 25) (f5 (f4 75))))))))
```

What the tool printed:

```
reject
what: name-in-use
where: 76:9 f8 body
why: a is already visible here
want: a name that no visible value and no earlier function has
fix: rename a at 76:9 and every use of it
```
