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
(fn f1 ((a int)) bool
  (requires (>= a 1))
  (ensures
    (=
      result
      (=
        1
        (-
          (+
            (if (= (% a 5) 0) 1 0)
            (if (= (% a 200) 0) 1 0))
          (if (= (% a 40) 0) 1 0)))))
  (if (= (% a 200) 0)
    true
    (and (= (% a 5) 0) (!= (% a 40) 0))))
(fn f2 ((a int) (b int)) int
  (requires (>= a 1))
  (requires (and (>= b 1) (<= b 10)))
  (ensures
    (=
      result
      (+
        36
        (+
          (% b 2)
          (if (and (= b 10) (f1 a)) 1 0)))))
  (if (= (% b 2) 1)
    37
    (if (< b 10) 36 (if (f1 a) 37 36))))
(fn f3 ((a int) (b int)) int
  (requires (>= a 1))
  (requires (and (>= b 1) (<= b 10)))
  (ensures
    (=
      result
      (loop k 1 (- b 1) ((s 0))
        (next (+ s (f2 a k))))))
  (+
    (* 73 (/ (- b 1) 2))
    (* 37 (% (- b 1) 2))))
(fn f4 ((a int)) int
  (requires (and (>= a 1) (<= a 250)))
  (ensures
    (=
      result
      (loop k 1 (- a 1) ((s 0))
        (next (+ s (if (f1 k) 366 365))))))
  (let p (- a 1)
    (+
      (* 365 p)
      (+ (- (/ p 5) (/ a 40)) (/ p 200)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 1) (<= a 249)))
  (requires (and (>= b 1) (<= b 10)))
  (requires
    (and (>= c 1) (<= c (f2 a b))))
  (ensures
    (=
      (- (f4 (+ a 1)) result)
      (-
        (loop k b 10 ((s 0))
          (next (+ s (f2 a k))))
        c)))
  (+ (f4 a) (+ (f3 a b) c)))
(fn f6 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures
    (and (>= result 1) (<= result 249)))
  (ensures
    (and
      (< (f4 result) n)
      (<= n (f4 (+ result 1)))))
  (loop i 1 2 ((v (+ 1 (/ (- n 1) 366))))
    (next
      (if (> n (f4 (+ v 1))) (+ v 1) v))))
(fn f7 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures
    (and (>= result 1) (<= result 10)))
  (ensures
    (let y (f6 n)
      (let d (- n (f4 y))
        (and
          (> d (f3 y result))
          (<=
            d
            (+
              (f3 y result)
              (f2 y result)))))))
  (let y (f6 n)
    (let d (- n (f4 y))
      (loop k 1 10 ((v 1))
        (next (if (>= d (f3 y k)) k v))))))
(fn f8 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures (>= result 10101))
  (ensures
    (=
      n
      (f5
        (/ result 10000)
        (% (/ result 100) 100)
        (% result 100))))
  (let y (f6 n)
    (let m (f7 n)
      (+
        (* 10000 y)
        (+
          (* 100 m)
          (- (- n (f4 y)) (f3 y m)))))))
(fn main () int
  (ensures true)
  (let p (f8 (f5 12 3 37))
    (let q (f5 40 10 36)
      (+ p (+ q (f8 (+ q 73)))))))
```

What the tool printed:

```
stop
what: ensures-false
where: 81:5 f7 ensures 2, called from 105:12 f8, called from 113:10 main
why: n = 4127, result = 4
want: (let y (f6 n) (let d (- n (f4 y)) (and (> d (f3 y result)) (<= d (+ (f3 y result) (f2 y result))))))
fix: the body of f7 at 90:3, or ensures 2 of f7
```
