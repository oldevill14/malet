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
  (requires (and (>= n 0) (<= n 1000000)))
  (ensures
    (and
      (>= result 0)
      (<= (* result result) n)))
  (ensures
    (> (* (+ result 1) (+ result 1)) n))
  (loop i 1 9 ((r 0) (s 512))
    (let t (+ r s)
      (next
        (if (<= (* t t) n) t r)
        (/ s 2)))))
(fn f2 ((n int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (ensures
    (=
      (- result 1)
      (*
        4
        (loop i 0 (/ n 4) ((s 0))
          (next
            (+
              s
              (-
                (/ n (+ (* 4 i) 1))
                (/ n (+ (* 4 i) 3)))))))))
  (let r (f1 n)
    (loop k (- 0 r) r ((s 0))
      (next
        (+
          s
          (+ 1 (* 2 (f1 (- n (* k k))))))))))
(fn f3 ((n int)) int
  (requires (and (>= n 0) (<= n 400)))
  (ensures
    (=
      result
      (loop a 0 20 ((s 0))
        (next
          (+
            s
            (loop b a 20 ((u 0))
              (next
                (if (= (+ (* a a) (* b b)) n)
                  (+ u 1)
                  u))))))))
  (loop k 0 (f1 (/ n 2)) ((s 0))
    (let m (- n (* k k))
      (let r (f1 m)
        (next
          (if (= (* r r) m) (+ s 1) s))))))
(fn f4 ((a int) (b int) (c int)) int
  (requires (and (>= a 1) (<= a 1000)))
  (requires (and (>= b 1) (<= b 1000)))
  (requires (and (>= c 1) (<= c 1000)))
  (ensures
    (if
      (and
        (> (+ a b) c)
        (and (> (+ b c) a) (> (+ a c) b)))
      (=
        (/ (* result (- result 1)) 2)
        (+
          (if (= a b) 1 0)
          (+
            (if (= b c) 1 0)
            (if (= a c) 1 0))))
      (= result 0)))
  (ensures
    (and
      (>= result 0)
      (or
        (> result 0)
        (or
          (<= (+ a b) c)
          (or
            (<= (+ b c) a)
            (<= (+ a c) b))))))
  (let m
    (if (> a b)
      (if (> a c) a c)
      (if (> b c) b c))
    (if (<= (- (+ a (+ b c)) m) m)
      0
      (if (= a (= b c))
        3
        (if (or (= a b) (or (= b c) (= a c)))
          2
          1)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (> (f4 a b c) 0))
  (ensures
    (let d (- (+ (* a a) (* b b)) (* c c))
      (=
        (+ result (* d d))
        (* 4 (* (* a a) (* b b))))))
  (let p (+ a (+ b c))
    (*
      p
      (*
        (- p (* 2 a))
        (* (- p (* 2 b)) (- p (* 2 c)))))))
(fn f6 ((n int)) int
  (requires (and (>= n 3) (<= n 130)))
  (ensures
    (=
      result
      (loop a 1 (/ n 3) ((s 0))
        (next
          (+
            s
            (loop b a (/ n 2) ((u 0))
              (let c (- n (+ a b))
                (next
                  (if
                    (=
                      (+ (* a a) (* b b))
                      (* c c))
                    (+ u 1)
                    u)))))))))
  (loop a 1 (/ n 3) ((s 0))
    (let p (* n (- n (* 2 a)))
      (let q (* 2 (- n a))
        (next
          (if (and (= (% p q) 0) (>= (/ p q) a))
            (+ s 1)
            s))))))
(fn f7 ((n int)) int
  (requires (and (>= n 0) (<= n 100000)))
  (ensures (>= result 0))
  (ensures
    (<= (* result (+ result 1)) (* 2 n)))
  (ensures
    (>
      (* (+ result 1) (+ result 2))
      (* 2 n)))
  (/ (- (f1 (+ (* 8 n) 1)) 1) 2))
(fn f8 ((n int)) int
  (requires (and (>= n 0) (<= n 100000)))
  (ensures (>= result 0))
  (ensures
    (let x (/ result 1000)
      (let y (% result 1000)
        (=
          n
          (+
            y
            (/
              (* (+ x y) (+ (+ x y) 1))
              2))))))
  (let w (f7 n)
    (let x (- w y)
      (let y (- n (/ (* w (+ w 1)) 2))
        (+ (* 1000 x) y)))))
(fn main () int
  (ensures true)
  (let p (+ (f2 50) (+ (f3 25) (* 10 (f3 50))))
    (let q (+ (f5 13 14 15) (f4 7 7 9))
      (+ (+ p q) (+ (f6 60) (f8 500))))))
```

What the tool printed:

```
reject
what: wrong-type
where: 86:16 f4 body
why: (= b c) is bool
want: int, the same type as the left side of =
fix: the text at 86:16
```
