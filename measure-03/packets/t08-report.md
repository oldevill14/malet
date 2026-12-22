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
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures
    (and (>= result 0) (<= result 63)))
  (ensures
    (loop i 1 6 ((ok true) (p 1))
      (next
        (and
          ok
          (=
            (% (/ result p) 2)
            (% (+ (/ a p) (/ b p)) 2)))
        (* p 2))))
  (loop i 1 6 ((v 0) (p 1) (x a) (y b))
    (next
      (if (= (% x 2) (% y 2)) v (+ v p))
      (* p 2)
      (/ x 2)
      (/ y 2))))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures
    (= (+ a b) (+ (f1 a b) (* 2 result))))
  (loop i 1 6 ((v 0) (p 1))
    (next
      (if (= 2 (+ (% (/ a p) 2) (% (/ b p) 2)))
        (+ v p)
        v)
      (* p 2))))
(fn f3 ((a int)) int
  (requires (and (>= a 0) (<= a 63)))
  (ensures
    (=
      (- a result)
      (loop i 1 6 ((s 0) (x (/ a 2)))
        (next (+ s x) (/ x 2)))))
  (loop i 1 5 ((s 0) (x a))
    (next (+ s (% x 2)) (/ x 2))))
(fn f4 ((a int) (b int) (c int)) bool
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (requires (and (>= c 0) (<= c 63)))
  (ensures (= result (!= (f1 a b) c)))
  (loop i 1 6 ((any false) (p 1))
    (let s
      (+
        (% (/ a p) 2)
        (+ (% (/ b p) 2) (% (/ c p) 2)))
      (next
        (or any (= (% s 2) 1))
        (* p 2)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (requires (and (>= c 0) (<= c 63)))
  (ensures
    (and
      (>= result -1)
      (or (= result -1) (< result a))))
  (ensures
    (if (= result -1)
      (loop k 0 (- a 1) ((ok true))
        (next (and ok (f4 k b c))))
      (not (f4 result b c))))
  (let u (f1 b c) (if (!= u a) u -1)))
(fn f6 ((n int)) int
  (requires (and (>= n 0) (<= n 63)))
  (ensures
    (and (>= result 0) (<= result 63)))
  (ensures
    (=
      n
      (loop i 1 5 ((v result) (s (/ result 2)))
        (next (f1 v s) (/ s 2)))))
  (f1 n (/ n 2)))
(fn f7 ((n int)) int
  (requires (and (>= n 0) (<= n 63)))
  (ensures
    (and (>= result 0) (<= result 63)))
  (ensures (= (f6 result) n))
  (loop i 1 5 ((v n) (s (/ v 2)))
    (next (f1 v s) (/ s 2))))
(fn f8 ((a int)) int
  (requires (and (>= a 0) (<= a 63)))
  (ensures
    (=
      result
      (+
        (/ (+ a 1) 2)
        (if (and (= (% a 2) 0) (= (% (f3 a) 2) 0))
          1
          0))))
  (loop k 0 a ((s 0))
    (next
      (if (= (% (f3 k) 2) 0) (+ s 1) s))))
(fn main () int
  (ensures true)
  (let p (+ (f5 9 20 7) (* 100 (f5 30 5 17)))
    (let q (+ (f7 45) (* 100 (f6 51)))
      (+
        (* 10000 q)
        (+ p (+ (f8 40) (f2 29 23)))))))
```

What the tool printed:

```
reject
what: unknown-name
where: 83:28 f7 body
why: v is not visible here
want: a parameter of this function, or a let/loop name whose form encloses this place
fix: the text at 83:28
```
