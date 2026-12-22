# Language K, form A — the whole manual

A program is a list of function definitions. Everything is written as `(word part part ...)`. There are no comments. Save programs as `.ka` files.

Names are letters, digits and `_`, not starting with a digit. These words cannot be used as names: `fn requires ensures let loop from to with next end return if then else and or not true false result int bool`.

## Types

`int` is a 64-bit signed integer. A result outside that range stops the program. `bool` is `true` or `false`. Nothing converts between them.

## Functions

```
(fn NAME ((PARAM TYPE) ...) RETURN_TYPE
  (requires EXPR)
  (ensures EXPR)
  BODY)
```

- `requires`: zero or more. Each must be true when the function is called.
- `ensures`: one or more. Each must be true when the function returns. Inside it the name `result` is the returned value.
- `BODY`: exactly one expression. Its value is returned.
- A function with no parameters is written `(fn NAME () TYPE ...)`.

## Expressions

| Form | Meaning |
|---|---|
| `42` `-7` `true` `false` | literals |
| `NAME` | a parameter, or a name made by `let` or `loop` |
| `(+ a b)` `(- a b)` `(* a b)` `(/ a b)` `(% a b)` | exactly two ints. `/` drops the fraction (toward zero). `%` is the remainder and has the sign of `a`. Dividing by zero stops the program |
| `(= a b)` `(!= a b)` | two ints or two bools, gives a bool |
| `(< a b)` `(<= a b)` `(> a b)` `(>= a b)` | two ints, gives a bool |
| `(and a b)` `(or a b)` `(not a)` | bools. `and` and `or` look at `b` only when needed |
| `(if COND THEN ELSE)` | both branches are required. Only the chosen one is evaluated |
| `(let NAME EXPR BODY)` | `NAME` holds the value of `EXPR` inside `BODY`. A name that is already visible cannot be defined again |
| `(NAME arg ...)` | call a function defined earlier in the same file. A function cannot call itself |
| `(loop VAR LO HI ((ACC INIT) ...) STEP)` | see below |

## Loop

`(loop VAR LO HI ((ACC INIT) ...) STEP)`

- `VAR` takes the values `LO`, `LO+1`, ... up to and including `HI`. If `HI` is less than `LO` there are no rounds. `LO` and `HI` are evaluated once, before the first round.
- Each accumulator `ACC` starts at its `INIT`.
- `STEP` runs once per round. It must be `(next E1 E2 ...)` with one expression per accumulator, in order. These become the new values. `(next ...)` may sit inside one or more `let` forms, and nowhere else.
- There is no way to leave a loop early. To stop changing, give the same values again.
- The value of the whole loop is the final value of the first accumulator.

## Example

```
(fn sum_to ((n int)) int
  (requires (>= n 0))
  (requires (<= n 1000000))
  (ensures (= result (/ (* n (+ n 1)) 2)))
  (loop i 1 n ((acc 0))
    (next (+ acc i))))
```
