# Language K, form B — the whole manual

A program is a list of function definitions. One statement per line. Indentation and blank lines are ignored. There are no comments. Save programs as `.kb` files.

Names are letters, digits and `_`, not starting with a digit. These words cannot be used as names: `fn requires ensures let loop from to with next end return if then else and or not true false result int bool`.

## Types

`int` is a 64-bit signed integer. A result outside that range stops the program. `bool` is `true` or `false`. Nothing converts between them.

## Functions

```
fn NAME(PARAM: TYPE, ...) -> RETURN_TYPE
  requires EXPR
  ensures EXPR
  STATEMENTS
  return EXPR
end
```

- `requires`: zero or more lines. Each must be true when the function is called.
- `ensures`: one or more lines. Each must be true when the function returns. Inside it the name `result` is the returned value.
- `STATEMENTS`: zero or more `let` lines and `loop` blocks.
- `return EXPR` appears exactly once, as the last line before `end`.
- A function with no parameters is written `fn NAME() -> TYPE`.

## Statements

`let NAME = EXPR` gives `NAME` the value of `EXPR` for the lines that follow. A name that is already visible cannot be defined again.

```
loop VAR from LO to HI with ACC = INIT, ACC2 = INIT2
  STATEMENTS
  next E1, E2
end
```

- `VAR` takes the values `LO`, `LO+1`, ... up to and including `HI`. If `HI` is less than `LO` there are no rounds. `LO` and `HI` are evaluated once, before the first round.
- Each accumulator starts at its `INIT`. There is at least one accumulator.
- `next` appears exactly once, as the last line before `end`, with one expression per accumulator, in order. These become the new values.
- There is no way to leave a loop early. To stop changing, give the same values again.
- After `end`, every accumulator is an ordinary name holding its final value. `VAR` is no longer visible.

## Expressions

| Form | Meaning |
|---|---|
| `42` `true` `false` | literals |
| `NAME` | a parameter, or a name made by `let` or `loop` |
| `a + b` `a - b` `a * b` `a / b` `a % b` `-a` | ints. `/` drops the fraction (toward zero). `%` is the remainder and has the sign of `a`. Dividing by zero stops the program |
| `a == b` `a != b` | two ints or two bools, gives a bool |
| `a < b` `a <= b` `a > b` `a >= b` | two ints, gives a bool. Comparisons cannot be chained |
| `a and b` `a or b` `not a` | bools. `and` and `or` look at `b` only when needed |
| `if COND then A else B` | both branches are required. Only the chosen one is evaluated |
| `NAME(arg, ...)` | call a function defined earlier in the same file. A function cannot call itself |
| `( EXPR )` | grouping |

Binding strength, tightest first: unary `-`; `*` `/` `%`; `+` `-`; comparisons; `not`; `and`; `or`; `if then else`. Put an `if then else` in parentheses when it is part of a larger expression.

## Example

```
fn sum_to(n: int) -> int
  requires n >= 0
  requires n <= 1000000
  ensures result == n * (n + 1) / 2
  loop i from 1 to n with acc = 0
    next acc + i
  end
  return acc
end
```
