# Malet manual for AI writers

No room for this file? `06-one-page.md` is the one-page version.

Malet is a small statically checked language. Source files end in `.mlt`. Everything is one parenthesised prefix expression; there is one way to write each thing. The rules are in `03-core-spec.md`; this file is enough to write programs.

Commands, from the repository root (`core/ref.py` is the reference runner):
```sh
python3 core/ref.py app.mlt                        # run one file that has no use or export line
python3 core/ref.py --in data.bin app.mlt          # raw main: input from a file (else stdin)
python3 core/ref.py --test app.mlt                 # run tests, then again with each action failing
python3 core/ref.py --root . app > joined.mlt      # join app.mlt with the files it uses, then run joined.mlt
python3 core/ref.py --grant g=gate app.mlt         # run with outside actions (section 13)
```
Every `mlt` block below is run by `tests/manual.py`. An `in` block is its stdin. The `out` block is what comes out (stdout and stderr together, trailing newlines dropped); an `exit N` line there is the exit code, not output.

## 1. Shape of a program

A file is a sequence of top-level forms: `fn`, `data`, `const`, `test`, `note` (and `use`, `export` for several files). Start each at column 1.
```shape
(fn NAME ((PARAM TYPE) ...) RESULT-TYPE
  (requires BOOL) ...        ; zero or more, see only the parameters
  (ensures BOOL) ...         ; ONE or more, see parameters and `result`
  STEP ... e)                ; the body: steps in a row, then one last expression
```
(The `;` remarks in shape blocks are not Malet. Malet has no comments.)

- A function may call only functions written above it. So no recursion, and `main` goes last.
- Columns mean nothing else. `)` left over after a complete declaration are ignored; one `)` too few is a fault, and so is one too many that leaves a part of a declaration outside it.

**Write steps in a row.** A *block* is zero or more steps, then one last expression, which is its value:

| Step | Means |
|---|---|
| `(let NAME e)` | name a value for the rest of the block |
| `(done c e)` | when c is true the block ends with e; nothing below is computed |
| `(try NAME e)` | e is a `res`: on Err the block ends with that Err; else NAME is the Ok value |
| `(check NAME e c else)` | e is `raw`: NAME is its bytes as `seq` in c and for the rest of the block; when c is false the block ends with else, which does not see NAME |

Blocks stand at: the body of `fn` and of `test`, each `match` arm, the `e` of `par`, and the FINAL of a loop. A loop takes steps too (section 5). Every other place, including both branches of `if` and `check` and every argument, takes exactly one expression. Where a branch or an argument needs a name of its own, `let` and `try` also take the rest inside their brackets, `(let NAME e BLOCK)`: `(check s in c (let n (len s) (push s n)) "")`.
```mlt
(const LIMIT 100)
(fn clamp ((x int)) int
  (requires (>= x 0))
  (ensures (<= result LIMIT))
  (if (< x LIMIT) x LIMIT))
(fn main () int
  (ensures true)
  (let a (clamp 250))
  (let b (clamp 7))
  (+ a b))
```
```out
value 107
```
`main` takes one of three forms. A service has `start` and `turn` instead (section 12). Every program needs one or the other: a file with only tests still needs a `main`, such as `(fn main () int (ensures true) 0)`.

| `main` | Meaning |
|---|---|
| `(fn main () int ...)` or `bool` | prints `value N`; reads no input |
| `(fn main ((in raw)) seq ...)` | all input bytes in, the result bytes out, nothing added; also the way to print text without needing input (give it empty input) |
| `(fn main ((disk files) (by actor)) (res int) ...)` | touches the outside; every parameter is a capability or `actor` |

Input is `raw`: unreadable until `check` turns it into `seq`. `(refuse msg)` rejects the input (the message goes to stderr exactly as given, no newline added; always exit 2); it may stand only as the last expression of `main` (also through `if`, `check`, `match` and `let` there), or as the last part of a `done` or `check` step in a block there; not after a `try` step, not in a loop, not in any other function.
```mlt
(fn main ((in raw)) seq
  (ensures true)
  (check s in (> (len s) 0) (refuse "empty input"))
  (push s 10))
```
```in
hello
```
```out
hello
```
Four parts are a step. With five, `(check NAME e c a b)`, `check` is one expression with both its values inside: a when c, else b. Use it where a block cannot stand.
```mlt
(fn main ((in raw)) seq
  (ensures true)
  (check s in (> (len s) 0) s (refuse "empty input")))
```
```out
empty input
exit 2
```
A run ends one of five ways: `value`/output (exit 0), `stop` (run-time failure; exit 1 with a `raw` main or capabilities, but the reference runner exits 0 for an `int`/`bool` main, so read the first line), refuse (exit 2), `reject` (bad program, nothing runs, exit 2), `limit` (machine too small, exit 3). A `raw` main writes `stop` to stderr and no output.

## 2. Types and values

| Type | Values | Written |
|---|---|---|
| `int` | 64-bit signed | `0` `42` `-7` `0xff` (no `007`, `+5`, `-0`, no capitals in hex) |
| `bool` | | `true` `false` |
| `seq` | row of int; also all text, as UTF-8 bytes | `"abc"`, empty is `""` |
| `raw` | unchecked bytes from outside | only received |
| `(seq T)` | row of T; `(seq int)` is rejected, write `seq` | `(seq T a b)`, `(empty (seq T))` |
| `(map K V)` | sorted table, unique keys, no `raw` in K | `(empty (map K V))` |
| `(opt T)` | `(Some T)` or `(None)` | `(Some x)`, `(None T)` |
| `(res T)` | `(Ok T)` or `(Err Fault)` | `(Ok x)`, `(Err T f)` |
| NAME | declared with `data` | `(CASE (FIELD v) ...)` |

`Fault` exists already: `(data Fault (Fault (code int) (what seq)))`. All values are immutable. Names are letters, digits, `_`, not starting with a digit.

Reserved: a declaration (function, type, case, constant, test) may not have one of these names: `fn requires ensures let loop next if and or not true false result int bool seq raw len at push done check refuse band bor bxor shl shr data get with match empty Some None Ok Err map opt res set mget mput mdel mkey compare muldiv const try use export file actor files clock random net post store gate term do narrow test fake acted stopped failed par`.

A local name (parameter, a name from `let` `try` `check` `match` `loop` `par`, an accumulator, a test fake) and a field name may be any of these words except `true false result requires ensures`: `(let len (len s))` is legal.

Strings: printable ASCII and any non-ASCII such as Thai, directly. Escapes are only `\hh` (two lowercase hex digits): newline `\0a`, tab `\09`, quote `\22`, backslash `\5c`. There is no `\n`. A byte that can be written directly must be. Length counts bytes: one Thai character is 3.

## 3. Every form

| Form | Types | Gives |
|---|---|---|
| `(+ a b)` `-` `*` `/` `%` | two int (exactly two) | int; overflow and divide by 0 stop; `/` truncates toward 0; `%` takes the sign of `a` |
| `(< a b)` `<=` `>` `>=` | two int | bool |
| `(= a b)` `(!= a b)` | two int or two bool ONLY | bool; other types: `(= (compare a b) 0)` |
| `(and a b ...)` `(or a b ...)` | two or more bool | bool; computed from the left, stops at the first part that decides |
| `(not a)` | bool | bool |
| `(band a b)` `bor` `bxor` `(shl a n)` `(shr a n)` | int; n in 0..63 | int; `shr` fills with zeros |
| `(muldiv a b c ROUND)` | int; ROUND is `down` `up` `half_up` `half_even` | a*b/c, rounded once |
| `(if c a b)` `(if c1 a1 c2 a2 ... b)` | every c bool; every a and b same type | the a behind the first c that is true, else b; later conditions and other values are not computed. b is required, so the number of parts is odd. Same as `(if c1 a1 (if c2 a2 ... b))` |
| `(let NAME e)` | step | NAME for the rest of the block |
| `(done c e)` | step; c bool, e of the block's type | ends the block with e when c |
| `(try NAME e)` | step; e `(res A)`, the block is `(res B)` | NAME = the Ok value, or ends the block with e's Err |
| `(check NAME e c b)` | step; e raw; c bool, b of the block's type | NAME for c and the rest of the block, or ends the block with b |
| `(len s)` | row or map | int |
| `(at s i)` | row, or map (value of i-th key) | element; bad i stops |
| `(seq T a b ...)` | a type, then any number of T, also none | the row of these values; `(seq int 1 2)` is a `seq` |
| `(push s v)` | row of T, T | new row, v appended |
| `(set s i v)` | row, int in range, T | new row |
| `(empty TYPE)` | `(seq T)` or `(map K V)` | empty one (`""` for plain seq) |
| `(mget m k)` | map, K | `(opt V)` |
| `(mput m k v)` | map, K, V | new map (add or replace) |
| `(mdel m k)` | map, K | new map; missing key is fine |
| `(mkey m i)` | map, int | i-th smallest key |
| `(compare a b)` | same type, no raw inside | -1, 0, 1; works on text (byte order, not alphabet order), rows, data |
| `(CASE (FIELD e) ...)` | every field once, any order | data value; no fields: `(CASE)` |
| `(get e FIELD)` | data with exactly one case | field |
| `(with e (FIELD v) ...)` | same; some fields, each once, any order | changed copy |
| `(match e ((CASE b ...) STEP ... a) ...)` | every case once, any order; `_` skips a field | same type from every arm |
| `(Some e)` `(None T)` | | `(opt T)` |
| `(Ok e)` `(Err T f)` | f is a Fault | `(res T)`; T is the Ok type |
| `(check NAME e c a b)` | e raw; c bool; a, b same type | one expression; NAME is the bytes as `seq`, visible in c and a, NOT in b |
| `(refuse e)` | seq; tail of `main` | ends the program |
| `(FN arg ...)` `(file.FN arg ...)` | declared types | result |
| `(loop VAR lo hi ((ACC init) ...) STEP ... (next e ...) [FINAL])` | section 5 | first ACC, or FINAL |
| `(par NAME lo hi e)` | int, int; e any type without `actor` | row of e for NAME = lo..hi, section 18 |
| `(do CAP VERB arg ...)` | a capability parameter | section 11 |
| `(narrow CAP "dir/")` | files or net | smaller capability, section 11 |
| `(fake KIND arg ...)` `(acted x)` `(stopped e)` `(failed x)` | tests only | section 12 |

Scope: a new local name (from `let` `try` `check` `match` `loop` `par`, a parameter, an accumulator) may not repeat a visible local name, nor the name of a constant above. It may equal the name of a function, type or case: `(let total (total))` is legal, because a function is read only at the head of a form. Separate blocks and branches may reuse a name.

Fields of a case and of `with` are computed in the order you write them; the `requires` of the case are checked afterwards, in declared order.

`data` and `const`:
```shape
(data NAME CASE ...)         ; CASE = (CNAME (FIELD TYPE) ... (requires BOOL) ...)
(const NAME LITERAL)         ; a number, true, false, one string, or (seq T LITERAL ...); no other expressions
```
A type with one case usually shares its name: `(data Point (Point (x int) (y int)))`. Types, cases, functions, constants and tests share one namespace; declare before use; no type can contain itself.

## 4. Contracts

Every function needs at least one `ensures`; `(ensures true)` is legal when there is nothing to say. All `requires` come before all `ensures`. A false one stops the program and the report prints the condition and the values. A `data` case can have `requires` too: checked at every construction and at every `with` that touches a field it names. Put rules about data there once.
```mlt
(data Line (Line (qty int) (price int)
  (requires (> qty 0))))
(fn cost ((l Line)) int
  (requires (>= (get l price) 0))
  (ensures (>= result 0))
  (* (get l qty) (get l price)))
(fn main () int (ensures true)
  (cost (with (Line (qty 2) (price 50)) (qty 0))))
```
```out
stop
what: data-invalid
where: 2:13 Line requires 1, called from 8:9 main
why: qty = 0
want: (> qty 0)
fix: the value made at 8:9, or requires 1 of Line
exit 0
```
`(note "text")` is the only remark. It goes directly before a `data`, `fn`, `const` or `test`; nowhere else (not inside bodies, not at end of file, not before `use`/`export`).

## 5. Loops

`(loop VAR lo hi ((ACC init) ...) STEP ... (next e ...) FINAL)`

- VAR runs lo, lo+1, ... hi. **hi is included.** For a row: `0 (- (len s) 1)`. `hi < lo` means no rounds.
- At least one accumulator. Each round runs the steps in order and ends at `(next e1 e2 ...)`, one per accumulator; all are computed from the old values, then replaced together.
- The steps are `(let NAME e)`, `(done c e)`, `(try NAME e)` and `(check NAME e c else)`. `next` stands directly in the loop, never inside `if` or `match`: put the `if` inside `next`.
- Value of the loop: the first accumulator, or `FINAL` if given (a block after `next`; it sees the accumulators and the names outside the loop, not VAR and not the names made by the steps).
- `(done c e)`: if c, the loop ends now with e (FINAL is skipped). e has the type of the loop's value.
- `(try NAME e)`: on Err the loop ends with that Err (FINAL is skipped), so the loop's value must be a `res`.
- `(check NAME e c else)`: if c is false, the loop ends now with else (FINAL is skipped).
- `done`, `try` and `check` steps leave only their own loop: what stands around the loop is computed as usual, so a loop inside a `let` value may use them.
- Running out of rounds is silent: make the value say "not found / not finished".

Search with `done` (index of the first x, or None):
```mlt
(fn index_of ((s seq) (x int)) (opt int)
  (ensures true)
  (loop i 0 (- (len s) 1) ((none (None int)))
    (done (= (at s i) x) (Some i))
    (next none)))
(fn main () int (ensures true)
  (match (index_of "abc" 98)
    ((Some i) i)
    ((None) -1)))
```
```out
value 1
```
Building a row:
```mlt
(fn squares ((n int)) seq
  (requires (>= n 0))
  (ensures (= (len result) n))
  (loop i 1 n ((out ""))
    (next (push out (* i i)))))
(fn main () int (ensures true) (at (squares 4) 3))
```
```out
value 16
```
Two accumulators and FINAL (mean):
```mlt
(fn mean ((s seq)) int
  (requires (> (len s) 0))
  (ensures true)
  (loop i 0 (- (len s) 1) ((sum 0) (n 0))
    (next (+ sum (at s i)) (+ n 1))
    (/ sum n)))
(fn main () int (ensures true)
  (mean (seq int 10 20 60)))
```
```out
value 30
```
"While" (unknown number of steps): give a safe upper bound, keep the position in an accumulator, leave with `done`, and let FINAL report failure.
```mlt
(fn halvings ((n int)) int
  (requires (> n 0))
  (ensures (>= result 0))
  (loop step 0 63 ((x n))
    (done (= x 1) step)
    (next (/ x 2))
    -1))
(fn main () int (ensures true) (halvings 40))
```
```out
value 5
```
Instead of recursion keep your own stack: a row plus a depth. There is no pop; lower the depth, and overwrite with `set` when `depth < (len stack)`, else `push`.
```mlt
(fn put ((stack seq) (depth int) (x int)) seq
  (requires (and (>= depth 0) (<= depth (len stack))))
  (ensures true)
  (if (< depth (len stack)) (set stack depth x) (push stack x)))
(note "Deepest nesting of brackets, -1 when they do not pair up.")
(fn deepest ((s seq)) int
  (ensures (>= result -1))
  (loop i 0 (- (len s) 1) ((open "") (depth 0) (best 0))
    (let c (at s i))
    (let opens (or (= c 40) (= c 91)))
    (let closes (or (= c 41) (= c 93)))
    (done (and closes (= depth 0)) -1)
    (done (and closes (!= (at open (- depth 1)) (if (= c 41) 40 91))) -1)
    (next
      (if opens (put open depth c) open)
      (if opens (+ depth 1) (if closes (- depth 1) depth))
      (if (and opens (> (+ depth 1) best)) (+ depth 1) best))
    (if (= depth 0) best -1)))
(fn main () int (ensures true) (deepest "([()]())"))
```
```out
value 3
```
`and`/`or` skip the right side, so guard indexes with them: `(and (< i (len s)) (= (at s i) 32))`.

## 6. data, match, opt, res, try

`match` must list every case exactly once, in any order, with one binder or `_` per field. There is no "otherwise" arm. `get`/`with` work only on one-case types.
```mlt
(data Pay
  (Cash)
  (Card (fee int))
  (Credit (days int) (fee int)))
(fn fee_of ((p Pay)) int
  (ensures true)
  (match p
    ((Cash) 0)
    ((Card f) f)
    ((Credit _ f) f)))
(fn main () int (ensures true)
  (+ (fee_of (Cash)) (+ (fee_of (Card (fee 3))) (fee_of (Credit (days 30) (fee 10))))))
```
```out
value 13
```
`(res T)` is the only error mechanism. Make an error with `(Err T (Fault (code 100) (what "...")))`; program codes start at 100. `try` passes an Err on; `match` handles it. A **name** of a `res` type that is never used is rejected, so a failure is not dropped by accident (a `res` stored inside other `data` is not checked).

To leave a function early, use the steps `(done c e)` and `(try NAME e)`. In a loop step, `try` ends the loop with the Err, and FINAL gives the value of a loop that ran through:
```mlt
(fn digit ((c int)) (res int)
  (ensures true)
  (if (and (>= c 48) (<= c 57)) (Ok (- c 48))
    (Err int (Fault (code 100) (what "not a digit")))))
(fn number ((s seq)) (res int)
  (ensures true)
  (done (= (len s) 0) (Err int (Fault (code 101) (what "empty"))))
  (loop i 0 (- (len s) 1) ((acc 0))
    (try d (digit (at s i)))
    (next (+ (* acc 10) d))
    (Ok acc)))
(fn main () int (ensures true)
  (match (number "407")
    ((Ok n) n)
    ((Err f) (- 0 (get f code)))))
```
```out
value 407
```
`done`, `try` and `check` steps are allowed only where ending the block ends the function, the test or the loop: the body itself, FINAL, a loop step, a `match` arm that is last in such a place, and inside `(let NAME e BLOCK)` or `(try NAME e BLOCK)` in a last `if`/`check` branch. In the value of a `let`, the `e` of `par`, a condition or an argument they are rejected, because they would read as "return" and not return. There write `(if c e REST)`, `(try NAME e BLOCK)` or `(check NAME e c REST else)`, which are expressions, or move the steps into a function.
```mlt
(fn main () int (ensures true)
  (let x (match (Some 5) ((Some n) (done (> n 3) 1) n) ((None) 0)))
  x)
```
```out
reject
what: bad-form
where: 2:36 main body
why: done ends a function, a test or a loop, and this block gives its value to the form around it
want: here (if C E REST)
fix: write (if C E REST) at 2:36, where REST is what follows it in this block
```
## 7. Rows, maps, text, bytes

Text is a `seq` of bytes. `(at "A" 0)` is 65; space 32, newline 10, `0` 48, comma 44. No character type and no `+` on text: append with a loop or `std/text`.
```mlt
(fn append ((a seq) (b seq)) seq
  (ensures (= (len result) (+ (len a) (len b))))
  (loop i 0 (- (len b) 1) ((out a))
    (next (push out (at b i)))))
(fn main ((in raw)) seq
  (ensures true)
  (check name in (< (len name) 100) (refuse "name too long"))
  (append (append "hi " name) "\0a"))
```
```in
mali
```
```out
hi mali

```
A row with known values is written directly, `(seq T a b ...)`, type first, also as a constant and inside another row:
```mlt
(const DAYS (seq int 31 28 31))
(const GROUPS (seq (seq seq) (seq seq "ann" "bo") (seq seq)))
(data Line (Line (sku seq) (qty int)))
(fn main () int
  (ensures true)
  (let lines (seq Line (Line (sku "tea") (qty 2)) (Line (sku "cup") (qty (at DAYS 1)))))
  (+ (get (at lines 1) qty) (len (at GROUPS 0))))
```
```out
value 30
```
Where a type stands, `(seq T)` is the type; where a value stands it is the empty row. Without the type it is rejected:
```mlt
(fn main () int (ensures true) (at (seq 5 6) 0))
```
```out
reject
what: bad-form
where: 1:36 main body
why: the first part of seq is 5, which is not a type
want: (seq TYPE E ...): the type of one value, then the values
fix: put the type of the values before 5 at 1:41, as in (seq int 1 2 3)
```
A map keeps its keys sorted by `compare`. Walk it with `(mkey m i)` and `(at m i)`.
```mlt
(fn main () int
  (ensures true)
  (let words (seq seq "b" "a" "b"))
  (let counts
    (loop i 0 (- (len words) 1) ((m (empty (map seq int))))
      (let w (at words i))
      (let old (match (mget m w) ((Some n) n) ((None) 0)))
      (next (mput m w (+ old 1)))))
  (+ (* 100 (len counts))
     (+ (* 10 (at counts 1)) (at (mkey counts 0) 0))))
```
```out
value 317
```
Rows of data: `(seq Line ...)`, `push`, `at`, `set`. To change one field of one element: `(set rows i (with (at rows i) (qty 2)))`. There is no sort or slice for rows: use a map for ordering, `std/text.slice` for bytes.

**Changing a big value in place.** `push` and `set` do not copy a row that nobody else holds, also when it stands in a field, in an element of a row or in both: `(with st (items (set (get st items) i x)))` and `(set rows i (push (at rows i) x))` cost the same for 10 and for 1,000,000 elements. A row that is the value of a map is the exception: `set` inside it, `(mput m k (set v i x))` with `v` from `(mget m k)`, copies the whole row each time. When such a row is long, keep the rows in a `(seq seq)` and only the index of the row in the map. A row that is still used later under its old name is copied once by the `set`.

## 8. Money

Keep money as int in the smallest unit (satang, cents). No floats. Rates are integers with a scale. Always multiply before dividing with `muldiv`, which cannot overflow in the middle, and name the rounding.

| ROUND | 5/2 | -5/2 | 7/2 |
|---|---|---|---|
| `down` (toward zero) | 2 | -2 | 3 |
| `up` (away from zero) | 3 | -3 | 4 |
| `half_up` (half goes away from zero) | 3 | -3 | 4 |
| `half_even` (half goes to even) | 2 | -2 | 4 |

To split a total so that the parts add up exactly, round the running total, not each part:
```mlt
(fn share ((total int) (weights seq) (i int)) int
  (requires (and (>= total 0) (and (>= i 0) (< i (len weights)))))
  (ensures (>= result 0))
  (loop k 0 (- (len weights) 1) ((upto 0) (all 0))
    (next (if (<= k i) (+ upto (at weights k)) upto) (+ all (at weights k)))
    (- (muldiv total upto all down)
       (muldiv total (- upto (at weights i)) all down))))
(fn main () int (ensures true)
  (let w (seq int 1 1 1))
  (+ (* 10000 (share 100 w 0)) (+ (* 100 (share 100 w 1)) (share 100 w 2))))
```
```out
value 333334
```
`std/money.split` does this.

## 9. Several files

Each file is a module. Lines in order: `(use PATH)` ..., then at most one `(export NAME ...)`, then declarations. `PATH` is from the project root without `.mlt`; every part is a name (letters, digits, `_`; no `-`). A file with `use` or `export` never runs directly: join it first (`--root`), then run the joined file. The joined file holds the whole source of every used file, `std` included, so it is long and needs nothing beside it. Other files are reached by the last path part: `(use shop/price)` gives `price.`. Write the prefix on types, cases, functions and constants, never on field names or `Fault`; write your own file's names without prefix.

- `export` lists types, functions, constants (a type brings its cases and fields; do not list case names). Export every own type that appears in an exported signature or field. No `export`, nothing visible.
- A file cannot start with a `note` when it has `use` or `export`: put the note on the first declaration.
- An unused `use` is rejected. `get`/`with`/`match` on another file's type need `use` of that file.
- Only the start file (the one you name to `--root`) has `main`.
- `(use a/order as a_order)`: `as` only when two uses end in the same part, and then the name is the path with `_`.
```mlt file=shop/price
(export Money RATE add_vat)
(const RATE 7)
(data Money (Money (satang int) (requires (>= satang 0))))
(fn add_vat ((m Money)) Money
  (ensures (>= (get result satang) (get m satang)))
  (Money (satang (+ (get m satang) (muldiv (get m satang) RATE 100 half_up)))))
```
```mlt file=app
(use shop/price)
(fn main () int (ensures true)
  (get (price.add_vat (price.Money (satang 1000))) satang))
```
```out
value 1070
```
`std/` is used the same way: put your file next to the `std` folder, `(use std/text)`, run through `--root`.
```mlt
(use std/text)
(fn total ((s seq)) int
  (ensures true)
  (let parts (text.split (text.trim s) ","))
  (loop i 0 (- (len parts) 1) ((sum 0))
    (next (+ sum (match (text.to_int (text.trim (at parts i)))
                   ((Some n) n)
                   ((None) 0))))))
(fn main ((in raw)) seq
  (ensures true)
  (check s in true (push (text.from_int (total s)) 10) ""))
```
```in
4, 5, x, 33
```
```out
42
```
**Without Python: `tools/join.mlt`** is the same tool written in Malet: the same bytes out, and a refusal is one line `PATH:LINE:COLUMN WHAT: WHY`, exit 2, nothing on stdout. Build it from the copy that is already joined (`mc` is the compiler):
```sh
mc < tools/join-joined.mlt > join && chmod +x join   # tools/join.mlt, already joined
./join --grant root=. --grant out=term --grant start=app > joined.mlt
```
`root` is the project folder, `start` the PATH of the start file. It only reads, so it needs no `--log`. Links are refused, also those that stay under the root (`ref.py --root` takes those).

**Code of others** is a folder under the root, such as `lib/shop/`, used like your own: `(use lib/shop/vat)`. To trust exactly the files you have read, put a file `pins` (no `.mlt`) at the root: lines `HASH PATH`, sorted by PATH, HASH being the SHA-256 of the file as `shasum -a 256` gives it.
```mlt file=lib/shop/vat
(export with_vat)
(fn with_vat ((satang int)) int
  (requires (>= satang 0))
  (ensures (>= result satang))
  (+ satang (muldiv satang 7 100 half_up)))
```
```mlt file=app
(use lib/shop/vat)
(fn main () int (ensures true) (vat.with_vat 1000))
```
```pins
9db2d01e617ec0f2f9441ac66acdba298cb07b19e2996893a1daf00055cb8d8f lib/shop/vat
```
```out
value 1070
```
- When `pins` names one file of a first folder (here `lib`), every joined file under that folder needs a line with its hash. If not, both tools refuse: `pins:1:1 pin-differs: lib/shop/vat.mlt now has HASH`, or `app:1:6 pin-missing: ...`. Files outside those folders are yours and are not checked. Lines for files that this program does not use are fine.
- To make the lines, ask for `pins:PATH` instead of `PATH`: `python3 core/ref.py --root . pins:app > new`, or `--grant start=pins:app`. It lists every used file that is in a folder, `std` too; delete the lines of folders that are your own, then `mv new pins`. Do not write straight to `pins` before you have read what changed: this command trusts whatever is there now.

## 10. The std library

Each line is `name parameters` -> result; call it as `(text.append a b)`. Every `requires` is stated after the dash; breaking one stops the program. The data types have rules too: `Date` must be a real date, `Moment` needs second 0..86399 and offset -1439..1439, `Rand` state is not 0, `json.Number` must hold a fraction or exponent number, `json.Doc` needs nodes whose children come before their parent. Positions are byte offsets. Data types are built and matched like your own: cases take the file prefix too, `((json.Int n) ...)`, `(money.Money (units 5))`.

`(use std/text)`

- `text.append ((a seq) (b seq))` -> `seq`
- `text.join ((parts (seq seq)) (between seq))` -> `seq`
- `text.slice ((s seq) (from int) (to int))` -> `seq` - half open `from..to`; needs 0<=from<=to<=len, neither inside a UTF-8 character
- `text.find ((s seq) (wanted seq) (from int))` -> `(opt int)` - needs 0<=from<=len
- `text.split ((s seq) (between seq))` -> `(seq seq)` - needs `between` not empty
- `text.trim ((s seq))` -> `seq` - space, tab, CR, LF
- `text.from_int ((n int))` -> `seq`
- `text.to_int ((s seq))` -> `(opt int)` - allows `-`; no `+` or spaces
- `text.starts_with ((s seq) (start seq) (from int))` -> `bool` - does `start` occur at `from`; needs 0<=from<=len
- `text.equal_ignoring_case ((a seq) (b seq))` -> `bool` - ASCII only

`(use std/utf8)` - by Unicode code point (a Thai vowel or tone mark counts as one)

- `utf8.valid ((s seq))` -> `bool`
- `utf8.size_at ((s seq) (i int))` -> `int` - bytes of the character at i, 0 if none starts there; needs 0<=i<len
- `utf8.count ((s seq))` -> `int` - needs valid s
- `utf8.code_at ((s seq) (i int))` -> `int` - needs 0<=i<len and a character starting at i
- `utf8.encode ((code int))` -> `seq` - needs code 0..0x10ffff, not 0xd800..0xdfff
- `utf8.cut ((s seq) (room int))` -> `seq` - at most `room` bytes, no split character; needs room>=0 and valid s

`(use std/money)` - `(data Money (Money (units int)))`, smallest unit

- `money.add ((a money.Money) (b money.Money))` -> `money.Money`
- `money.subtract ((a money.Money) (b money.Money))` -> `money.Money`
- `money.times ((a money.Money) (quantity int))` -> `money.Money`
- `money.tax ((a money.Money) (basis_points int))` -> `money.Money` - 700 is 7%; needs rate>=0; half away from zero
- `money.split ((a money.Money) (weights seq))` -> `(seq money.Money)` - by weights; needs none below 0 and sum above 0; parts add up to `a`

`(use std/rand)` - `(data Rand (Rand (state int)))`, `(data Drawn (Drawn (value int) (rand rand.Rand)))`; not for secrets

- `rand.start ((seed int))` -> `rand.Rand`
- `rand.between ((rand rand.Rand) (low int) (high int))` -> `rand.Drawn` - both ends included; needs low<=high and high-low < 0x7fffffffffffffff; pass the returned `rand` on
- `rand.pick ((rand rand.Rand) (length int))` -> `rand.Drawn` - an index 0..length-1; needs length>0

`(use std/date)` - `(data Date (Date (year int) (month int) (day int)))`, `(data Moment (Moment (date date.Date) (second int) (offset int)))`, offset in minutes from UTC

- `date.make ((year int) (month int) (day int))` -> `(opt date.Date)`
- `date.make_buddhist ((year int) (month int) (day int))` -> `(opt date.Date)` - year BE = CE + 543
- `date.buddhist_year ((date date.Date))` -> `int`
- `date.to_days ((date date.Date))` -> `int` - 0 is 1970-01-01
- `date.from_days ((days int))` -> `date.Date` - needs -719162..2932896 (years 1..9999)
- `date.weekday ((date date.Date))` -> `int` - 1 Monday .. 7 Sunday
- `date.at_offset ((seconds int) (offset int))` -> `date.Moment` - needs -1440<offset<1440 and a local time within years 1..9999
- `date.to_seconds ((moment date.Moment))` -> `int`

`(use std/hash)`

- `hash.sha256 ((s seq))` -> `seq` - 32 bytes; needs every element 0..255
- `hash.hmac_sha256 ((key seq) (s seq))` -> `seq` - needs key and s to be bytes 0..255
- `hash.equal_secret ((a seq) (b seq))` -> `bool`
- `hash.to_hex ((s seq))` -> `seq` - needs bytes 0..255
- `hash.from_hex ((s seq))` -> `(opt seq)`
- `hash.to_base64 ((s seq))` -> `seq` - needs bytes 0..255
- `hash.from_base64 ((s seq))` -> `(opt seq)`

`(use std/json)`
```shape
(data Value (Null) (Bool (on bool)) (Int (value int)) (Number (source seq))
            (Text (text seq)) (List (items seq)) (Object (members (map seq int))))
(data Doc (Doc (nodes (seq Value))))   ; a flat tree: items and members hold node indexes; the root is the LAST node
```
- `json.read ((s seq))` -> `(res json.Doc)`
- `json.write ((doc json.Doc))` -> `seq` - compact, names sorted
- `json.member ((doc json.Doc) (index int) (key seq))` -> `(opt int)` - node index of a member of object node `index`; needs 0<=index<len nodes

`(use std/web)` - `(data Call (Call (method seq) (path seq) (query seq) (body seq)))`

- `web.read ((s seq))` -> `(opt web.Call)` - from a request's bytes; nothing is percent-decoded yet
- `web.value ((pairs seq) (name seq))` -> `(opt seq)` - first value of `name` in a query or form body, decoded; needs name not empty
- `web.decode ((s seq))` -> `(opt seq)`
- `web.page ((html seq))` -> `seq` - 200 html
- `web.plain ((s seq))` -> `seq` - 200 text
- `web.json ((written seq))` -> `seq` - 200 json
- `web.failure ((code int) (what seq))` -> `seq` - needs code 400..599
- `web.escape ((s seq))` -> `seq` - for HTML text and quoted attributes
```mlt
(use std/json)
(use std/money)
(fn main () int
  (ensures true)
  (match (json.read "{\22total\22:1000}")
    ((Ok doc)
      (match (json.member doc (- (len (get doc nodes)) 1) "total")
        ((Some i)
          (match (at (get doc nodes) i)
            ((json.Null) -1) ((json.Bool _) -1)
            ((json.Int n) (get (money.tax (money.Money (units n)) 700) units))
            ((json.Number _) -1)
            ((json.Text _) -1) ((json.List _) -1) ((json.Object _) -1)))
        ((None) -1)))
    ((Err _) -2)))
```
```out
value 70
```
## 11. Outside actions

A function touches the outside only through a **capability** parameter, so its header says everything it can do. Capability types: `files` `clock` `random` `net` `post` `store` `gate` `term`. A capability can only be: written after `do`, passed on to a parameter of the same type, narrowed, or given to `acted` or `failed` in a test. It cannot be stored, returned or bound with `let`. `actor` is who is responsible; get one from `(do gate actor NAME)` (NAME not empty) and read its name with `(get who name)`. No `do` in `requires`/`ensures`.

`(do CAP VERB args...)`:

| Capability | Verb and arguments | Result | Err codes |
|---|---|---|---|
| files | `read PATH` | `(res raw)` | 1 3 |
| files | `list PATH` (`""` is the root; folders end in `/`) | `(res (seq seq))` | 1 3 |
| files | `create ACTOR PATH BYTES` | `(res int)` | 2 3 |
| files | `replace ACTOR PATH BYTES` | `(res int)` | 1 3 |
| clock | `now` | int, ms since 1970 UTC | |
| random | `bytes COUNT` | seq | |
| net | `fetch ACTOR URL BYTES WAIT_MS` | `(res raw)` | 1 3 4 |
| post | `reply ID BYTES` | bool (true if the request was still waiting) | |
| post | `ask ACTOR TAG URL BYTES WAIT_MS` | TAG; the answer arrives later as `Answer` | |
| store | `append ACTOR TOPIC BYTES` | `(res int)` entry number | |
| store | `save ACTOR BYTES` (state snapshot) | `(res int)` | |
| store | `erase ACTOR NO` | `(res int)` | 1 |
| store | `read FROM COUNT` (entries are numbered from 1) | `(res (seq Entry))`; fewer or none when there are not COUNT, so `(do db read 1 0)` on an empty store is `Ok` of an empty row | |
| store | `size` / `saved` | int | |
| gate | `actor NAME` | actor | |
| term | `line ACTOR`: the next line of standard input, without its line feed | `(res raw)`; Err 1 at the end of input | 1 5 |
| term | `say ACTOR BYTES`: writes exactly BYTES to standard output, at once; add `\0a` yourself | `(res int)` number of bytes | |

Err codes: 1 not found, 2 already there, 3 not allowed, 4 timed out, 5 no room, 6 cut off. Every `res` verb can give 3, 5, 6.

`(narrow CAP "dir/")` (files, net only) gives a smaller capability; the text is a literal or constant ending in `/`, for net a full `"https://host/"` prefix.

`term` is for a `main` that talks with a person: at most one, never in `start` or `turn`. A line longer than 1048576 bytes is Err 5 and is passed over whole; a carriage return stays in the line; a last line without a line feed counts. What was said stays said, also when the program stops or ends with `Err` afterwards. The journal is written after `main` ends, so do not say "saved": only exit code 0 tells it.

Predeclared, no prefix:
```shape
(data Entry (Added (no int) (time int) (who seq) (from seq) (topic seq) (body raw))
            (Saved (no int) (time int) (who seq) (body raw))
            (Erased (no int) (time int) (who seq)))
(data Event (Request (id int) (body raw))
            (Answer (tag int) (body (res raw)))
            (Tick (now int)))
```
Do actions in order with `let` steps. An action whose result you must inspect goes in `match` or `try`.

A `main` with capabilities returns `(res int)`: `Ok` exits 0 and prints nothing itself; `Err` prints `what` and exits 2. Bytes read from outside are `raw`: `check` them.
```mlt test
(fn copy ((src files) (dst files) (by actor) (name seq)) (res int)
  (ensures true)
  (try got (do src read name))
  (check s got (<= (len s) 1000000)
    (do dst create by name s)
    (Err int (Fault (code 100) (what "too large")))))
(fn main ((disk files) (by actor)) (res int) (ensures true)
  (copy (narrow disk "in/") (narrow disk "out/") by "a.txt"))
(test copies ((disk (fake files (mput (empty (map seq seq)) "in/a.txt" "hello"))))
  (match (main disk (fake actor "mali"))
    ((Ok n) (and (= n 5) (= (compare (at (acted disk) 0) "create mali out/a.txt hello") 0)))
    ((Err _) false)))
(test missing ((disk (fake files (empty (map seq seq)))))
  (match (main disk (fake actor "mali"))
    ((Ok _) false)
    ((Err f) (and (= (get f code) 1) (= (len (acted disk)) 0)))))
```
```out
pass 2 tests, 3 faults
```
## 12. Tests, services, web pages

`(test NAME ((x (fake KIND E...)) ...) BOOL)`. The list may be empty: `(test t () BOOL)`. A test passes when it gives true. Tests are not run by a normal run. Fakes:

| Fake | Behaviour |
|---|---|
| `(fake files M)` / `(fake net M)` | M is `(map seq seq)`: path or URL to bytes; missing is Err 1 |
| `(fake clock T)` / `(fake random SEED)` | T, then T+1 ...; deterministic bytes |
| `(fake store)` / `(fake post)` / `(fake gate)` | empty journal (time 0); every id waits; actors by name |
| `(fake term BYTES)` | BYTES is all that will be typed, as `"60\0ano\0a"`; what was said is in `(acted x)`: `"say mali hello"`, `"line mali"` |
| `(fake raw BYTES)` / `(fake actor NAME)` | build an input or an actor inside the test |

`(acted x)` is `(seq seq)`: one line per successful acting verb and true `reply` done through that one fake (`(acted db)` has no replies; `(acted out)` has only post verbs), as `"reply 1 200 text\0asaved"` or `"append guest note milk"` (verb, then arguments, actor as name). `(stopped E)` is true when E stops.

`--test` reruns each test making every `res` action (and every journal commit) fail once with code 6. **The program must not stop** in a rerun, so handle every Err, and never put `ensures` that assumes success.

Without the reference runner: `./mt < joined.mlt > t && chmod +x t && ./t` (`compiler/build.sh` makes `mt`, section 17) prints the same lines with the same exit code. Only where a test stops, or is false and names a constant, the report is shorter: `what:` and `where:`, without `, called from ...`, `why:`, `want:` and `fix:`.

- A test without `failed`: its value is ignored in the reruns, and a stop in the test body itself, such as `(at (acted db) 0)`, is forgiven; a false `requires` of a function it calls is not. It cannot notice a wrong state after a failure.
- `(failed x)` is true when an action through fake `x` was made to fail earlier in this run (a journal commit counts for the store). A test with `failed` in it must be true in **every** rerun, and nothing is forgiven; ask `failed` for each fake whose actions can fail. Only if `start` returns a plain STATE and its commit fails does the rerun end there without a fault.

Use `failed` in every test of a program that changes state. Pattern: `(let before ...) (let after ...) (if (failed db) WHAT-MUST-HOLD-AFTER-A-FAILURE NORMAL-CHECK)`. Write it after the action. In the failure branch check everything the program must **not** have done, not only the state:

- the state is the old one; start from a state that is not empty, or a reset to zero looks right;
- `(= (len (acted db)) 0)`: nothing else was written after the failure (count what earlier turns wrote);
- `(not (do out reply 1 "500 text\0ax"))`: request 1 was answered (a second reply gives false);
- the reply does not claim success. When the failure is the commit, the whole turn is dropped: old state, and no reply in `(acted out)`, because the system has answered; so check `(len (acted out))` before `at`.
- When a call gives `res`, `((Err _) (failed db))` alone says only that an Err was expected; add what must not exist: `((Err _) (and (failed db) (= (len (acted db)) 0)))`.

`failed` looks at the whole run so far. With two turns that write, a failure in the first one also takes the branch after the second. Ask between them: `(let early (failed db))` after the first turn, then `(if early ONLY-THE-SECOND-COUNTED (if (failed db) ONLY-THE-FIRST-COUNTED BOTH-COUNTED))`. One writing turn per test is simpler.

This program keeps a name although the append failed. The report names the action that was made to fail:
```mlt test
(fn keep ((names (seq seq)) (name seq) (db store) (who actor)) (seq seq)
  (ensures true)
  (match (do db append who "name" name)
    ((Ok _) (push names name))
    ((Err _) (push names name))))
(test keeps ((db (fake store)))
  (let after (keep (empty (seq seq)) "mali" db (fake actor "m")))
  (if (failed db) (= (len after) 0) (= (len after) 1)))
(fn main () int (ensures true) 0)
```
```out
fail 1 of 1 tests, 1 faults
test keeps when this fails: append at 3:10
what: test-false
where: 7:3 keeps test
why: the condition is false; it uses no names
want: true
fix: the test, or what it calls
```
Both arms of the `match` push; `((Err _) names)` is right.

A **service** has `start` and `turn` and no `main`:
```shape
(fn start ((db store)) STATE ...)                    ; or (res STATE); no post, no actor
(fn turn ((st STATE) (ev Event) (db store) (g gate) (out post)) STATE ...)   ; no files, no net
```
Only a test may call `turn`, `start` of a service, or a `main` with capabilities. No other function, in any file, may be named `turn`; `start` is an ordinary name only in a program without `turn`.

One `turn` handles one event and is all-or-nothing: `append`, `save`, `erase`, `reply`, `ask` take effect when the turn ends well. A turn that stops is discarded and the caller gets 500. A request body is `METHOD SP PATH LF content`. A reply must be `CODE SP TYPE LF content` with CODE 200..599 and TYPE `html text json css js svg png`; anything else stops the turn. Change nothing on `GET`.
```mlt test
(data State (State (count int)))
(fn start ((db store)) State (ensures true)
  (State (count (do db size))))
(fn turn ((st State) (ev Event) (db store) (g gate) (out post)) State
  (ensures (>= (get result count) (get st count)))
  (match ev
    ((Request id body)
      (check s body (< (len s) 1000)
        (match (do db append (do g actor "guest") "note" s)
          ((Ok _)
            (let sent (do out reply id "200 text\0asaved"))
            (with st (count (+ (get st count) 1))))
          ((Err _)
            (let sent (do out reply id "500 text\0anot saved"))
            st))
        (let sent (do out reply id "400 text\0atoo long") st)))
    ((Answer _ _) st)
    ((Tick _) st)))
(test one_note ((db (fake store)) (g (fake gate)) (out (fake post)))
  (let before (start db))
  (let a (turn before (Request (id 1) (body (fake raw "POST /\0amilk"))) db g out))
  (if (failed db)
    (and (= (get a count) (get before count))
         (= (len (acted db)) 0)
         (not (do out reply 1 "500 text\0ax"))
         (or (= (len (acted out)) 0)
             (= (compare (at (acted out) 0) "reply 1 500 text\0anot saved") 0)))
    (and (= (get a count) 1)
         (= (compare (at (acted out) 0) "reply 1 200 text\0asaved") 0))))
```
```out
pass 1 tests, 2 faults
```
A service that rebuilds its state from the journal does it in `start` with `(do db read 1 (do db size))` and a loop that matches `Added`, `Saved`, `Erased`. For web pages use `std/web`: `read` the request, dispatch on `method` and `path`, answer with `page`/`plain`/`json`/`failure`, and pass every outside text through `web.escape`.
```mlt test
(use std/text)
(use std/web)
(data State (State (hits int)))
(fn start ((db store)) State (ensures true) (State (hits 0)))
(fn answer ((bytes seq)) seq
  (ensures true)
  (match (web.read bytes)
    ((Some c)
      (if (= (compare (get c path) "/hello") 0)
        (match (web.value (get c query) "name")
          ((Some n) (web.page (text.append "<p>hi " (web.escape n))))
          ((None) (web.failure 400 "no name")))
        (web.failure 404 "no such page")))
    ((None) (web.failure 400 "bad request"))))
(fn turn ((st State) (ev Event) (out post)) State
  (ensures true)
  (match ev
    ((Request id body)
      (check s body true
        (let sent (do out reply id (answer s)) st)
        st))
    ((Answer _ _) st)
    ((Tick _) st)))
(test greets ((db (fake store)) (out (fake post)))
  (let st (turn (start db) (Request (id 1) (body (fake raw "GET /hello?name=%3Cb\0a"))) out))
  (= (compare (at (acted out) 0) "reply 1 200 html\0a<p>hi &lt;b") 0))
```
```out
pass 1 tests, 0 faults
```
## 13. Running with grants

Nothing is given unless granted, one `--grant NAME=VALUE` per parameter name of `main`, or of `start` and `turn` together. A missing one means the program does not start (`limit`, exit 3).

| Parameter type | VALUE |
|---|---|
| files | existing folder; also pass `--log FILE` outside it when `create` or `replace` stands anywhere in the joined program outside its tests, called or not |
| store | journal file (created, with a `.lock` file beside it that stays; one program at a time) |
| clock, random, gate, term | the word itself: `t=clock`, `me=term` |
| actor | a non-empty name |
| net | `https://host/` or `http://host:port/` (repeatable) |
| post | port on 127.0.0.1 (0 = any); extra URL grants allow `ask` |
```sh
python3 core/ref.py --grant db=/tmp/notes --grant g=gate --grant out=8080 app.mlt   # prints: ready 127.0.0.1:8080
curl -d milk http://127.0.0.1:8080/
```
A POST or PUT without `Content-Length` (also a chunked one) gets 411 before the program sees it. `out=0` picks a free port; the `ready` line prints it. Options: `--tick MS` sends `Tick`, `--wait MS`, `--most BYTES`. Ctrl-C stops a service.
```mlt grant=disk=@box,by=mali
(fn main ((disk files) (by actor)) (res int) (ensures true)
  (try n (do disk create by "note.txt" "hi"))
  (try got (do disk read "note.txt"))
  (check s got (= (len s) n) (Err int (Fault (code 100) (what "short file"))))
  (Ok n))
```
```out
```
A program that asks and answers until the input ends (here from a file; at a keyboard each question is seen before its answer is typed):
```mlt grant=me=term,by=mali
(use std/text)
(fn reply ((s seq)) seq
  (ensures true)
  (match (text.to_int s)
    ((Some n) (if (and (>= n 0) (<= n 1000000)) (text.append (text.from_int (* n 2)) "\0a") "too big\0a"))
    ((None) "a number, please\0a")))
(fn main ((me term) (by actor)) (res int) (ensures true)
  (loop round 1 1000 ((said 0))
    (try n (do me say by "number? "))
    (let got (do me line by))
    (done (match got ((Ok _) false) ((Err f) (= (get f code) 1))) (Ok said))
    (try typed got)
    (try m (do me say by (check s typed true (reply s) "")))
    (next (+ said (+ n m)))
    (Ok said)))
(test doubles ((me (fake term "21\0a")))
  (match (main me (fake actor "mali"))
    ((Ok _) (= (compare (at (acted me) 2) "say mali 42\0a") 0))
    ((Err _) (failed me))))
```
```in
21
สอง
```
```out
number? 42
number? a number, please
number? 
```
```mlt
(fn main ((by actor)) (res int) (ensures true)
  (Err int (Fault (code 100) (what (get by name)))))
```
```out
limit
what: direct-run-not-supported
exit 3
```
## 14. Reading a report
```shape
reject | stop
what:  a fixed word
where: line:column function part[, called from line:column caller]   (PATH:line:column with several files)
why:   what was found; for stop, the values of the names in the failing expression
want:  what the rule needs
fix:   where to edit, sometimes the exact shape: write (Line (qty E) (price E)) at 3:37
```
`reject` = fix the text; only the first fault is reported, so run again. `stop` = the text is legal but a value broke a rule: fix logic or guard it. `part` is `parameters`, `result type`, `requires N`, `ensures N` or `body`. An executable of the native compiler prints only `stop`, `what:` and `where:`, without `called from`; for the values and the callers run the same program with `core/ref.py`.

## 15. The mistakes that happen most

**1. No `ensures`**
```mlt
(fn main () int 1)
```
```out
reject
what: no-ensures
where: 1:1 main
why: main has no ensures
want: at least one (ensures E) before the body
fix: add (ensures E) before the body; (ensures true) if nothing can be promised
```
Right:
```mlt
(fn main () int (ensures true) 1)
```
```out
value 1
```
**2. A comment**
```mlt
(fn main () int (ensures true) (+ 1 2) ; add)
```
```out
reject
what: bad-form
where: 1:32 main conditions
why: (+ 1 2)
want: (requires E) or (ensures E) before the body; the body is steps such as (let NAME E), then one last expression
fix: the text at 1:32
```
Right:
```mlt
(note "add")
(fn main () int (ensures true) (+ 1 2))
```
```out
value 3
```
**3. `if` without else**
```mlt
(fn main () int (ensures true) (if true 1))
```
```out
reject
what: wrong-count
where: 1:32 main body
why: if has 2 parts after it
want: an odd number of parts after if, at least 3: (if C A ... ELSE), each one expression; the final ELSE is missing
fix: add the final ELSE, the value when no condition is true, as the last part of the if at 1:32
```
Right:
```mlt
(fn main () int (ensures true) (if true 1 0))
```
```out
value 1
```
**4. Three operands**
```mlt
(fn main () int (ensures true) (+ 1 2 3))
```
```out
reject
what: wrong-count
where: 1:32 main body
why: + has 3 parts after it
want: 2 parts after +
fix: the text at 1:32
```
Right:
```mlt
(fn main () int (ensures true) (+ (+ 1 2) 3))
```
```out
value 6
```
**5. `=` on text**
```mlt
(fn main () int (ensures true) (if (= "a" "a") 1 0))
```
```out
reject
what: wrong-type
where: 1:39 main body
why: "a" is seq
want: int or bool for =; other types without raw are compared as (= (compare A B) 0)
fix: the text at 1:39
```
Right:
```mlt
(fn main () int (ensures true) (if (= (compare "a" "a") 0) 1 0))
```
```out
value 1
```
**6. `hi` is inclusive**
```mlt
(fn main () int (ensures true)
  (loop i 0 (len "ab") ((sum 0))
    (next (+ sum (at "ab" i)))))
```
```out
stop
what: index-outside
where: 3:18 main body
why: index 2, len 2; i = 2
want: an index from 0 to len - 1
fix: the expression at 3:18
exit 0
```
Right:
```mlt
(fn main () int (ensures true)
  (loop i 0 (- (len "ab") 1) ((sum 0))
    (next (+ sum (at "ab" i)))))
```
```out
value 195
```
**7. `next` inside `if`**
```mlt
(fn main () int (ensures true) (loop i 1 3 ((s 0)) (if (> i 1) (next (+ s i)) (next s))))
```
```out
reject
what: bad-form
where: 1:52 main body
why: (if (> i 1) (next (+ s i)) (next s))
want: the steps of a loop: (let NAME E), (done C E), (try NAME E) or (check NAME RAW COND ELSE), then (next E)
fix: put the if inside (next E) as the value of one E, or leave the loop with (done C E) before next
```
Right:
```mlt
(fn main () int (ensures true) (loop i 1 3 ((s 0)) (next (if (> i 1) (+ s i) s))))
```
```out
value 5
```
**8. `(seq int)`**
```mlt
(fn main () int (ensures true) (len (empty (seq int))))
```
```out
reject
what: bad-form
where: 1:37 main body
why: (empty (seq int))
want: a text of no characters, the one way to write the empty row of int
fix: write "" at 1:37
```
Right:
```mlt
(fn main () int (ensures true) (len ""))
```
```out
value 0
```
**9. A case without parentheses**
```mlt
(data P (Cash) (Card))
(fn main () int (ensures true) (match Cash ((Cash) 1) ((Card) 2)))
```
```out
reject
what: unknown-name
where: 2:39 main body
why: Cash is a case, not a value by itself
want: (Cash)
fix: write (Cash) at 2:39
```
Right:
```mlt
(data P (Cash) (Card))
(fn main () int (ensures true) (match (Cash) ((Cash) 1) ((Card) 2)))
```
```out
value 1
```
**10. Not every case**
```mlt
(data P (Cash) (Card))
(fn main () int (ensures true) (match (Cash) ((Cash) 1)))
```
```out
reject
what: missing-case
where: 2:32 main body
why: Card is missing
want: every case of P once, in any order, and no other
fix: write (match E ((Cash) E) ((Card) E)) at 2:32
```
Right:
```mlt
(data P (Cash) (Card))
(fn main () int (ensures true) (match (Cash) ((Cash) 1) ((Card) 2)))
```
```out
value 1
```
**11. Calling a function written below**
```mlt
(fn main () int (ensures true) (one))
(fn one () int (ensures true) 1)
```
```out
reject
what: unknown-function
where: 1:33 main body
why: one is this function or is declared later; only earlier functions can be called
want: a function or case declared earlier in the file
fix: the text at 1:33
```
Right:
```mlt
(fn one () int (ensures true) 1)
(fn main () int (ensures true) (one))
```
```out
value 1
```
**12. `\n` in text**
```mlt
(fn main () int (ensures true) (len "a\n"))
```
```out
reject
what: bad-text
where: 1:39
why: the text opened at 1:37 contains \n"
want: " then characters 32..126 except " and \, visible characters above 127, or \hh (two of 0-9 a-f) for any other byte, then " and a space, bracket or line end
fix: the text at 1:39
```
Right:
```mlt
(fn main () int (ensures true) (len "a\0a"))
```
```out
value 2
```
**13. Reading `raw` directly** (and `s` does not exist in the else part of `check`, so that part is `""` or `refuse`)
```mlt
(fn main ((in raw)) seq (ensures true)
  (push in 10))
```
```out
reject
what: wrong-type
where: 2:9 main body
why: in is raw
want: seq or (seq T) for push
fix: the text at 2:9
```
Right:
```mlt
(fn main ((in raw)) seq (ensures true)
  (check s in true (push s 10) ""))
```
```out

```
**14. An ignored `res`**
```mlt
(fn one () (res int) (ensures true) (Ok 1))
(fn main () int (ensures true) (let r (one)) 0)
```
```out
reject
what: unused-result
where: 2:37 main body
why: r is (res int) and is never used
want: match or try on it; to go on after a failure write the case ((Err _) E)
fix: the text at 2:37
```
Right:
```mlt
(fn one () (res int) (ensures true) (Ok 1))
(fn main () int (ensures true) (match (one) ((Ok n) n) ((Err _) 0)))
```
```out
value 1
```
## 16. What is not there

| Missing | Write instead |
|---|---|
| recursion, mutual calls | bounded `loop` with an explicit stack |
| generics | one function per concrete type |
| closures, function values, lambdas | a `data` with one case per operation, then `match` |
| exceptions, `throw`, `return` | `(res T)`; the steps `(done c e)` and `(try NAME e)` |
| floats, decimals | int in the smallest unit, `muldiv` |
| mutation, assignment | new value: `set`, `with`, `mput`, loop accumulators |
| statement sequence | steps in a row |
| `else if` chains, `switch`, default arm | `(if c1 a1 c2 a2 ... b)`, or `(done c e)` steps; `match` with every case |
| `null` | `(opt T)` |
| comments | `(note "...")` before a declaration |
| string `+`, formatting, interpolation | `push` loop, `std/text` |
| `break`, `continue`, `while` | a `done` step; an `if` inside `next` |
| unary minus of a name | `(- 0 x)` |
| tuples, multiple returns | a `data` type |

## 17. Where programs run

- **Reference runner** (`core/ref.py`): everything in this manual; `par` runs one element after another.
- **Native compiler** (`compiler/compiler.mlt`, macOS ARM64): data types, rows, `map`, text and several files (join first), including all of `std`. Storage is given back while the program runs. It checks capabilities, `test` and services by all rules and leaves the tests out of the executable; `mt`, made beside it, makes the executable that runs them (section 13). A `main` that takes `files`, `store`, `clock`, `random`, `net`, `term` and actors compiles, and so does a service (`start` and `turn`). For `fetch` and `ask` the executable starts `/usr/bin/curl` of the system, one process for each call, so DEST can be seen in the list of processes: put a secret in BYTES, not in DEST. Ctrl-C, SIGTERM and SIGHUP end that process with the program; after SIGKILL it can go on until WAIT is over. At most 64 `ask` are under way at once, the rest waits in line and its WAIT starts when it is sent. A `main` that takes `gate` gets `limit`, exit 2; run it with `core/ref.py`. `par` uses the cores of the machine when the work is big enough (section 18), also in a service. Build it once, then feed it a program; it writes the executable to stdout:
```sh
compiler/build.sh      # makes ./mc, ./mt and ./mw from the seed, in a few seconds
./mc < joined.mlt > app && chmod +x app && ./app   # a reject: the reason on stderr, exit 2
./app --grant disk=/tmp/box --grant by=mali --log /tmp/box.log   # when main has capabilities; --log only if it can create or replace files
./app --grant db=/tmp/notes --grant g=gate --grant out=8080      # when it is a service; prints: ready 127.0.0.1:8080
```
  Such an executable takes `--grant NAME=VALUE` and `--log FILE` as in section 13, with the same reports and exit codes; a service also `--tick`, `--wait` and `--most`. Its journals (`store` and `--log`) are those of `ref.py`: either can open what the other wrote. After a stop any executable prints `stop` (to stdout when `main` takes no `raw` and no capability, else to stderr), then to stderr the lines `what:` and `where:` of section 14. In a service that drops the round, as with `ref.py`: the request gets 500, the state and the journal stay, and the service goes on. It holds 64 connections at a time; more of them wait until one ends, at most `--wait` for a silent one.
- **Windows** (x86-64): `./mw < joined.mlt > app.exe` makes the program for Windows; nothing has to be installed there. The same meaning, reports, exit codes and journals. A `main` may take `files`, `store`, `clock`, `random`, `term` and actors, with `--grant` and `--log` as above; a service runs there too, and Ctrl-C, Ctrl-Break or closing its window end it as `SIGTERM` does; `par`, `net` and `ask` get `limit`, exit 2. Names that Windows reads as something else (`con.txt`, `a:b`, a dot or space at the end) are `Err` 3; a journal must be on a disk of the machine itself, not on a network share. A console shows and takes UTF-8 text right whatever its code page is. Tests still run on macOS only (`mt`).
- **Seed** (`seed/`, the hand-written first compiler): only the core of numbers and, from seed06, text, rows and input/output; no `data`, `match`, `const`, several files or anything later.

When `mc` refuses a program it prints the report of section 14 to stderr, exit 2, the same bytes as `ref.py`, and nothing to stdout. It reports one fault at a time: fix it, then run `mc` again. `limit`, exit 2, is no fault: the program is right, but too large for the compiler (one function of more than 1 MB of code, or more than about 128 MB in all) or it has a `main` with `gate`. To judge a program without making an executable, build `tools/explain.mlt` with `mc`: the same report, or `accepted`, exit 0.

Programs that must compile natively have a `main` without capabilities, or with only `files`, `store`, `clock`, `random`, `net`, `term` and actors; or they are services.

## 18. Parallel work: par

`(par NAME lo hi e)` computes `e` for every NAME from `lo` to `hi` (both included) and gives the row of the results in the order of NAME, never the order of finishing. `e` of type T gives `(seq T)`; int gives `seq`. `hi` < `lo` gives the empty row. The machine may use several cores; the program cannot ask how many, and the result is the same with one.

Sum of the primes below 1000, in 4 parts:
```mlt
(note "The sum of the primes from a to b.")
(fn primes_sum ((a int) (b int)) int
  (requires (>= a 2))
  (ensures (>= result 0))
  (loop n a b ((sum 0))
    (let prime (loop d 2 n ((p true))
        (done (> (* d d) n) true)
        (done (= (% n d) 0) false)
        (next p)))
    (next (if prime (+ sum n) sum))))
(note "The sum of the primes below n, worked out in parts pieces that may run at the same time.")
(fn primes_below ((n int) (parts int)) int
  (requires (and (>= n 2) (>= parts 1)))
  (ensures (>= result 0))
  (let size (+ (/ (- n 2) parts) 1))
  (let sums (par k 0 (- parts 1)
      (let from (+ 2 (* k size)))
      (let to (+ from (- size 1)))
      (primes_sum from (if (< to n) to (- n 1)))))
  (loop i 0 (- (len sums) 1) ((all 0))
    (next (+ all (at sums i)))))
(fn main () int (ensures true) (primes_below 1000 4))
```
```out
value 76127
```
The pattern is always this: `par` over the pieces, then a `loop` that joins the row.

- **When it pays:** cut the work into about 30 to 250 pieces of 0.1 milliseconds or more each. Pieces of equal size are not needed, but one huge piece decides the total time.
- **What an executable does** (measured on one machine with 4 fast and 6 slower cores): it computes the first pieces alone and starts one process for each core when the rest looks longer than 1 millisecond, because starting them costs about 0.7. So a small `par` is about as fast as the `loop`, and the first piece always runs alone: **a `par` of two pieces is never faster**, 10 equal pieces of 25 ms ran 3 times as fast, 40 pieces of 6 ms 3.7 times. The primes below 5,000,000 took 515 ms with a `loop`, 109 ms in 32 pieces and 103 ms in 256.
- **Results are copied back.** Numbers and short values cost next to nothing. A piece whose work is only to build a big row gains nothing (64 rows of 100,000 numbers: 15 ms both ways), 64 maps of 20,000 entries were 1.5 times as fast. Give back sums and small rows, not all the data.
- A `par` over single additions costs more than it saves (10,000,000 elements: 25 ms with `loop`, 60 with `par`): use `loop`. A `par` inside the `e` of another, also in a function that `e` calls, runs one after another: put the `par` outside.
- `e` sees outer names but cannot change them, and one element cannot see another. If a step needs the result of the step before, it is a `loop`.
- Several elements stop: the stop of the smallest NAME is reported, as if they were computed one after another. Contracts are checked as always.
- **No actions in `e`:** no `do`, `narrow`, capability or `actor` in any way, not even `(get who name)`; in tests no `fake` `acted` `stopped` `failed`. Take what you need before with `let`, act on the row after. `raw` values and `check` are fine.
- A service round (`turn`) may use `par`: compute the row, then `reply` and `append` with it. The time limit of a round counts the time spent in `par`.
- `next`/`done` in `e` belong only to a loop that is itself inside `e`.

```mlt
(fn main ((db store)) (res int) (ensures true)
  (let sizes (par i 1 3 (+ i (do db size))))
  (Ok (len sizes)))
```
```out
reject
what: action-in-par
where: 2:30 main body
why: do acts on the world outside, and this is inside a par
want: only values with no actor and no capability inside the E of par; act before the par, or on the row it gives
fix: the text at 2:30
```
Right: `(let n (do db size))` as a step, then `(par i 1 3 (+ i n))`.

## 19. The one layout: tools/format.mlt

`python3 core/ref.py --in app.mlt tools/format.mlt > new.mlt` writes the program in its one form and layout (or build it with `mc`: 1 MB in well under a second). The program means the same. There are no options. Besides spaces and line ends it changes three things, which also converts programs written in the older, nested form:

- Where a block may stand, a `let` or `try` that is the last part and has its rest inside it becomes a step, and its rest follows it: `(let a 1 (let b 2 (+ a b)))` becomes `(let a 1) (let b 2) (+ a b)`. `try` only where the step is allowed (section 6). The same for `let`, `done` and `try` among the steps of a loop. Elsewhere, in a branch of `if` or an argument, `let` and `try` keep their rest inside, and that rest is a block. An `if` never becomes a `done`, an `if` inside the last part of another is never joined with it or taken apart, and a `check` with five parts never one with four: that choice is yours.
- `(and a (and b c))` becomes `(and a b c)`, and the same for `or`. An `and` that is not the last part of the other stays.
- `)` left over after a complete declaration disappear.

The order of fields and arms stays as you wrote it. The layout:

1. A form that ends within the first 100 characters of its line stands on one line. A Thai vowel or tone mark above or below is a character too. Closing brackets that follow the form count. A form with a step in it never does: each step, and what follows it, has a line of its own. Nor does an `if` with several ways: each way (a condition and its value) has a line of its own, and so has the last value.
2. A longer form is broken: its first parts stay on its line, each other part gets a line of its own, 2 spaces further in. What may stay:
   `fn` name, parameters, result type; `let` `try` name and value; `loop` up to the accumulators; `par` `check` the 3 parts before the body; `test` name and fakes; `const` name and value; `match` the value; `data` the name (and a single case); `if` `done` the condition and the next part; a match arm only its pattern; a row `(seq T a b)` the type; any other form as many parts as fit. `requires` always starts a line.
3. The first part that does not fit starts a line, and so do all after it. Only a part that is too long for a line of its own may start on the line of its parent and be broken there: any part named in rule 2 except the second of `if` `done`; for any other form just its first part (a word or text in such a place always stays). It starts there only after at most 50 characters. Its own parts then stand 2 further in than its parent's, or level with them when it is the last part.
   In an `if` with several ways a value that does not fit behind its condition gets a line of its own, 2 further in than the conditions.
4. Chains do not move right: when the third part of a broken `let` `try` `if` `done` is its last and is one of these four again, it starts below its parent, in the same column. The same for `and` in `and` and `or` in `or`.
5. No line is indented by more than 60 spaces, however deep the program is.
6. One empty line between top-level forms, but none after a `note`, and none between two forms of one line (unless a note comes between).

A text that never closes, holds a tab or line end, has a `\5c` without two hex digits or touches the next word, and brackets that do not pair up, are refused with exit 2 and a place, such as `4:1 this ( is never closed`. Lines count from the top of the input, also in a joined program. Everything else is left to the compiler, except that a `(file PATH)` in a wrong place gets the line of its own that it needs.
```mlt format
(const LOW 10) (const HIGH 20)
(note "None when the row has no number between LOW and HIGH.")
(fn first_between ((row seq)) (opt int) (ensures (match result ((Some n) (and (> n LOW) (< n HIGH))) ((None) true)))
      (loop i 0 (- (len row) 1) ((none (None int)))
  (let n (at row i) (let is_between (and (> n LOW) (and (< n HIGH) (!= n 0))) (done is_between (Some n) (next none))))))))
(fn main () int (ensures true) (match (first_between "\05\0c") ((Some n) n) ((None) 0)))
```
```out
(const LOW 10)
(const HIGH 20)

(note "None when the row has no number between LOW and HIGH.")
(fn first_between ((row seq)) (opt int)
  (ensures (match result ((Some n) (and (> n LOW) (< n HIGH))) ((None) true)))
  (loop i 0 (- (len row) 1) ((none (None int)))
    (let n (at row i))
    (let is_between (and (> n LOW) (< n HIGH) (!= n 0)))
    (done is_between (Some n))
    (next none)))

(fn main () int (ensures true) (match (first_between "\05\0c") ((Some n) n) ((None) 0)))
```
A row that does not fit on its line has one value per line:
```mlt format
(const PRICES (seq (seq seq) (seq seq "a very long name of a thing for sale" "another long name") (seq seq "small")))
(fn main ((in raw)) seq (ensures true) (check s in (> (len s) 0) "") (push s (len PRICES)))
```
```out
(const PRICES (seq (seq seq)
  (seq seq "a very long name of a thing for sale" "another long name")
  (seq seq "small")))

(fn main ((in raw)) seq
  (ensures true)
  (check s in (> (len s) 0) "")
  (push s (len PRICES)))
```
