# Malet on one page

`.mlt`, prefix code. No comments, recursion, floats, mutation, `while`, `return`.

## Run

```sh
python3 core/ref.py app.mlt   # tests: ref.py --test app.mlt
python3 core/ref.py --root . app > all.mlt   # if `use`; then all.mlt
compiler/build.sh   # makes ./mc ./mt, and ./mw: the same as ./mc for a Windows .exe
./mc < all.mlt > app && chmod +x app && ./app
./mt < all.mlt > t && chmod +x t && ./t   # tests
```
Grant each capability/actor parameter as `--grant PARAM=VALUE`: `me=term by=ann g=gate db=FILE disk=DIR out=PORT`; if the program creates or replaces files, also `--log FILE` outside DIR. Same for the compiled one. On a reject `mc` gives the reason, as `ref.py` does.

## Shape

`(fn NAME ((ARG TYPE) ...) RESULT (requires B)... (ensures B)... STEP... LAST)`: one `ensures` or more (`true` will do; sees `result`). Call only functions above; `main` last.
Steps: `(let x e)`; `(done c value)` ends early; `(try x e)` takes Ok or ends with Err; `(check s raw c else)` makes raw a `seq` s, or ends with else. As argument, branch or `let` value: `(check s raw c then else)`. Steps only in bodies, tests, loops, match arms; `done`/`try`/`check` only where ending there ends the function, test or loop. No new local may repeat a visible name.

## Types

`int`, `bool`, `seq` (ints; all text, UTF-8), `raw` (outside input, unreadable until `check`), `(seq T)` (never `(seq int)`), `(map K V)`, `(opt T)`, `(res T)`.
`-7` `0xff` `"a\0a"` (only `\hh` escapes) `(seq T a b c)` as `(seq int 1 2)` `""` `(empty (seq Item))` `(empty (map seq int))`
```shape
(data Item (Item (name seq) (qty int) (requires (>= qty 0))))
(data Pay (Cash) (Card (fee int)))
(Item (name "tea") (qty 2)) (get it qty) (with it (qty 3))   ; get, with: one-case types
(match p ((Cash) 0) ((Card f) f))       ; all cases; `_` skips
(Some x) (None T) (Ok x) (Err T (Fault (code 100) (what "bad")))  ; T: Some/Ok type
```
A named `res` must be used. Comment: `(note "text")` before a declaration.

## Loops

`(loop i lo hi ((acc init) ...) STEP ... (next e ...) FINAL)`: **hi included**. STEP: `let done try check` only; `if`/`match` go inside `next`, not around it. Value: FINAL, else first acc; `done` gives its own.

## Verbs

| Verb, args | |
|---|---|
| `+ - * / % < <= > >=` a b | exactly two ints |
| `= !=` a b | int, bool; else `(compare a b)`: -1 0 1 |
| `if` c a else; `if` c1 a1 c2 a2 ... else; `and or` 2+; `not` b | first true c wins |
| `len` x; `at` row i; `push` row v; `set` row i v | new row |
| `mput` m k v; `mget` m k (opt); `mdel` m k | maps |
| `mkey` m i; `at` m i | i-th key; value |
| `muldiv` a b c `half_up` | or `down` `up` `half_even` |

## Main

```shape
(fn main () int ...)            ; prints `value N`
(fn main ((in raw)) seq ...)    ; all input in, result out; may end (refuse "msg")
(fn main ((me term) (by actor)) (res int) ...)   ; also (disk files) (db store)
```
`Err` prints its what, exit 2. Actions:
- `(do me line by)` -> `(res raw)`, no `\0a`; Err code 1 = end of input. `me say by bytes` -> `(res int)`
- `disk read path` -> `(res raw)`; `disk create by path bytes` -> `(res int)`
- `db append by topic bytes` -> `(res int)`; `db read from count` -> `(res (seq Entry))`, from 1; `db size` -> int
- `g actor "name"` -> actor; `out reply id bytes` -> bool

Service: no `main`; state from `start`, then `turn`.
```mlt test
(fn start ((db store)) int (ensures true) (do db size))
(fn turn ((n int) (ev Event) (out post)) int (ensures true)
  (match ev ((Request id _) (let sent (do out reply id "200 text\0aok")) (+ n 1))
    ((Answer _ _) n) ((Tick _) n)))
(test t () true)
```
```out
pass 1 tests, 0 faults
```
`turn` may take `(db store) (g gate)` before `out`. raw `body`: `METHOD /path\0acontent`; reply `CODE TYPE\0acontent`, TYPE `text` `html` `json`.
`Entry` cases: `(Added no time who from topic body)` `(Saved no time who body)` `(Erased no time who)`; body is raw.
Test: `(test name ((db (fake store))) BOOL)` or `()`. Fakes as test parameters: `store` `gate` `post`, `(fake term "typed\0a")`; inside the test: `(fake actor "a")`, `(fake raw "x")`. Events: `(Request (id 1) (body (fake raw "GET /")))`. `(acted x)`: log like `"say a hi"`. `--test` also fails each action in turn: never stop; `(failed x)` then true. `fake`, `acted`, `failed` only in `test`.

## Files and std

A file: `(use shop/price)`, `(export NAME ...)`, code. Users write `price.NAME` (types and cases too, not fields). `(use std/M)`, then `M.name`:
- `text`: `append a b`, `split s sep` -> `(seq seq)`, `to_int s` -> `(opt int)`; `from_int n`, `trim s`, `join parts sep`
- `web`: `read s` -> `(opt web.Call)` (method path query body, all `seq`, not decoded), `value body "name"` -> `(opt seq)` decoded, from a form or query, `escape s` for user text in HTML; replies `page html`, `plain s`, `failure code msg`
- `json`: `read s`, `write doc`; `money`: `add a b`, `tax m basis_points`
- `date`: `make y m d` (opt); `utf8`: `count s`; `hash`: `sha256 s`; `rand`: `start seed`

## Example

```mlt test
(use std/text)
(data Cmd (Add (n int)) (Stop))
(fn parse ((s seq)) Cmd (ensures true)
  (match (text.to_int s) ((Some v) (Add (n v))) ((None) (Stop))))
(fn main ((me term) (by actor)) (res int) (ensures true)
  (loop i 1 100 ((sum 0))
    (let got (do me line by))
    (done (match got ((Ok _) false) ((Err f) (= (get f code) 1))) (Ok sum))
    (try typed got)
    (let cmd (check s typed (< (len s) 20) (parse s) (Stop)))
    (next (+ sum (match cmd ((Add v) v) ((Stop) 0))))
    (Ok sum)))
(test adds ((me (fake term "2\0a3\0a")))
  (match (main me (fake actor "a")) ((Ok n) (= n 5)) ((Err _) (failed me))))
```
```out
pass 1 tests, 3 faults
```

## Failures

`reject`, `stop` (overflow, bad index, false contract), `limit` (no grant). `ref.py` and `mc` show where and a fix. A branch of `if`, five-part `check` or `match` arm: only arms take steps; elsewhere nest `(let x e rest)`.

## Ten common mistakes

| Wrong | Right | Report |
|---|---|---|
| `(+ 1 2) ; sum` | `(+ 1 2)` | `bad-form` |
| `(fn f () int 1)` | `(fn f () int (ensures true) 1)` | `no-ensures` |
| `(+ 1 2 3)` | `(+ (+ 1 2) 3)` | `wrong-count` |
| `(= "a" "b")` | `(= (compare "a" "b") 0)` | `wrong-type` |
| index loop `0 (len "ab")` | `0 (- (len "ab") 1)` | `index-outside` |
| `"a\n"` | `"a\0a"` | `bad-text` |
| raw main: `(push in 1)` | `(check s in true (push s 1) "")` | `wrong-type` |
| `(let a 1) (let a 2)` | `(let a 1) (let b 2)` | `name-in-use` |
| loop: `(if c (next x) (next s))` | `(next (if c x s))` | `bad-form` |
| call a function written below | move it above | `unknown-function` |
