The `reject` comes from two static errors: `f4` compares an int with a bool, and `f8` reads `y` before its `let` binds it. I also fixed a binary-search bug in `f1` that would make `stop` appear at runtime.

```
(fn f1 ((n int)) int
  (requires (and (>= n 0) (<= n 1000000)))
  (ensures
    (and
      (>= result 0)
      (<= (* result result) n)))
  (ensures
    (> (* (+ result 1) (+ result 1)) n))
  (loop i 1 10 ((r 0) (s 512))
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
      (if (and (= a b) (= b c))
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
    (let y (- n (/ (* w (+ w 1)) 2))
      (let x (- w y)
        (+ (* 1000 x) y)))))
(fn main () int
  (ensures true)
  (let p (+ (f2 50) (+ (f3 25) (* 10 (f3 50))))
    (let q (+ (f5 13 14 15) (f4 7 7 9))
      (+ (+ p q) (+ (f6 60) (f8 500))))))
```

Changes:
- **`f1`**: the loop now runs 10 rounds instead of 9. With 9 rounds the steps are 512 down to 2, so `r` can only ever be even and odd square roots are missed. Ten rounds reach 1023 and end at step 1.
- **`f4`**: `(= a (= b c))` compared an int with a bool. It is now `(and (= a b) (= b c))`, which tests for an equilateral triangle.
- **`f8`**: `y` was used in `(let x (- w y) ...)` before the `let y` that binds it. The two bindings are swapped so `y` is bound first, and `x` is then `w - y`.