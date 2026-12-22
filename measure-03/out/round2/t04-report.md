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
    (if (>= (* 2 (% a b)) b) (+ q 1) q)))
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
    (if (<= n 420)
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
  (loop j 1 c ((s 0))
    (next (+ s (f6 a b j)))))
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

Changes made, all in function bodies:

- **f2**: the tie case `2·(a % b) = b` must round up, so `>` became `>=`. With `>`, the second ensures fails for that input.
- **f5**: the middle branch covers `n` up to 420, not 520. Past 420, `f4` switches slope, so the middle formula gives the wrong result for `n` in (420, 520].
- **f8**: the loop variable was `a`, which clashes with the parameter (the reported error). I renamed it to `j` and changed the body to `(f6 a b j)`. Each `j` in 1..c is a valid `c` argument for `f6` since `c ≤ b`. The sum then equals `c·(a/b) + min(c, a%b)`, which is the ensured result.