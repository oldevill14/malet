The three bodies that were wrong are `f1`, `f5` and `f6`:

- **`f1`** computed `x*x` in the last round even when no later bit needed it. With `b` of 16 to 18 this overflowed (`10^32`), so I now square only when `m/2 > 0`.
- **`f5`** divided by 10 instead of `b` when moving to the next digit, so it did not reverse the digits in base `b`.
- **`f6`** compared digit `k` with digit `s-k`, which is out of range for `k = 0`. It must compare with digit `s-1-k`, written `(- (- s 1) k)` because `-` takes two arguments. That is the mismatch the tool reported.

The other functions already satisfy their conditions, so I left them unchanged.

```
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 2) (<= a 10)))
  (requires (and (>= b 0) (<= b 18)))
  (ensures (>= result 1))
  (ensures
    (loop i 1 b ((ok true) (v result))
      (next
        (and ok (= (% v a) 0))
        (/ v a))))
  (ensures
    (=
      1
      (loop i 1 b ((v result))
        (next (/ v a)))))
  (loop i 1 5 ((v 1) (x a) (m b))
    (next
      (if (= (% m 2) 1) (* v x) v)
      (if (> (/ m 2) 0) (* x x) x)
      (/ m 2))))
(fn f2 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (and (>= result 1) (<= result 18)))
  (ensures (< n (f1 b result)))
  (ensures
    (or
      (= result 1)
      (>= n (f1 b (- result 1)))))
  (loop i 1 18 ((c 1) (m (/ n b)))
    (next (if (> m 0) (+ c 1) c) (/ m b))))
(fn f3 ((n int) (b int) (k int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (requires (and (>= k 0) (<= k 17)))
  (ensures
    (and (>= result 0) (< result b)))
  (ensures
    (let p (f1 b k)
      (=
        (% (- n (* result p)) (* p b))
        (% n p))))
  (%
    (loop i 1 k ((m n)) (next (/ m b)))
    b))
(fn f4 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (=
      result
      (loop k 0 (- (f2 n b) 1) ((s 0))
        (next (+ s (f3 n b k))))))
  (loop i 1 18 ((s 0) (m n))
    (next (+ s (% m b)) (/ m b))))
(fn f5 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures
    (let e (- (f2 n b) 1)
      (=
        result
        (loop k 0 e ((s 0))
          (next
            (+
              s
              (*
                (f3 n b k)
                (f1 b (- e k)))))))))
  (loop i 1 (f2 n b) ((v 0) (m n))
    (next (+ (* v b) (% m b)) (/ m b))))
(fn f6 ((n int) (b int)) bool
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (= result (= n (f5 n b))))
  (let s (f2 n b)
    (loop k 0 (- (/ s 2) 1) ((ok true))
      (next
        (and
          ok
          (= (f3 n b k) (f3 n b (- (- s 1) k))))))))
(fn f7 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 3) (<= b 10)))
  (ensures
    (=
      result
      (if (= n 0)
        0
        (+ 1 (% (- n 1) (- b 1))))))
  (loop i 1 4 ((v n)) (next (f4 v b))))
(fn f8 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 200000) (<= (- b a) 40)))
  (requires (and (>= c 2) (<= c 10)))
  (ensures
    (=
      result
      (-
        (+ (- b a) 1)
        (loop k a b ((s 0))
          (next
            (if (!= (f5 k c) k) (+ s 1) s))))))
  (loop k a b ((s 0))
    (next (if (f6 k c) (+ s 1) s))))
(fn main () int
  (ensures true)
  (let p (+ (f8 95 125 10) (f8 60 70 3))
    (let q (f5 1234 7)
      (+
        (* 1000 p)
        (+
          q
          (+
            (f7 98765 8)
            (% (f1 10 17) 7)))))))
```