The program has two wrong bodies, in `f4` and `f7`.

- **`f7`:** The ensures needs `f3(y, result) < d <= f3(y, result+1)`, so `result` is the largest `k` with `f3(y, k) < d`. The loop used `>=`, which picks `k` when `f3(y, k) = d`. For `n = 4127`, `y = 12`, `d = 110` and `f3(12, 4) = 110`, so it returned 4 where 3 is required. Changing the test to `>` fixes it.
- **`f4`:** The leap-day count over `1..p` is `p/5 - p/40 + p/200`, but the body divided `a` by 40 instead of `p`. The two differ when `a` is a multiple of 40, for example `a = 40`.

I checked the other functions against their conditions and found no further errors. `f1`, `f2`, `f3`, `f5`, `f6` and `f8` already match. I have not run the program, so this rests on hand checks of the formulas and the `n = 4127` case.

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
      (+ (- (/ p 5) (/ p 40)) (/ p 200)))))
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
        (next (if (> d (f3 y k)) k v))))))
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