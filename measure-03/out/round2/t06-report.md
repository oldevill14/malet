The tool's failure is in `f3`: its loop keeps the later index on ties, but the ensures requires every earlier index to have a strictly smaller value. I also found the same kind of problem in `f6` and `f7` while checking the other bodies, so I fixed those too.

```
(fn f1 ((n int)) int
  (requires (and (>= n 0) (<= n 1000)))
  (ensures
    (and (>= result 0) (<= result 30)))
  (ensures
    (=
      (%
        (-
          (+ (* 7 (* n n)) (+ (* 3 n) 5))
          result)
        31)
      0))
  (let m (% n 31)
    (% (+ 5 (* m (+ 3 (* 7 m)))) 31)))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (loop k a b ((ok false))
      (next (or ok (= (f1 k) result)))))
  (ensures
    (loop k a b ((ok true))
      (next (and ok (<= (f1 k) result)))))
  (loop k a b ((v 0))
    (let t (f1 k) (next (if (> t v) t v)))))
(fn f3 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and (>= result a) (<= result b)))
  (ensures (= (f1 result) (f2 a b)))
  (ensures
    (loop k a (- result 1) ((ok true))
      (next
        (and ok (< (f1 k) (f1 result))))))
  (loop k (+ a 1) b ((v a))
    (next (if (> (f1 k) (f1 v)) k v))))
(fn f4 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (=
      (- (+ (- b a) 1) result)
      (loop k a b ((s 0))
        (next (if (> (f1 k) c) (+ s 1) s)))))
  (loop k a b ((s 0))
    (next (if (<= (f1 k) c) (+ s 1) s))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (requires
    (and (>= c 1) (<= c (+ (- b a) 1))))
  (ensures (>= (f4 a b result) c))
  (ensures (< (f4 a b (- result 1)) c))
  (loop v 0 30 ((r 0))
    (next (if (< (f4 a b v) c) (+ v 1) r))))
(fn f6 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and
      (>= result -1)
      (< result (f2 a b))))
  (ensures
    (or
      (= result -1)
      (loop k a b ((ok false))
        (next (or ok (= (f1 k) result))))))
  (ensures
    (loop k a b ((ok true))
      (next
        (and
          ok
          (or
            (<= (f1 k) result)
            (= (f1 k) (f2 a b)))))))
  (loop k (+ a 1) b ((y -1) (x (f1 a)))
    (let t (f1 k)
      (next
        (if (> t x) x (if (and (< t x) (> t y)) t y))
        (if (> t x) t x)))))
(fn f7 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (and
      (>= result 0)
      (<= result (+ (- b a) 1))))
  (ensures
    (or
      (= result 0)
      (loop k a (- (+ b 1) result) ((ok false))
        (next
          (or
            ok
            (=
              (f4 k (+ k (- result 1)) c)
              0))))))
  (ensures
    (loop k a (- b result) ((ok true))
      (next
        (and
          ok
          (> (f4 k (+ k result) c) 0)))))
  (loop k a b ((v 0) (r 0))
    (let t (if (> (f1 k) c) (+ r 1) 0)
      (next (if (> t v) t v) t))))
(fn f8 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires
    (and (<= b 1000) (<= (- b a) 40)))
  (ensures
    (loop k a b ((ok false))
      (next
        (or
          ok
          (loop j k b ((hit false) (s 0))
            (let t (+ s (- (f1 j) 15))
              (next
                (or hit (= t result))
                t)))))))
  (ensures
    (loop k a b ((ok true))
      (next
        (and
          ok
          (loop j k b ((low true) (s 0))
            (let t (+ s (- (f1 j) 15))
              (next
                (and low (<= t result))
                t)))))))
  (loop k (+ a 1) b
    ((v (- (f1 a) 15)) (s (- (f1 a) 15)))
    (let t (+ (if (> s 0) s 0) (- (f1 k) 15))
      (next (if (> t v) t v) t))))
(fn main () int
  (ensures true)
  (let p (+ (f3 0 30) (* 100 (f6 5 30)))
    (let q (+ (f7 6 16 9) (* 100 (f5 3 17 6)))
      (+ (* 10000 q) (+ p (f8 5 20))))))
```

The three changes:

- **f3:** the step uses `>` instead of `>=`, so the first index reaching the maximum is kept. That makes every earlier index strictly smaller, as the ensures requires.
- **f6:** the second-largest update must ignore values equal to the current maximum. Without the `(< t x)` test, a repeated maximum would be recorded as the second value, which breaks the first ensures (`result < f2 a b`).
- **f7:** the running maximum must compare against the run length ending at `k` (`t`), not the one ending at `k-1` (`r`).

I checked `f1`, `f2`, `f4`, `f5` and `f8` against their ensures and left them unchanged. I could not run the program, so this is by hand.