#!/usr/bin/env python3
"""Experiment measure-03: writes the 8 repair tasks into tasks/tNN/.

Each task = a correct program (good.mlt), the same program with 2-3 faults in function bodies
(bad.mlt), and hidden probes (probes.txt: `TYPE|CALL => outcome`, first line for main).
faults: (function, correct text, broken text), in the order the tool reports them.
The expected outcomes are what good.mlt gives; `measure.py check` shows that the conditions
allow no other value. Good and bad go through one printer, so the layout tells nothing.
Temporary Python, not in the seed lineage.  Usage: make_tasks.py
"""
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'core'))
import ref

TASKS = {}

TASKS['t01'] = dict(good='''
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 0) (>= b 0)))
  (requires (and (> (+ a b) 0) (<= (+ a b) 400)))
  (ensures (>= result 1))
  (ensures (and (= (% a result) 0) (= (% b result) 0)))
  (ensures (loop k (+ result 1) (if (> a b) a b) ((ok true))
    (next (and ok (or (!= (% a k) 0) (!= (% b k) 0))))))
  (loop i 1 14 ((x a) (y b))
    (next (if (= y 0) x y) (if (= y 0) 0 (% x y)))))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 1) (<= a 200)))
  (requires (and (>= b 1) (<= b 200)))
  (ensures (= (* result (f1 a b)) (* a b)))
  (* (/ a (f1 a b)) b))
(fn f3 ((a int)) int
  (requires (and (>= a 1) (<= a 60)))
  (ensures (= result (loop k 1 a ((c 0)) (next (if (= (f1 k a) 1) (+ c 1) c)))))
  (loop k 2 a ((v a) (m a))
    (let d (= (% m k) 0)
      (next (if d (- v (/ v k)) v)
        (if d (loop j 1 6 ((w m)) (next (if (= (% w k) 0) (/ w k) w))) m)))))
(fn f4 ((a int)) int
  (requires (and (>= a 1) (<= a 400)))
  (ensures (= result (loop k 1 a ((c 0)) (next (if (= (% a k) 0) (+ c 1) c)))))
  (loop k 1 20 ((c 0))
    (let q (* k k)
      (next (if (= (% a k) 0) (if (< q a) (+ c 2) (if (= q a) (+ c 1) c)) c)))))
(fn f5 ((a int)) bool
  (requires (and (>= a 1) (<= a 400)))
  (ensures (= result (= (f4 a) 2)))
  (loop k 2 20 ((ok (> a 1)))
    (next (and ok (or (>= k a) (!= (% a k) 0))))))
(fn f6 ((a int) (b int)) int
  (requires (and (>= a 1) (<= a b)))
  (requires (<= b 60))
  (ensures (= result (loop k a b ((c 0)) (next (if (and (> k 1) (= (f3 k) (- k 1))) (+ c 1) c)))))
  (loop k a b ((c 0)) (next (if (f5 k) (+ c 1) c))))
(fn f7 ((a int)) int
  (requires (and (>= a 2) (<= a 400)))
  (ensures (and (>= result 2) (<= result a)))
  (ensures (and (= (% a result) 0) (f5 result)))
  (ensures (loop k (+ result 1) a ((ok true)) (next (and ok (not (and (= (% a k) 0) (f5 k)))))))
  (loop k 2 20 ((m a) (v 1))
    (let w (loop j 1 9 ((u m)) (next (if (and (= (% u k) 0) (> u k)) (/ u k) u)))
      (next w k))))
(fn f8 ((a int) (b int)) int
  (requires (and (>= a 2) (<= a 60)))
  (requires (and (>= b 2) (<= b 60)))
  (ensures (= (- result (f6 2 b)) (f2 (f7 a) (f4 b))))
  (let s (f7 a) (let t (f4 b) (+ (/ (* s t) (f1 s t)) (f6 2 b)))))
(fn main () int (ensures true)
  (let p (f8 30 16) (let q (f3 12) (+ (* 100 p) (+ q (f6 5 23))))))
''', faults=[
  ('f6', '(if (f5 k) (+ c 1) c)', '(if (f4 k) (+ c 1) c)'),
  ('f4', '(if (< q a) (+ c 2) (if (= q a) (+ c 1) c))', '(if (<= q a) (+ c 2) c)'),
  ('f3', '(- v (/ v k))', '(- v (/ a k))')],
  probes=['int|(f1 84 36)', 'int|(f1 0 7)', 'int|(f2 12 18)', 'int|(f3 60)', 'int|(f3 1)', 'int|(f3 49)', 'int|(f4 400)',
          'int|(f4 1)', 'int|(f4 72)', 'bool|(f5 1)', 'bool|(f5 361)', 'bool|(f5 2)', 'int|(f6 1 30)', 'int|(f7 98)', 'int|(f7 64)',
          'int|(f7 397)', 'int|(f8 35 36)'])

TASKS['t02'] = dict(good='''
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 2) (<= a 10)))
  (requires (and (>= b 0) (<= b 18)))
  (ensures (>= result 1))
  (ensures (loop i 1 b ((ok true) (v result)) (next (and ok (= (% v a) 0)) (/ v a))))
  (ensures (= 1 (loop i 1 b ((v result)) (next (/ v a)))))
  (loop i 1 5 ((v 1) (x a) (m b))
    (next (if (= (% m 2) 1) (* v x) v) (if (> m 1) (* x x) x) (/ m 2))))
(fn f2 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (and (>= result 1) (<= result 18)))
  (ensures (< n (f1 b result)))
  (ensures (or (= result 1) (>= n (f1 b (- result 1)))))
  (loop i 1 18 ((c 1) (m (/ n b)))
    (next (if (> m 0) (+ c 1) c) (/ m b))))
(fn f3 ((n int) (b int) (k int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (requires (and (>= k 0) (<= k 17)))
  (ensures (and (>= result 0) (< result b)))
  (ensures (let p (f1 b k) (= (% (- n (* result p)) (* p b)) (% n p))))
  (% (loop i 1 k ((m n)) (next (/ m b))) b))
(fn f4 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (= result (loop k 0 (- (f2 n b) 1) ((s 0)) (next (+ s (f3 n b k))))))
  (loop i 1 18 ((s 0) (m n)) (next (+ s (% m b)) (/ m b))))
(fn f5 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (let e (- (f2 n b) 1)
    (= result (loop k 0 e ((s 0)) (next (+ s (* (f3 n b k) (f1 b (- e k)))))))))
  (loop i 1 (f2 n b) ((v 0) (m n))
    (next (+ (* v b) (% m b)) (/ m b))))
(fn f6 ((n int) (b int)) bool
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 2) (<= b 10)))
  (ensures (= result (= n (f5 n b))))
  (let s (f2 n b)
    (loop k 0 (- (/ s 2) 1) ((ok true))
      (next (and ok (= (f3 n b k) (f3 n b (- (- s 1) k))))))))
(fn f7 ((n int) (b int)) int
  (requires (and (>= n 0) (<= n 200000)))
  (requires (and (>= b 3) (<= b 10)))
  (ensures (= result (if (= n 0) 0 (+ 1 (% (- n 1) (- b 1))))))
  (loop i 1 4 ((v n)) (next (f4 v b))))
(fn f8 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 200000) (<= (- b a) 40)))
  (requires (and (>= c 2) (<= c 10)))
  (ensures (= result (- (+ (- b a) 1)
    (loop k a b ((s 0)) (next (if (!= (f5 k c) k) (+ s 1) s))))))
  (loop k a b ((s 0)) (next (if (f6 k c) (+ s 1) s))))
(fn main () int (ensures true)
  (let p (+ (f8 95 125 10) (f8 60 70 3))
    (let q (f5 1234 7)
      (+ (* 1000 p) (+ q (+ (f7 98765 8) (% (f1 10 17) 7)))))))
''', faults=[
  ('f6', '(f3 n b (- (- s 1) k))', '(f3 n b (- s k))'),
  ('f5', '(next (+ (* v b) (% m b)) (/ m b))', '(next (+ (* v b) (% m b)) (/ m 10))'),
  ('f1', '(if (> m 1) (* x x) x)', '(if (> m 0) (* x x) x)')],
  probes=['int|(f1 10 18)', 'int|(f1 7 0)', 'int|(f1 9 16)', 'int|(f2 0 2)', 'int|(f2 1000 10)', 'int|(f2 200000 2)',
          'int|(f3 54321 10 3)', 'int|(f3 100 3 0)', 'int|(f4 99999 10)', 'int|(f4 200000 2)', 'int|(f5 120 10)', 'int|(f5 2000 3)',
          'bool|(f6 0 2)', 'bool|(f6 12321 10)', 'bool|(f6 1221 10)', 'bool|(f6 12341 10)', 'int|(f7 0 5)', 'int|(f7 199998 10)', 'int|(f8 0 20 2)'])

TASKS['t03'] = dict(good='''
(fn f1 ((a int)) bool
  (requires (>= a 1))
  (ensures (= result (= 1 (- (+ (if (= (% a 5) 0) 1 0) (if (= (% a 200) 0) 1 0)) (if (= (% a 40) 0) 1 0)))))
  (if (= (% a 200) 0) true (and (= (% a 5) 0) (!= (% a 40) 0))))
(fn f2 ((a int) (b int)) int
  (requires (>= a 1))
  (requires (and (>= b 1) (<= b 10)))
  (ensures (= result (+ 36 (+ (% b 2) (if (and (= b 10) (f1 a)) 1 0)))))
  (if (= (% b 2) 1) 37 (if (< b 10) 36 (if (f1 a) 37 36))))
(fn f3 ((a int) (b int)) int
  (requires (>= a 1))
  (requires (and (>= b 1) (<= b 10)))
  (ensures (= result (loop k 1 (- b 1) ((s 0)) (next (+ s (f2 a k))))))
  (+ (* 73 (/ (- b 1) 2)) (* 37 (% (- b 1) 2))))
(fn f4 ((a int)) int
  (requires (and (>= a 1) (<= a 250)))
  (ensures (= result (loop k 1 (- a 1) ((s 0)) (next (+ s (if (f1 k) 366 365))))))
  (let p (- a 1)
    (+ (* 365 p) (+ (- (/ p 5) (/ p 40)) (/ p 200)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 1) (<= a 249)))
  (requires (and (>= b 1) (<= b 10)))
  (requires (and (>= c 1) (<= c (f2 a b))))
  (ensures (= (- (f4 (+ a 1)) result)
    (- (loop k b 10 ((s 0)) (next (+ s (f2 a k)))) c)))
  (+ (f4 a) (+ (f3 a b) c)))
(fn f6 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures (and (>= result 1) (<= result 249)))
  (ensures (and (< (f4 result) n) (<= n (f4 (+ result 1)))))
  (loop i 1 2 ((v (+ 1 (/ (- n 1) 366))))
    (next (if (> n (f4 (+ v 1))) (+ v 1) v))))
(fn f7 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures (and (>= result 1) (<= result 10)))
  (ensures (let y (f6 n) (let d (- n (f4 y))
    (and (> d (f3 y result)) (<= d (+ (f3 y result) (f2 y result)))))))
  (let y (f6 n)
    (let d (- n (f4 y))
      (loop k 1 10 ((v 1)) (next (if (> d (f3 y k)) k v))))))
(fn f8 ((n int)) int
  (requires (and (>= n 1) (<= n 90000)))
  (ensures (>= result 10101))
  (ensures (= n (f5 (/ result 10000) (% (/ result 100) 100) (% result 100))))
  (let y (f6 n)
    (let m (f7 n)
      (+ (* 10000 y) (+ (* 100 m) (- (- n (f4 y)) (f3 y m)))))))
(fn main () int (ensures true)
  (let p (f8 (f5 12 3 37))
    (let q (f5 40 10 36)
      (+ p (+ q (f8 (+ q 73)))))))
''', faults=[
  ('f7', '(if (> d (f3 y k)) k v)', '(if (>= d (f3 y k)) k v)'),
  ('f4', '(- (/ p 5) (/ p 40))', '(- (/ p 5) (/ a 40))')],
  probes=['bool|(f1 200)', 'bool|(f1 80)', 'bool|(f1 45)', 'int|(f2 5 10)', 'int|(f2 40 10)', 'int|(f2 7 4)', 'int|(f3 9 10)',
          'int|(f3 9 1)', 'int|(f3 9 5)', 'int|(f4 1)', 'int|(f4 40)', 'int|(f4 201)', 'int|(f4 5)', 'int|(f5 200 10 37)', 'int|(f6 1)', 'int|(f6 366)',
          'int|(f6 73040)', 'int|(f7 37)', 'int|(f7 38)', 'int|(f7 1827)', 'int|(f8 73049)', 'int|(f8 365)', 'int|(f6 1826)', 'int|(f6 73014)'])

TASKS['t04'] = dict(good='''
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 1000000)))
  (requires (and (>= b 1) (<= b 1000000)))
  (ensures (>= (* result b) a))
  (ensures (< (* (- result 1) b) a))
  (/ (+ a (- b 1)) b))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 1000000)))
  (requires (and (>= b 1) (<= b 1000000)))
  (ensures (<= (- (* 2 (* result b)) (* 2 a)) b))
  (ensures (< (- (* 2 a) (* 2 (* result b))) b))
  (let q (/ a b)
    (if (>= (* 2 (% a b)) b) (+ q 1) q)))
(fn f3 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (>= b 0)))
  (requires (and (< b c) (<= c 300)))
  (ensures (= result (loop k (+ b 1) c ((s 0)) (next (if (<= k a) (+ s 1) s)))))
  (if (<= a b) 0 (if (>= a c) (- c b) (- a b))))
(fn f4 ((a int)) int
  (requires (and (>= a 0) (<= a 300)))
  (ensures (= result (+ (* 3 (f3 a 0 300)) (+ (* 2 (f3 a 40 300)) (* 3 (f3 a 100 300))))))
  (if (<= a 40) (* 3 a)
    (if (<= a 100) (+ 120 (* 5 (- a 40)))
      (+ 420 (* 8 (- a 100))))))
(fn f5 ((n int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (ensures (and (>= result 0) (<= result 299)))
  (ensures (<= (f4 result) n))
  (ensures (> (f4 (+ result 1)) n))
  (if (<= n 120) (/ n 3)
    (if (<= n 420) (+ 40 (/ (- n 120) 5))
      (+ 100 (/ (- n 420) 8)))))
(fn f6 ((a int) (b int) (c int)) int
  (requires (and (>= b 1) (<= b 40)))
  (requires (and (>= a b) (<= a 5000)))
  (requires (and (>= c 1) (<= c b)))
  (ensures (= result (f1 (- a (- c 1)) b)))
  (+ (/ a b) (if (<= c (% a b)) 1 0)))
(fn f7 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 300)))
  (requires (and (>= b 0) (<= b 100)))
  (ensures (let s (- (* 100 result) (* (f4 a) (+ 100 b)))
    (and (<= s 50) (> s -50))))
  (let s (f4 a) (+ s (f2 (* s b) 100))))
(fn f8 ((a int) (b int) (c int)) int
  (requires (and (>= b 1) (<= b 40)))
  (requires (and (>= a b) (<= a 5000)))
  (requires (and (>= c 0) (<= c b)))
  (ensures (let r (% a b) (= result (+ (* c (/ a b)) (if (< c r) c r)))))
  (loop k 1 c ((s 0)) (next (+ s (f6 a b k)))))
(fn f9 ((n int) (a int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (requires (and (>= a 1) (<= a 50)))
  (ensures (and (>= result 0) (<= result 63)))
  (ensures (>= (+ (* result a) (/ (* result (- result 1)) 2)) n))
  (ensures (let k (- result 1)
    (or (= result 0) (< (+ (* k a) (/ (* k (- k 1)) 2)) n))))
  (loop i 1 63 ((k 0) (s 0))
    (let t (< s n)
      (next (if t (+ k 1) k) (if t (+ s (+ a k)) s)))))
(fn main () int (ensures true)
  (let p (f7 90 15)
    (let q (f5 450)
      (+ (f8 p 12 (f9 100 12)) (+ (* 1000 q) (+ (f7 50 25) (f5 (f4 75))))))))
''', faults=[
  ('f8', '(loop k 1 c ((s 0)) (next (+ s (f6 a b k))))', '(loop a 1 c ((s 0)) (next (+ s (f6 a b a))))'),
  ('f2', '(>= (* 2 (% a b)) b)', '(> (* 2 (% a b)) b)'),
  ('f5', '(<= n 420)', '(<= n 520)')],
  probes=['int|(f1 0 5)', 'int|(f1 10 5)', 'int|(f1 11 5)', 'int|(f2 5 2)', 'int|(f2 7 3)', 'int|(f2 4 3)', 'int|(f3 40 40 100)',
          'int|(f3 100 40 100)', 'int|(f3 41 40 100)', 'int|(f4 40)', 'int|(f4 100)', 'int|(f4 101)', 'int|(f5 120)', 'int|(f5 419)',
          'int|(f5 428)', 'int|(f5 520)', 'int|(f5 2000)', 'int|(f6 17 5 2)', 'int|(f6 17 5 3)', 'int|(f7 10 5)', 'int|(f7 200 33)', 'int|(f8 23 5 5)',
          'int|(f8 23 5 0)', 'int|(f8 23 5 2)', 'int|(f9 0 3)', 'int|(f9 2000 1)', 'int|(f9 21 10)', 'int|(f9 22 10)', 'int|(f5 899)'])

TASKS['t05'] = dict(good='''
(fn f1 ((a int) (m int)) int
  (requires (and (>= m 1) (<= m 1000)))
  (requires (and (>= a -1000000) (<= a 1000000)))
  (ensures (and (>= result 0) (< result m)))
  (ensures (= (% (- a result) m) 0))
  (let r (% a m) (if (< r 0) (+ r m) r)))
(fn f2 ((a int) (b int) (m int)) int
  (requires (and (>= m 2) (<= m 1000)))
  (requires (and (>= a -1000) (<= a 1000)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures (= result (loop i 1 b ((v 1)) (next (f1 (* v a) m)))))
  (loop i 1 6 ((v 1) (x (f1 a m)) (k b))
    (next (if (= (% k 2) 1) (% (* v x) m) v) (% (* x x) m) (/ k 2))))
(fn f3 ((n int) (m int)) int
  (requires (and (>= m 2) (<= m 1000)))
  (requires (and (>= n 0) (<= n 100)))
  (ensures (= result (loop i 1 n ((x 0) (y 1)) (next y (% (+ x y) m)))))
  (loop i 1 (/ n 2) ((x (% n 2)) (y 1))
    (let z (% (+ x y) m)
      (next z (% (+ y z) m)))))
(fn f4 ((m int)) int
  (requires (and (>= m 2) (<= m 12)))
  (ensures (and (>= result 1) (<= result 72)))
  (ensures (and (= (f3 result m) 0) (= (f3 (+ result 1) m) 1)))
  (ensures (loop k 1 (- result 1) ((ok true))
    (next (and ok (or (!= (f3 k m) 0) (!= (f3 (+ k 1) m) 1))))))
  (loop k 1 72 ((v 0) (x 1) (y 1))
    (next (if (and (= v 0) (and (= x 0) (= y 1))) k v) y (% (+ x y) m))))
(fn f5 ((a int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires (and (>= a -1000) (<= a 1000)))
  (ensures (and (>= result 0) (< result m)))
  (ensures (if (= result 0)
    (loop k 1 (- m 1) ((ok true)) (next (and ok (!= (f1 (* a k) m) 1))))
    (= (f1 (* a result) m) 1)))
  (let s (f1 a m)
    (loop k 1 (- m 1) ((v 0)) (next (if (= (% (* k s) m) 1) k v)))))
(fn f6 ((a int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires (and (>= a -1000) (<= a 1000)))
  (ensures (and (>= result 0) (<= result 60)))
  (ensures (or (= result 0) (= (f2 a result m) 1)))
  (ensures (loop k 1 (if (= result 0) 60 (- result 1)) ((ok true)) (next (and ok (!= (f2 a k m) 1)))))
  (let s (f1 a m)
    (loop k 1 60 ((v 0) (x s))
      (next (if (and (= v 0) (= x 1)) k v) (% (* x s) m)))))
(fn f7 ((a int) (b int) (m int)) int
  (requires (and (>= m 2) (<= m 60)))
  (requires (and (>= a -1000) (<= a 1000)))
  (requires (and (>= b -1000) (<= b 1000)))
  (ensures (and (>= result -1) (< result m)))
  (ensures (or (= result -1) (= (% (- (* a result) b) m) 0)))
  (ensures (loop k 0 (if (= result -1) (- m 1) (- result 1)) ((ok true))
    (next (and ok (!= (% (- (* a k) b) m) 0)))))
  (let s (f1 a m)
    (let t (f1 b m)
      (loop k 1 m ((v -1))
        (let u (- m k) (next (if (= (% (* s u) m) t) u v)))))))
(fn f8 ((m int)) int
  (requires (and (>= m 2) (<= m 16)))
  (ensures (= result (loop k 1 (- m 1) ((c 0)) (next (if (> (f6 k m) 0) (+ c 1) c)))))
  (loop k 1 (- m 1) ((c 0)) (next (if (= (f5 k m) 0) c (+ c 1)))))
(fn main () int (ensures true)
  (let p (+ (f7 14 -6 20) (* 100 (f5 -7 26)))
    (let q (+ (f4 10) (* 100 (f6 3 14)))
      (+ (* 10000 q) (+ p (f8 9))))))
''', faults=[
  ('f7', '(let u (- m k)', '(let u (- k 1)'),
  ('f4', '((v 0) (x 1) (y 1))', '((v 0) (x 0) (y 1))'),
  ('f6', '(if (and (= v 0) (= x 1)) k v)', '(if (= x 1) k v)')],
  probes=['int|(f1 -12 4)', 'int|(f1 -13 4)', 'int|(f1 13 4)', 'int|(f2 -3 5 7)', 'int|(f2 2 63 1000)', 'int|(f2 5 0 9)', 'int|(f3 0 5)',
          'int|(f3 1 5)', 'int|(f3 37 1000)', 'int|(f3 100 13)', 'int|(f4 2)', 'int|(f4 7)', 'int|(f4 12)', 'int|(f5 6 9)', 'int|(f5 -1 2)',
          'int|(f5 17 60)', 'int|(f6 1 5)', 'int|(f6 2 59)', 'int|(f6 4 6)', 'int|(f7 4 2 6)', 'int|(f7 4 1 6)', 'int|(f7 0 0 5)',
          'int|(f8 2)', 'int|(f8 16)', 'int|(f7 25 511 4)'])

TASKS['t06'] = dict(good='''
(fn f1 ((n int)) int
  (requires (and (>= n 0) (<= n 1000)))
  (ensures (and (>= result 0) (<= result 30)))
  (ensures (= (% (- (+ (* 7 (* n n)) (+ (* 3 n) 5)) result) 31) 0))
  (let m (% n 31) (% (+ 5 (* m (+ 3 (* 7 m)))) 31)))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (loop k a b ((ok false)) (next (or ok (= (f1 k) result)))))
  (ensures (loop k a b ((ok true)) (next (and ok (<= (f1 k) result)))))
  (loop k a b ((v 0)) (let t (f1 k) (next (if (> t v) t v)))))
(fn f3 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (and (>= result a) (<= result b)))
  (ensures (= (f1 result) (f2 a b)))
  (ensures (loop k a (- result 1) ((ok true)) (next (and ok (< (f1 k) (f1 result))))))
  (loop k (+ a 1) b ((v a)) (next (if (> (f1 k) (f1 v)) k v))))
(fn f4 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (= (- (+ (- b a) 1) result) (loop k a b ((s 0)) (next (if (> (f1 k) c) (+ s 1) s)))))
  (loop k a b ((s 0)) (next (if (<= (f1 k) c) (+ s 1) s))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (requires (and (>= c 1) (<= c (+ (- b a) 1))))
  (ensures (>= (f4 a b result) c))
  (ensures (< (f4 a b (- result 1)) c))
  (loop v 0 30 ((r 0)) (next (if (< (f4 a b v) c) (+ v 1) r))))
(fn f6 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (and (>= result -1) (< result (f2 a b))))
  (ensures (or (= result -1) (loop k a b ((ok false)) (next (or ok (= (f1 k) result))))))
  (ensures (loop k a b ((ok true)) (next (and ok (or (<= (f1 k) result) (= (f1 k) (f2 a b)))))))
  (loop k (+ a 1) b ((y -1) (x (f1 a)))
    (let t (f1 k)
      (next (if (> t x) x (if (and (< t x) (> t y)) t y)) (if (> t x) t x)))))
(fn f7 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (and (>= result 0) (<= result (+ (- b a) 1))))
  (ensures (or (= result 0)
    (loop k a (- (+ b 1) result) ((ok false)) (next (or ok (= (f4 k (+ k (- result 1)) c) 0))))))
  (ensures (loop k a (- b result) ((ok true)) (next (and ok (> (f4 k (+ k result) c) 0)))))
  (loop k a b ((v 0) (r 0))
    (let t (if (> (f1 k) c) (+ r 1) 0)
      (next (if (> t v) t v) t))))
(fn f8 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a b)))
  (requires (and (<= b 1000) (<= (- b a) 40)))
  (ensures (loop k a b ((ok false)) (next (or ok
    (loop j k b ((hit false) (s 0)) (let t (+ s (- (f1 j) 15)) (next (or hit (= t result)) t)))))))
  (ensures (loop k a b ((ok true)) (next (and ok
    (loop j k b ((low true) (s 0)) (let t (+ s (- (f1 j) 15)) (next (and low (<= t result)) t)))))))
  (loop k (+ a 1) b ((v (- (f1 a) 15)) (s (- (f1 a) 15)))
    (let t (+ (if (> s 0) s 0) (- (f1 k) 15))
      (next (if (> t v) t v) t))))
(fn main () int (ensures true)
  (let p (+ (f3 0 30) (* 100 (f6 5 30)))
    (let q (+ (f7 6 16 9) (* 100 (f5 3 17 6)))
      (+ (* 10000 q) (+ p (f8 5 20))))))
''', faults=[
  ('f3', '(> (f1 k) (f1 v))', '(>= (f1 k) (f1 v))'),
  ('f6', '(if (and (< t x) (> t y)) t y)', '(if (> t y) t y)'),
  ('f7', '(next (if (> t v) t v) t)', '(next (if (> r v) r v) t)')],
  probes=['int|(f1 0)', 'int|(f1 1000)', 'int|(f2 4 4)', 'int|(f2 0 30)', 'int|(f3 0 40)', 'int|(f3 31 62)', 'int|(f3 9 9)', 'int|(f4 0 20 12)',
          'int|(f4 0 20 -1)', 'int|(f5 0 9 1)', 'int|(f5 0 9 10)', 'int|(f5 10 30 11)', 'int|(f6 4 4)', 'int|(f6 0 40)', 'int|(f6 0 9)',
          'int|(f7 0 30 30)', 'int|(f7 0 30 -1)', 'int|(f7 0 40 4)', 'int|(f8 0 0)', 'int|(f8 0 30)', 'int|(f8 40 60)', 'int|(f3 626 630)', 'int|(f6 7 9)', 'int|(f7 69 71 12)', 'int|(f8 7 9)', 'int|(f8 239 245)', 'int|(f8 86 94)'])

TASKS['t07'] = dict(good='''
(fn f1 ((n int)) int
  (requires (and (>= n 0) (<= n 1000000)))
  (ensures (and (>= result 0) (<= (* result result) n)))
  (ensures (> (* (+ result 1) (+ result 1)) n))
  (loop i 1 10 ((r 0) (s 512))
    (let t (+ r s)
      (next (if (<= (* t t) n) t r) (/ s 2)))))
(fn f2 ((n int)) int
  (requires (and (>= n 0) (<= n 2000)))
  (ensures (= (- result 1) (* 4 (loop i 0 (/ n 4) ((s 0))
    (next (+ s (- (/ n (+ (* 4 i) 1)) (/ n (+ (* 4 i) 3)))))))))
  (let r (f1 n)
    (loop k (- 0 r) r ((s 0))
      (next (+ s (+ 1 (* 2 (f1 (- n (* k k))))))))))
(fn f3 ((n int)) int
  (requires (and (>= n 0) (<= n 400)))
  (ensures (= result (loop a 0 20 ((s 0)) (next (+ s
    (loop b a 20 ((u 0)) (next (if (= (+ (* a a) (* b b)) n) (+ u 1) u))))))))
  (loop k 0 (f1 (/ n 2)) ((s 0))
    (let m (- n (* k k))
      (let r (f1 m) (next (if (= (* r r) m) (+ s 1) s))))))
(fn f4 ((a int) (b int) (c int)) int
  (requires (and (>= a 1) (<= a 1000)))
  (requires (and (>= b 1) (<= b 1000)))
  (requires (and (>= c 1) (<= c 1000)))
  (ensures (if (and (> (+ a b) c) (and (> (+ b c) a) (> (+ a c) b)))
    (= (/ (* result (- result 1)) 2) (+ (if (= a b) 1 0) (+ (if (= b c) 1 0) (if (= a c) 1 0))))
    (= result 0)))
  (ensures (and (>= result 0) (or (> result 0) (or (<= (+ a b) c) (or (<= (+ b c) a) (<= (+ a c) b))))))
  (let m (if (> a b) (if (> a c) a c) (if (> b c) b c))
    (if (<= (- (+ a (+ b c)) m) m) 0
      (if (and (= a b) (= b c)) 3
        (if (or (= a b) (or (= b c) (= a c))) 2 1)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (> (f4 a b c) 0))
  (ensures (let d (- (+ (* a a) (* b b)) (* c c))
    (= (+ result (* d d)) (* 4 (* (* a a) (* b b))))))
  (let p (+ a (+ b c))
    (* p (* (- p (* 2 a)) (* (- p (* 2 b)) (- p (* 2 c)))))))
(fn f6 ((n int)) int
  (requires (and (>= n 3) (<= n 130)))
  (ensures (= result (loop a 1 (/ n 3) ((s 0)) (next (+ s
    (loop b a (/ n 2) ((u 0)) (let c (- n (+ a b))
      (next (if (= (+ (* a a) (* b b)) (* c c)) (+ u 1) u)))))))))
  (loop a 1 (/ n 3) ((s 0))
    (let p (* n (- n (* 2 a)))
      (let q (* 2 (- n a))
        (next (if (and (= (% p q) 0) (>= (/ p q) a)) (+ s 1) s))))))
(fn f7 ((n int)) int
  (requires (and (>= n 0) (<= n 100000)))
  (ensures (>= result 0))
  (ensures (<= (* result (+ result 1)) (* 2 n)))
  (ensures (> (* (+ result 1) (+ result 2)) (* 2 n)))
  (/ (- (f1 (+ (* 8 n) 1)) 1) 2))
(fn f8 ((n int)) int
  (requires (and (>= n 0) (<= n 100000)))
  (ensures (>= result 0))
  (ensures (let x (/ result 1000) (let y (% result 1000)
    (= n (+ y (/ (* (+ x y) (+ (+ x y) 1)) 2))))))
  (let w (f7 n)
    (let y (- n (/ (* w (+ w 1)) 2))
      (let x (- w y) (+ (* 1000 x) y)))))
(fn main () int (ensures true)
  (let p (+ (f2 50) (+ (f3 25) (* 10 (f3 50))))
    (let q (+ (f5 13 14 15) (f4 7 7 9))
      (+ (+ p q) (+ (f6 60) (f8 500))))))
''', faults=[
  ('f4', '(if (and (= a b) (= b c)) 3', '(if (= a (= b c)) 3'),
  ('f8', '(let y (- n (/ (* w (+ w 1)) 2)) (let x (- w y) (+', '(let x (- w y) (let y (- n (/ (* w (+ w 1)) 2)) (+'),
  ('f1', '(loop i 1 10 ', '(loop i 1 9 ')],
  probes=['int|(f1 0)', 'int|(f1 999999)', 'int|(f1 1000000)', 'int|(f1 99)', 'int|(f2 0)', 'int|(f2 25)', 'int|(f2 2000)', 'int|(f3 0)',
          'int|(f3 325)', 'int|(f3 7)', 'int|(f4 5 5 5)', 'int|(f4 1 2 3)', 'int|(f4 9 4 9)', 'int|(f4 9 4 6)', 'int|(f4 30 4 4)', 'int|(f5 3 4 5)', 'int|(f5 7 7 13)',
          'int|(f6 12)', 'int|(f6 120)', 'int|(f6 13)', 'int|(f7 0)', 'int|(f7 5)', 'int|(f7 6)', 'int|(f8 0)', 'int|(f8 54)', 'int|(f8 99999)', 'int|(f4 11 26 26)', 'int|(f6 70)'])

TASKS['t08'] = dict(good='''
(fn f1 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures (and (>= result 0) (<= result 63)))
  (ensures (loop i 1 6 ((ok true) (p 1))
    (next (and ok (= (% (/ result p) 2) (% (+ (/ a p) (/ b p)) 2))) (* p 2))))
  (loop i 1 6 ((v 0) (p 1) (x a) (y b))
    (next (if (= (% x 2) (% y 2)) v (+ v p)) (* p 2) (/ x 2) (/ y 2))))
(fn f2 ((a int) (b int)) int
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (ensures (= (+ a b) (+ (f1 a b) (* 2 result))))
  (loop i 1 6 ((v 0) (p 1))
    (next (if (= 2 (+ (% (/ a p) 2) (% (/ b p) 2))) (+ v p) v) (* p 2))))
(fn f3 ((a int)) int
  (requires (and (>= a 0) (<= a 63)))
  (ensures (= (- a result) (loop i 1 6 ((s 0) (x (/ a 2))) (next (+ s x) (/ x 2)))))
  (loop i 1 6 ((s 0) (x a)) (next (+ s (% x 2)) (/ x 2))))
(fn f4 ((a int) (b int) (c int)) bool
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (requires (and (>= c 0) (<= c 63)))
  (ensures (= result (!= (f1 a b) c)))
  (loop i 1 6 ((any false) (p 1))
    (let s (+ (% (/ a p) 2) (+ (% (/ b p) 2) (% (/ c p) 2)))
      (next (or any (= (% s 2) 1)) (* p 2)))))
(fn f5 ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (<= a 63)))
  (requires (and (>= b 0) (<= b 63)))
  (requires (and (>= c 0) (<= c 63)))
  (ensures (and (>= result -1) (or (= result -1) (< result a))))
  (ensures (if (= result -1)
    (loop k 0 (- a 1) ((ok true)) (next (and ok (f4 k b c))))
    (not (f4 result b c))))
  (let u (f1 b c) (if (< u a) u -1)))
(fn f6 ((n int)) int
  (requires (and (>= n 0) (<= n 63)))
  (ensures (and (>= result 0) (<= result 63)))
  (ensures (= n (loop i 1 5 ((v result) (s (/ result 2))) (next (f1 v s) (/ s 2)))))
  (f1 n (/ n 2)))
(fn f7 ((n int)) int
  (requires (and (>= n 0) (<= n 63)))
  (ensures (and (>= result 0) (<= result 63)))
  (ensures (= (f6 result) n))
  (loop i 1 5 ((v n) (s (/ n 2))) (next (f1 v s) (/ s 2))))
(fn f8 ((a int)) int
  (requires (and (>= a 0) (<= a 63)))
  (ensures (= result (+ (/ (+ a 1) 2) (if (and (= (% a 2) 0) (= (% (f3 a) 2) 0)) 1 0))))
  (loop k 0 a ((s 0)) (next (if (= (% (f3 k) 2) 0) (+ s 1) s))))
(fn main () int (ensures true)
  (let p (+ (f5 9 20 7) (* 100 (f5 30 5 17)))
    (let q (+ (f7 45) (* 100 (f6 51)))
      (+ (* 10000 q) (+ p (+ (f8 40) (f2 29 23)))))))
''', faults=[
  ('f7', '(s (/ n 2))', '(s (/ v 2))'),
  ('f5', '(if (< u a) u -1)', '(if (!= u a) u -1)'),
  ('f3', '(loop i 1 6 ((s 0) (x a))', '(loop i 1 5 ((s 0) (x a))')],
  probes=['int|(f1 63 21)', 'int|(f1 12 12)', 'int|(f1 32 1)', 'int|(f2 63 42)', 'int|(f2 0 9)', 'int|(f3 63)', 'int|(f3 0)', 'int|(f3 32)',
          'bool|(f4 1 2 3)', 'bool|(f4 32 0 0)', 'int|(f5 6 1 7)', 'int|(f5 7 1 7)', 'int|(f5 0 4 4)', 'int|(f5 3 4 4)', 'int|(f6 63)', 'int|(f6 0)',
          'int|(f6 32)', 'int|(f7 32)', 'int|(f7 63)', 'int|(f7 1)', 'int|(f8 0)', 'int|(f8 63)', 'int|(f8 34)', 'int|(f8 32)', 'bool|(f4 28 8 21)', 'bool|(f4 29 29 1)'])


HEAD = {'fn': 4, 'let': 3, 'loop': 5, 'if': 2, 'requires': 1, 'ensures': 1}


def pretty(x, ind=0, width=42):
    flat = ref.show(x)
    if isinstance(x, str) or len(flat) <= width - ind and x[0] != 'fn':
        return flat
    k = HEAD.get(x[0], 1) if isinstance(x[0], str) else 1
    while k > 1 and len(' '.join(ref.show(y) for y in x[:k])) > width + 8 - ind:
        k -= 1
    pad = '\n' + ' ' * (ind + 2)
    return '(' + ' '.join(ref.show(y) for y in x[:k]) + ''.join(pad + pretty(y, ind + 2, width) for y in x[k:]) + ')'


def program(forms):
    return '\n'.join(pretty(f) for f in forms) + '\n'


def plant(name, which):
    """The program of a task with only the faults numbered in `which` left in it."""
    forms = ref.read(TASKS[name]['good'])
    for i, (fn, old, new) in enumerate(TASKS[name]['faults']):
        if i in which:
            f = next(f for f in forms if f[1] == fn)
            body = ref.show(f[-1])
            assert body.count(old) == 1, (name, fn, old)
            f[-1] = ref.read(body.replace(old, new))[0]
    return program(forms)


def with_main(forms, probe):
    typ, call = probe.split('|')
    return program(forms[:-1] + ref.read(f'(fn main () {typ} (ensures true) {call})'))


def main():
    for name, t in TASKS.items():
        folder = os.path.join(here, 'tasks', name)
        os.makedirs(folder, exist_ok=True)
        good = plant(name, [])
        lines = ['main => ' + ref.outcome(good)[0]]
        lines += [f'{p} => {ref.outcome(with_main(ref.read(good), p))[0]}' for p in t['probes']]
        wrong = [x for x in lines if ' => value ' not in x]
        if wrong:
            sys.exit(f'{name}: {wrong}\n' + '\n'.join(ref.outcome(good)))
        for file, body in (('good.mlt', good), ('bad.mlt', plant(name, range(len(t['faults'])))), ('probes.txt', '\n'.join(lines) + '\n')):
            open(os.path.join(folder, file), 'w', encoding='ascii').write(body)
        print(name, good.count('\n'), 'lines', len(t['faults']), 'faults', len(t['probes']), 'probes', lines[0])


if __name__ == '__main__':
    main()
