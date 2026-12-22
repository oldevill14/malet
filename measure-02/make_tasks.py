#!/usr/bin/env python3
"""Experiment measure-02: writes the 14 repair tasks into tasks/tNN/ and checks them.

Each task = a correct program (good.mlt), one edit that breaks it (bad.mlt), what the program
is meant to do (intent.txt) and hidden probes (probes.txt: `TYPE|CALL => outcome`).
Checks: good.mlt gives the expected value of main and of every probe; bad.mlt is rejected or stops.
Temporary Python, not in the seed lineage.  Usage: make_tasks.py
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'core'))
import ref

TASKS = [
 dict(intent='clamp(x, lo, hi) keeps x inside lo..hi. score(hits, misses, bonus) is 10 per hit minus 3 per miss, plus 25 when bonus is true, kept inside 0..1000.',
  good='''(fn clamp ((x int) (lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (and (>= result lo) (<= result hi)))
  (if (< x lo) lo (if (> x hi) hi x)))
(fn score ((hits int) (misses int) (bonus bool)) int
  (requires (>= hits 0))
  (requires (>= misses 0))
  (ensures (>= result 0))
  (let base (- (* hits 10) (* misses 3))
    (let extra (if bonus 25 0)
      (clamp (+ base extra) 0 1000))))
(fn main () int (ensures true) (+ (score 12 4 true) (score 3 20 false)))
''', edit=('(clamp (+ base extra) 0 1000)', '(clamp (+ base bonus) 0 1000)'), main='value 133',
  probes=['int|(score 0 0 true) => value 25', 'int|(score 200 0 false) => value 1000', 'int|(clamp -5 0 9) => value 0']),
 dict(intent='total adds three numbers. mean3 is their whole-number average. spread(a, b, c) is the average of the squared distances from mean3 (whole-number division by 3).',
  good='''(fn total ((a int) (b int) (c int)) int
  (ensures (= result (+ a (+ b c))))
  (+ a (+ b c)))
(fn mean3 ((a int) (b int) (c int)) int
  (ensures true)
  (/ (total a b c) 3))
(fn spread ((a int) (b int) (c int)) int
  (requires (and (>= a 0) (and (>= b 0) (>= c 0))))
  (ensures (>= result 0))
  (let m (mean3 a b c)
    (let sq (+ (* (- a m) (- a m)) (+ (* (- b m) (- b m)) (* (- c m) (- c m))))
      (/ sq 3))))
(fn main () int (ensures true) (spread 2 4 9))
''', edit=('''(let sq (+ (* (- a m) (- a m)) (+ (* (- b m) (- b m)) (* (- c m) (- c m))))
      (/ sq 3))''', '''(let total (+ (* (- a m) (- a m)) (+ (* (- b m) (- b m)) (* (- c m) (- c m))))
      (/ total 3))'''), main='value 8',
  probes=['int|(spread 1 1 1) => value 0', 'int|(mean3 10 20 33) => value 21', 'int|(spread 0 0 9) => value 18']),
 dict(intent='tri(n) is 1 + 2 + ... + n. count_tri_below(limit) counts the k from 1 to limit whose tri(k) is smaller than limit.',
  good='''(fn tri ((n int)) int
  (requires (>= n 0))
  (ensures (= result (/ (* n (+ n 1)) 2)))
  (loop i 1 n ((acc 0)) (next (+ acc i))))
(fn count_tri_below ((limit int)) int
  (requires (>= limit 0))
  (ensures (>= result 0))
  (loop k 1 limit ((count 0) (last 0))
    (let t (tri k)
      (next (if (< t limit) (+ count 1) count) t))))
(fn main () int (ensures true) (count_tri_below 30))
''', edit=('((count 0) (last 0))', '((count 0) (last count))'), main='value 7',
  probes=['int|(count_tri_below 1) => value 0', 'int|(count_tri_below 11) => value 4', 'int|(tri 10) => value 55']),
 dict(intent='fib(n) is the n-th Fibonacci number (fib(0) = 0, fib(1) = 1). fib_sum_even(n) adds the even ones among fib(1) .. fib(n).',
  good='''(fn fib ((n int)) int
  (requires (>= n 0))
  (requires (<= n 90))
  (ensures (>= result 0))
  (loop i 1 n ((a 0) (b 1)) (next b (+ a b))))
(fn fib_sum_even ((n int)) int
  (requires (>= n 0))
  (requires (<= n 90))
  (ensures (>= result 0))
  (loop i 1 n ((sum 0) (a 0) (b 1))
    (let c (+ a b)
      (next (if (= (% b 2) 0) (+ sum b) sum) b c))))
(fn main () int (ensures true) (fib_sum_even 10))
''', edit=('(next (if (= (% b 2) 0) (+ sum b) sum) b c)', '(next (if (= (% b 2) 0) (+ sum b) sum) c)'), main='value 44',
  probes=['int|(fib_sum_even 3) => value 2', 'int|(fib_sum_even 0) => value 0', 'int|(fib 10) => value 55']),
 dict(intent='is_leap(y) tells whether year y is a leap year. days_in_month(y, m) is the number of days of month m in year y. day_of_year(y, m, d) is the position of that date in its year (1 January is 1).',
  good='''(fn is_leap ((y int)) bool
  (requires (> y 0))
  (ensures true)
  (or (and (= (% y 4) 0) (!= (% y 100) 0)) (= (% y 400) 0)))
(fn days_in_month ((y int) (m int)) int
  (requires (> y 0))
  (requires (and (>= m 1) (<= m 12)))
  (ensures (and (>= result 28) (<= result 31)))
  (if (= m 2)
    (if (is_leap y) 29 28)
    (if (or (= m 4) (or (= m 6) (or (= m 9) (= m 11)))) 30 31)))
(fn day_of_year ((y int) (m int) (d int)) int
  (requires (> y 0))
  (requires (and (>= m 1) (<= m 12)))
  (requires (and (>= d 1) (<= d 31)))
  (ensures (>= result 1))
  (+ d (loop k 1 (- m 1) ((acc 0)) (next (+ acc (days_in_month y k))))))
(fn main () int (ensures true) (day_of_year 2024 3 1))
''', move=('(fn days_in_month', '(fn day_of_year', '(fn main'), main='value 61',
  probes=['int|(day_of_year 2023 12 31) => value 365', 'int|(days_in_month 1900 2) => value 28', 'int|(day_of_year 2000 3 1) => value 61']),
 dict(intent='isqrt(n) is the largest r with r * r <= n, for n from 0 to 1000000. is_square(n) tells whether n is a perfect square. count_squares(lo, hi) counts the perfect squares from lo to hi.',
  good='''(fn isqrt ((n int)) int
  (requires (>= n 0))
  (requires (<= n 1000000))
  (ensures (<= (* result result) n))
  (loop i 1 1000 ((r 0)) (next (if (<= (* i i) n) i r))))
(fn is_square ((n int)) bool
  (requires (>= n 0))
  (requires (<= n 1000000))
  (ensures true)
  (let r (isqrt n) (= (* r r) n)))
(fn count_squares ((lo int) (hi int)) int
  (requires (>= lo 0))
  (requires (<= hi 1000000))
  (ensures (>= result 0))
  (loop k lo hi ((c 0)) (next (if (is_square k) (+ c 1) c))))
(fn main () int (ensures true) (count_squares 10 50))
''', edit=('''  (requires (<= n 1000000))
  (ensures (<= (* result result) n))
  (loop i 1 1000''', '''  (ensures (<= (* result result) n))
  (requires (<= n 1000000))
  (loop i 1 1000'''), main='value 4',
  probes=['int|(isqrt 99) => value 9', 'int|(count_squares 0 1) => value 2', 'bool|(is_square 144) => value true']),
 dict(intent='max2 and min2 pick the larger and the smaller of two numbers. clamp(x, lo, hi) keeps x inside lo..hi. range3 is largest minus smallest of three numbers. normalize(x, a, b, c) places x on a 0..100 scale where the smallest of a, b, c is 0 and the largest is 100, kept inside 0..100; it is 0 when a, b, c are all equal.',
  good='''(fn max2 ((a int) (b int)) int
  (ensures (and (>= result a) (>= result b)))
  (if (> a b) a b))
(fn min2 ((a int) (b int)) int
  (ensures (and (<= result a) (<= result b)))
  (if (< a b) a b))
(fn clamp ((x int) (lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (and (>= result lo) (<= result hi)))
  (max2 lo (min2 x hi)))
(fn range3 ((a int) (b int) (c int)) int
  (ensures (>= result 0))
  (- (max2 a (max2 b c)) (min2 a (min2 b c))))
(fn normalize ((x int) (a int) (b int) (c int)) int
  (ensures (and (>= result 0) (<= result 100)))
  (let lo (min2 a (min2 b c))
    (let r (range3 a b c)
      (if (= r 0) 0 (clamp (/ (* (- x lo) 100) r) 0 100)))))
(fn main () int (ensures true) (normalize 7 2 10 4))
''', edit=('(clamp (/ (* (- x lo) 100) r) 0 100)', '(clamp (/ (* (- x lo) 100) r) 100)'), main='value 62',
  probes=['int|(normalize 50 2 10 4) => value 100', 'int|(normalize 5 5 5 5) => value 0', 'int|(range3 3 9 -1) => value 10']),
 dict(intent='mul_mod(a, b, m) is a * b modulo m for 0 <= a, b < m <= 1000000. pow_mod(base, e, m) is base to the power e, modulo m, for any e from 0 up; e can be in the hundreds.',
  good='''(fn mul_mod ((a int) (b int) (m int)) int
  (requires (> m 0))
  (requires (<= m 1000000))
  (requires (and (>= a 0) (< a m)))
  (requires (and (>= b 0) (< b m)))
  (ensures (and (>= result 0) (< result m)))
  (% (* a b) m))
(fn pow_mod ((base int) (e int) (m int)) int
  (requires (> m 1))
  (requires (<= m 1000000))
  (requires (>= e 0))
  (requires (>= base 0))
  (ensures (and (>= result 0) (< result m)))
  (loop i 1 e ((acc 1)) (next (mul_mod acc (% base m) m))))
(fn main () int (ensures true) (pow_mod 7 200 999983))
''', edit=('(loop i 1 e ((acc 1)) (next (mul_mod acc (% base m) m)))', '(% (loop i 1 e ((acc 1)) (next (* acc base))) m)'), main=None,
  probes=['int|(pow_mod 2 10 1000) => value 24', 'int|(pow_mod 3 0 7) => value 1', 'int|(pow_mod 10 300 999983) => ?']),
 dict(intent='sum_range(lo, hi) adds the whole numbers from lo to hi. sum_odd_squares(n) adds the squares of the first n odd numbers: 1*1 + 3*3 + 5*5 + ...',
  good='''(fn sum_range ((lo int) (hi int)) int
  (requires (<= lo hi))
  (ensures (= result (/ (* (+ lo hi) (+ (- hi lo) 1)) 2)))
  (loop i lo hi ((acc 0)) (next (+ acc i))))
(fn sum_odd_squares ((n int)) int
  (requires (>= n 1))
  (requires (<= n 1000))
  (ensures (= result (/ (* n (- (* 4 (* n n)) 1)) 3)))
  (loop k 1 n ((acc 0))
    (let odd (- (* 2 k) 1)
      (next (+ acc (* odd odd))))))
(fn main () int (ensures true) (+ (sum_range 3 9) (sum_odd_squares 5)))
''', edit=('(let odd (- (* 2 k) 1)', '(let odd (+ (* 2 k) 1)'), main='value 207',
  probes=['int|(sum_odd_squares 1) => value 1', 'int|(sum_odd_squares 3) => value 35', 'int|(sum_range -2 2) => value 0']),
 dict(intent='pct(part, whole) is part as a whole-number percentage of whole. grade(p) turns a percentage into 4 (80 and up), 3 (65 and up), 2 (50 and up) or 1. class_grade(passed, enrolled, late) grades the share of enrolled students who passed and were not late.',
  good='''(fn pct ((part int) (whole int)) int
  (requires (> whole 0))
  (requires (and (>= part 0) (<= part whole)))
  (ensures (and (>= result 0) (<= result 100)))
  (/ (* part 100) whole))
(fn grade ((p int)) int
  (requires (and (>= p 0) (<= p 100)))
  (ensures (and (>= result 1) (<= result 4)))
  (if (>= p 80) 4 (if (>= p 65) 3 (if (>= p 50) 2 1))))
(fn class_grade ((passed int) (enrolled int) (late int)) int
  (requires (> enrolled 0))
  (requires (and (>= passed 0) (<= passed enrolled)))
  (requires (and (>= late 0) (<= late passed)))
  (ensures (and (>= result 1) (<= result 4)))
  (grade (pct (- passed late) enrolled)))
(fn main () int (ensures true) (class_grade 27 30 3))
''', edit=('(grade (pct (- passed late) enrolled))', '(grade (pct enrolled (- passed late)))'), main='value 4',
  probes=['int|(class_grade 15 30 0) => value 2', 'int|(class_grade 30 30 30) => value 1', 'int|(pct 1 3) => value 33']),
 dict(intent='digits(n) is how many decimal digits n has; digits(0) is 1. digit_sum(n) adds the digits of n. avg_digit_x100(n) is 100 times the average digit of n, as a whole number.',
  good='''(fn digits ((n int)) int
  (requires (>= n 0))
  (ensures (>= result 1))
  (loop i 1 18 ((count 1) (rest (/ n 10)))
    (next (if (> rest 0) (+ count 1) count) (/ rest 10))))
(fn digit_sum ((n int)) int
  (requires (>= n 0))
  (ensures (>= result 0))
  (loop i 1 19 ((sum 0) (rest n))
    (next (+ sum (% rest 10)) (/ rest 10))))
(fn avg_digit_x100 ((n int)) int
  (requires (>= n 0))
  (ensures (and (>= result 0) (<= result 900)))
  (/ (* (digit_sum n) 100) (digits n)))
(fn main () int (ensures true) (+ (avg_digit_x100 9075) (avg_digit_x100 0)))
''', edit=('''  (ensures (>= result 1))
  (loop i 1 18 ((count 1) (rest (/ n 10)))''', '''  (ensures (>= result 0))
  (loop i 1 19 ((count 0) (rest n))'''), main='value 525',
  probes=['int|(digits 0) => value 1', 'int|(avg_digit_x100 5) => value 500', 'int|(digits 1000) => value 4']),
 dict(intent='collatz_next(n) is n / 2 when n is even and 3 * n + 1 when n is odd. collatz_steps(start) counts how many times collatz_next must be applied to reach 1, for start from 1 to 1000 (never more than 200 times).',
  good='''(fn collatz_next ((n int)) int
  (requires (>= n 1))
  (ensures (>= result 1))
  (if (= (% n 2) 0) (/ n 2) (+ (* 3 n) 1)))
(fn collatz_steps ((start int)) int
  (requires (>= start 1))
  (requires (<= start 1000))
  (ensures (>= result 0))
  (loop i 1 200 ((steps 0) (cur start))
    (let nx (collatz_next cur)
      (next (if (= cur 1) steps (+ steps 1)) (if (= cur 1) 1 nx)))))
(fn main () int (ensures true) (collatz_steps 27))
''', edit=('''(let nx (collatz_next cur)
      (next (if (= cur 1) steps (+ steps 1)) (if (= cur 1) 1 nx))''', '''(let next (collatz_next cur)
      (next (if (= cur 1) steps (+ steps 1)) (if (= cur 1) 1 next))'''), main='value 111',
  probes=['int|(collatz_steps 1) => value 0', 'int|(collatz_steps 6) => value 8', 'int|(collatz_next 7) => value 22']),
 dict(intent='gcd and lcm are the greatest common divisor and the least common multiple of two positive numbers. reduce_sum(n1, d1, n2, d2) adds the fractions n1/d1 and n2/d2, reduces the sum to lowest terms p/q, and gives p * 1000 + q.',
  good='''(fn gcd ((a int) (b int)) int
  (requires (and (> a 0) (> b 0)))
  (ensures (> result 0))
  (loop i 1 100 ((x a) (y b))
    (next (if (= y 0) x y) (if (= y 0) 0 (% x y)))))
(fn lcm ((a int) (b int)) int
  (requires (and (> a 0) (> b 0)))
  (requires (and (<= a 100000) (<= b 100000)))
  (ensures (>= result a))
  (let g (gcd a b) (* (/ a g) b)))
(fn reduce_sum ((n1 int) (d1 int) (n2 int) (d2 int)) int
  (requires (and (> n1 0) (> n2 0)))
  (requires (and (> d1 0) (> d2 0)))
  (requires (and (<= d1 1000) (<= d2 1000)))
  (ensures (> result 0))
  (let d (lcm d1 d2)
    (let n (+ (* n1 (/ d d1)) (* n2 (/ d d2)))
      (let g (gcd n d)
        (+ (* (/ n g) 1000) (/ d g))))))
(fn main () int (ensures true) (reduce_sum 1 6 1 3))
''', edit=('''(let n (+ (* n1 (/ d d1)) (* n2 (/ d d2)))
      (let g (gcd n d)
        (+ (* (/ n g) 1000) (/ d g))))))''', '''(let n (+ (* n1 (/ d d1)) (* n2 (/ d d2)))
      (let g (gcd n d))
        (+ (* (/ n g) 1000) (/ d g)))))'''), main='value 1002',
  probes=['int|(reduce_sum 1 2 1 2) => value 1001', 'int|(lcm 4 6) => value 12', 'int|(gcd 12 18) => value 6']),
 dict(intent='is_prime(n) tells whether n is a prime number, for n from 0 to 10000. count_primes(lo, hi) counts the primes from lo to hi. twin_count(hi) counts the k from 2 to hi where both k and k + 2 are prime.',
  good='''(fn is_prime ((n int)) bool
  (requires (>= n 0))
  (requires (<= n 10000))
  (ensures (or (not result) (>= n 2)))
  (and (>= n 2)
    (loop d 2 100 ((ok true))
      (next (and ok (or (> (* d d) n) (!= (% n d) 0)))))))
(fn count_primes ((lo int) (hi int)) int
  (requires (>= lo 0))
  (requires (<= hi 10000))
  (ensures (>= result 0))
  (loop k lo hi ((c 0)) (next (if (is_prime k) (+ c 1) c))))
(fn twin_count ((hi int)) int
  (requires (>= hi 2))
  (requires (<= hi 9998))
  (ensures (>= result 0))
  (loop k 2 hi ((c 0))
    (next (if (and (is_prime k) (is_prime (+ k 2))) (+ c 1) c))))
(fn main () int (ensures true) (+ (count_primes 1 30) (twin_count 30)))
''', edit=('(ensures (or (not result) (>= n 2)))', '(ensures (or (not result) (>= result 2)))'), main='value 15',
  probes=['int|(count_primes 0 1) => value 0', 'int|(twin_count 10) => value 2', 'bool|(is_prime 97) => value true']),
]


def with_main(prog, probe):
    """The program with its main replaced by the probe's main."""
    typ, call = probe.split(' => ')[0].split('|')
    return prog[:prog.index('(fn main')] + f'(fn main () {typ} (ensures true) {call})\n'


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    bad_count = 0
    for i, t in enumerate(TASKS, 1):
        good = t['good']
        if 'edit' in t:
            assert good.count(t['edit'][0]) == 1, f't{i:02}: edit text must appear once'
            bad = good.replace(*t['edit'])
        else:  # move: put the block starting at b in front of the block starting at a
            a, b, c = (good.index(s) for s in t['move'])
            bad = good[:a] + good[b:c] + good[a:b] + good[c:]
        got = ref.outcome(good)[0]
        if t['main'] is None:
            t['main'] = got
        assert got == t['main'], f't{i:02}: good main gives {got}, want {t["main"]}'
        probes = []
        for p in t['probes']:
            v = ref.outcome(with_main(good, p))[0]
            if p.endswith('=> ?'):
                p = p[:-1] + v
            assert v.startswith('value') and p.endswith('=> ' + v), f't{i:02}: probe {p} gives {v}'
            probes.append(p)
        b = ref.outcome(bad)[0]
        assert b in ('reject', 'stop'), f't{i:02}: bad program gives {b}'
        bad_count += 1
        d = os.path.join(here, 'tasks', f't{i:02}')
        os.makedirs(d, exist_ok=True)
        for name, body in (('good.mlt', good), ('bad.mlt', bad), ('intent.txt', t['intent'] + '\n'),
                           ('probes.txt', f"main => {t['main']}\n" + '\n'.join(probes) + '\n')):
            open(os.path.join(d, name), 'w', encoding='ascii').write(body)
        print(f't{i:02} ok: good {t["main"]}, bad {b}')
    print(f'{bad_count} tasks written')


if __name__ == '__main__':
    main()
