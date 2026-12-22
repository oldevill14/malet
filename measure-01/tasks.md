# Ten tasks

Write each task in its own file, named `t01`, `t02`, ... `t10` with the file ending the manual gives. Use exactly the function names, parameter order and types shown. Write the stated input limits as `requires`. Every function needs at least one `ensures` that says something true about the result.

1. `max3(a: int, b: int, c: int) -> int` — the largest of the three numbers.
2. `sum_even(n: int) -> int` — for 0 <= n <= 1000000, the sum of all even numbers from 1 to n.
3. `factorial(n: int) -> int` — for 0 <= n <= 20, n factorial. factorial(0) is 1.
4. `fib(n: int) -> int` — for 0 <= n <= 90, the n-th Fibonacci number. fib(0) is 0, fib(1) is 1.
5. `gcd(a: int, b: int) -> int` — for 1 <= a <= 1000000 and 1 <= b <= 1000000, the greatest common divisor.
6. `is_prime(n: int) -> bool` — for 0 <= n <= 100000, whether n is a prime number. 0 and 1 are not prime.
7. `pow_mod(b: int, e: int, m: int) -> int` — for 2 <= m <= 1000000000, 0 <= b < m and 0 <= e <= 1000, the value of b to the power e, modulo m. Any number to the power 0 is 1.
8. `digit_sum(n: int) -> int` — for 0 <= n <= 1000000000000000000, the sum of the decimal digits of n.
9. `collatz_steps(n: int) -> int` — for 1 <= n <= 1000, the number of steps to reach 1, where one step turns an even number x into x / 2 and an odd number x into 3 * x + 1. collatz_steps(1) is 0. In this range it never takes more than 178 steps.
10. Two functions in one file. `sum_divisors(n: int) -> int` — for 1 <= n <= 10000, the sum of the positive divisors of n that are smaller than n. Then `is_perfect(n: int) -> bool` — for 1 <= n <= 10000, whether sum_divisors(n) equals n. `is_perfect` must call `sum_divisors`.
