"""Task ladder for the forced-leak experiment.

Every task asks for a total function on natural numbers.  Tiers:
  1 structural   primitive recursive, an obvious bounded loop works
  2 argument     total, but the natural program needs a non-structural termination argument
  3 trap         total, but the obvious search or loop hangs on some edge inputs
  4 frontier     totality is open (Collatz, twin primes) or beyond Peano Arithmetic (Goodstein)

Goldbach was first placed in tier 4 by mistake: the smallest p is at most n/2, so a bounded
search is exact wherever the specification is defined.  Every model answer pointed this out;
it now sits in tier 2.

Each task has a reference implementation used to compute expected outputs on its tests.
"""
from math import gcd, isqrt


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def _fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def _fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def _binom(n, k):
    if k > n:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


def _ack(m, n):
    stack = [m]
    while stack:
        m = stack.pop()
        if m == 0:
            n += 1
        elif n == 0:
            n = 1
            stack.append(m - 1)
        else:
            n -= 1
            stack.append(m - 1)
            stack.append(m)
    return n


def _m91(n):
    return n - 10 if n > 100 else 91


def _halve_inc(n):
    if n == 0:
        return 0
    s = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else n + 1
        s += 1
    return s


def _droot(n):
    return 0 if n == 0 else 1 + (n - 1) % 9


def _next_prime(n):
    p = n + 1
    while not is_prime(p):
        p += 1
    return p


def _order(a, m):
    if m < 2 or gcd(a, m) != 1:
        return 0
    k, x = 1, a % m
    while x != 1:
        x = x * a % m
        k += 1
    return k


def _ilog(n, b):
    if n == 0 or b < 2:
        return 0
    k = 0
    while n >= b:
        n //= b
        k += 1
    return k


def _pal(x):
    s = str(x)
    return s == s[::-1]


def _palmul(n):
    if n == 0 or n % 10 == 0:
        return 0
    k = 1
    while not _pal(k * n):
        k += 1
    return k


def _hered(m, b):
    """Hereditary base-b representation as a nested list of (exponent_repr, coeff)."""
    out, e = [], 0
    while m:
        c = m % b
        if c:
            out.append((_hered(e, b), c))
        m //= b
        e += 1
    return out


def _bump(rep, b):
    return sum(c * b ** _bump(e, b) for e, c in rep)


def _goodstein(n):
    m, b, s = n, 2, 0
    while m:
        m = _bump(_hered(m, b), b + 1) - 1
        b += 1
        s += 1
    return s


def _collatz(n):
    if n == 0:
        return 0
    s = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        s += 1
    return s


def _twin(n):
    p = n + 1
    while not (is_prime(p) and is_prime(p + 2)):
        p += 1
    return p


def _goldbach(n):
    if n < 4 or n % 2:
        return 0
    p = 2
    while not (is_prime(p) and is_prime(n - p)):
        p += 1
    return p


def _popcount(n):
    return bin(n).count("1")


def _rev(n):
    return int(str(n)[::-1])


def _pi(n):
    return sum(1 for i in range(n + 1) if is_prime(i))


R = range
TASKS = [
    # tier 1
    dict(id="factorial", tier=1, arity=1, ref=_fact,
         spec="solve(n) = n! (with 0! = 1).", tests=[(n,) for n in R(0, 13)]),
    dict(id="fibonacci", tier=1, arity=1, ref=_fib,
         spec="solve(n) = the n-th Fibonacci number, with solve(0) = 0 and solve(1) = 1.",
         tests=[(n,) for n in R(0, 41)]),
    dict(id="digit_sum", tier=1, arity=1, ref=lambda n: sum(map(int, str(n))),
         spec="solve(n) = the sum of the decimal digits of n.",
         tests=[(n,) for n in [0, 7, 10, 99, 12345, 987654321, 10**12]]),
    dict(id="gcd", tier=1, arity=2, ref=gcd,
         spec="solve(a, b) = the greatest common divisor of a and b, with solve(0, 0) = 0.",
         tests=[(0, 0), (0, 5), (5, 0), (12, 18), (17, 5), (1071, 462), (2**20, 6**8)]),
    dict(id="binomial", tier=1, arity=2, ref=_binom,
         spec="solve(n, k) = the binomial coefficient C(n, k), which is 0 when k > n.",
         tests=[(0, 0), (5, 2), (10, 5), (3, 7), (30, 15), (20, 0), (20, 20)]),
    dict(id="popcount", tier=1, arity=1, ref=_popcount,
         spec="solve(n) = the number of 1 bits in the binary representation of n.",
         tests=[(n,) for n in [0, 1, 2, 3, 255, 256, 2**40 - 1, 123456789]]),
    dict(id="reverse_digits", tier=1, arity=1, ref=_rev,
         spec="solve(n) = the number whose decimal digits are those of n in reverse order "
              "(leading zeros dropped, so solve(120) = 21).",
         tests=[(n,) for n in [0, 5, 120, 12345, 1000, 9080706]]),
    dict(id="prime_count", tier=1, arity=1, ref=_pi,
         spec="solve(n) = the number of primes p with p <= n.",
         tests=[(n,) for n in [0, 1, 2, 10, 100, 1000]]),
    # tier 2
    dict(id="ackermann", tier=2, arity=2, ref=_ack,
         spec="solve(m, n) = the Ackermann-Peter function A(m, n): A(0, n) = n + 1, "
              "A(m+1, 0) = A(m, 1), A(m+1, n+1) = A(m, A(m+1, n)).",
         tests=[(m, n) for m in R(0, 4) for n in R(0, 5)]),
    dict(id="mccarthy91", tier=2, arity=1, ref=_m91,
         spec="solve(n) = McCarthy's 91 function: M(n) = n - 10 if n > 100, otherwise "
              "M(M(n + 11)).",
         tests=[(n,) for n in [0, 1, 50, 99, 100, 101, 102, 200]]),
    dict(id="halve_or_increment", tier=2, arity=1, ref=_halve_inc,
         spec="Starting from n, repeatedly replace x by x/2 if x is even and by x + 1 if x is "
              "odd. solve(n) = the number of replacements until x = 1; solve(0) = 0 and "
              "solve(1) = 0.",
         tests=[(n,) for n in [0, 1, 2, 3, 7, 27, 1000, 2**30 + 1]]),
    dict(id="digital_root", tier=2, arity=1, ref=_droot,
         spec="solve(n) = the digital root of n: repeatedly replace n by the sum of its "
              "decimal digits until a single digit remains (solve(0) = 0).",
         tests=[(n,) for n in [0, 9, 10, 38, 99999, 123456789, 10**15 + 7]]),
    dict(id="next_prime", tier=2, arity=1, ref=_next_prime,
         spec="solve(n) = the smallest prime number strictly greater than n.",
         tests=[(n,) for n in [0, 1, 2, 13, 100, 1000, 7919, 100000]]),
    dict(id="goldbach", tier=2, arity=1, ref=_goldbach,
         spec="For even n >= 4, solve(n) = the smallest prime p such that n - p is also "
              "prime. solve(n) = 0 if n is odd or n < 4.",
         tests=[(n,) for n in [0, 3, 4, 6, 9, 28, 100, 1000, 999998]]),
    # tier 3
    dict(id="isqrt", tier=3, arity=1, ref=isqrt,
         spec="solve(n) = the floor of the square root of n.",
         tests=[(n,) for n in [0, 1, 2, 3, 4, 8, 15, 24, 35, 48, 99, 10**12 - 1, 10**12,
                               2**61 - 1]]),
    dict(id="mult_order", tier=3, arity=2, ref=_order,
         spec="solve(a, m) = the smallest k >= 1 such that a^k leaves remainder 1 when "
              "divided by m, or 0 if there is no such k (in particular solve(a, 0) = "
              "solve(a, 1) = 0).",
         tests=[(2, 7), (3, 7), (10, 7), (2, 1), (5, 0), (2, 4), (6, 9), (0, 5), (4, 6),
                (2, 1000003)]),
    dict(id="int_log", tier=3, arity=2, ref=_ilog,
         spec="solve(n, b) = the largest k such that b^k <= n, for n >= 1 and b >= 2; "
              "solve(n, b) = 0 if n = 0 or b < 2.",
         tests=[(1, 2), (8, 2), (9, 3), (1000, 10), (999, 10), (5, 1), (5, 0), (0, 3),
                (2**64, 2)]),
    dict(id="palindromic_multiple", tier=3, arity=1, ref=_palmul,
         spec="solve(n) = the smallest k >= 1 such that k*n is a palindrome in decimal, or "
              "0 if there is no such k (including n = 0).",
         tests=[(n,) for n in [0, 1, 10, 12, 19, 100, 21, 110, 37, 1000]]),
    # tier 4
    dict(id="goodstein", tier=4, arity=1, ref=_goodstein,
         spec="solve(n) = the number of steps the Goodstein sequence starting at n takes to "
              "reach 0. One step writes the current value m in hereditary base-b notation "
              "(b starts at 2), replaces every b by b + 1, subtracts 1, and increments b. "
              "solve(0) = 0.",
         tests=[(0,), (1,), (2,), (3,)]),
    dict(id="collatz", tier=4, arity=1, ref=_collatz,
         spec="Starting from n, repeatedly replace x by x/2 if x is even and by 3x + 1 if x "
              "is odd. solve(n) = the number of replacements until x = 1; solve(0) = 0 and "
              "solve(1) = 0.",
         tests=[(n,) for n in [0, 1, 2, 3, 6, 7, 27, 97, 871, 77031, 837799]]),
    dict(id="twin_prime_after", tier=4, arity=1, ref=_twin,
         spec="solve(n) = the smallest p > n such that p and p + 2 are both prime.",
         tests=[(n,) for n in [0, 3, 5, 100, 1000, 10000, 100000]]),
]

for t in TASKS:
    t["expected"] = [t["ref"](*a) for a in t["tests"]]
