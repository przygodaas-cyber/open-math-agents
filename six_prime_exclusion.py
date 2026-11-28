#!/usr/bin/env python3
"""Exact finite certificate for six new simple odd primes in the 607 branch.

Run with Python 3.9 or newer: python3 six_prime_exclusion.py
No external packages, randomness, floating-point bounds or primality oracles.

Inputs. The seven primes in CORE have exponent one. The only other odd
prime with exponent > 1 is z >= 65537, with z = 2 mod 3 and exponent >= 2.
There are exactly six additional odd prime divisors p[0] < ... < p[5],
all simple and 1 mod 3. The exponent a of 2 is >= 48. Unitary perfection
means product_(q^e || n) (1+q^(-e)) = 2, equivalently the integer identity
product_(q^e || n) (1+q^e) = 2n.

Completeness. At a prefix with weight B = product (1+1/p), k slots left,
let T = 2 / product_(c in CORE)(1+1/c) and H = (1+2^(-48))(1+65537^(-2)).
The next p satisfies B(1+1/p) < T <= B H (1+1/p)^k. The strict lower
bound holds even in the last slot because the 2 and z factors exceed 1.
The upper bound follows from monotonicity for the remaining primes.
The candidate_bounds function uses these inequalities with exact fractions.

The factors c+1 from CORE exhaust the right side's sole copies of the odd
primes 3,5,7,19. Any new simple p+1 must therefore be 2^j d z^b, j>=1,
where d is a squarefree product of unused 31,223,607 and earlier simple
primes. Every odd divisor of p+1 is smaller than p. Used simple factors
are removed globally. We omit any consumption by the dyadic and repeated
rows, enlarging the search. Before z occurs, all possible z are considered
if b>0. In that case (p+1)/z is even and is 1 mod 3, hence >=4.
All powers z^b, including b=0, are generated up to the interval endpoint.
Every prime test uses exact division through the integer square root.

The last interval on every branch is independently scanned by direct
trial division of q+1, rather than by the subset generator. No lower bound
on the largest simple prime and no extra congruence on z are assumed.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from time import perf_counter

CORE = (3, 5, 7, 19, 31, 223, 607)
MIN_Z = 65537
SLOTS = 6


def factor_ratio(p):
    return Fraction(p + 1, p)


TARGET = 2 / prod(factor_ratio(p) for p in CORE)
CORRECTION = factor_ratio(2**48) * factor_ratio(MIN_Z**2)


@lru_cache(None)
def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def factorize(n):
    out = Counter()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            out[divisor] += 1
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        out[n] += 1
    return out


def candidate_bounds(weight, slots, previous):
    excess = TARGET / weight - 1
    if excess <= 0:
        raise ArithmeticError("a visited prefix already exceeds the target")
    lower = max(previous + 1, excess.denominator // excess.numerator + 1)
    if weight * CORRECTION >= TARGET:
        raise ArithmeticError("the upper-bound inequality needs another argument")

    def possible(p):
        return weight * CORRECTION * factor_ratio(p)**slots >= TARGET

    left, right = 0, 1
    while possible(right):
        right *= 2
    while right - left > 1:
        mid = (left + right) // 2
        if possible(mid):
            left = mid
        else:
            right = mid
    return lower, left


def simple_parts(available, limit):
    for size in range(len(available) + 1):
        for used in combinations(available, size):
            odd_part = prod(used)
            if 2 * odd_part <= limit:
                yield odd_part, tuple(q for q in available if q not in used)


def signed_rows(lower, upper, available, z):
    """Generate the prime p, updated simple budget, and known z (or None)."""
    parts = list(simple_parts(available, upper + 1))

    def with_power(power, known_z):
        for odd_part, remaining in parts:
            value = 2 * odd_part * power
            while value <= upper + 1:
                p = value - 1
                if p >= lower and p % 3 == 1 and is_prime(p):
                    yield p, remaining + (p,), known_z
                value *= 2

    yield from with_power(1, z)
    if z is None:
        # MIN_Z is 5 mod 6. Every odd prime 2 mod 3 belongs to this progression.
        choices = (v for v in range(MIN_Z, (upper + 1)//4 + 1, 6) if is_prime(v))
    else:
        choices = (z,)
    for v in choices:
        power = v
        while 2 * power <= upper + 1:
            yield from with_power(power, v)
            power *= v


def direct_final(lower, upper, available, z):
    """Check each integer in the final interval by factoring p+1 in full."""
    out = set()
    for p in range(lower, upper + 1):
        if p % 3 != 1 or not is_prime(p):
            continue
        factors = factorize(p + 1)
        factors.pop(2, None)
        if any(factors[q] > 1 for q in available):
            continue
        for q in available:
            factors.pop(q, None)
        if not factors:
            out.add((p, z))
        elif len(factors) == 1:
            v = next(iter(factors))
            if v >= MIN_Z and v % 3 == 2 and (z is None or v == z):
                out.add((p, v))
    return out


def main():
    started = perf_counter()
    usage = Counter()
    for c in CORE:
        assert is_prime(c)
        usage.update(factorize(c + 1))
    usage.pop(2)
    assert usage == {3: 1, 5: 1, 7: 1, 19: 1}
    assert TARGET == Fraction(4196191, 4194304) and MIN_Z % 6 == 5
    initial = tuple(c for c in CORE if c not in usage)
    visits = Counter()
    final_limits = []
    fifth = defaultdict(list)
    bounds = {}
    finals = []

    def visit(prefix, available, weight, z):
        visits[len(prefix)] += 1
        if len(prefix) == SLOTS:
            finals.append((prefix, z))
            return
        slots = SLOTS - len(prefix)
        lower, upper = candidate_bounds(weight, slots, prefix[-1] if prefix else 1)
        if len(prefix) == 4:
            bounds[prefix] = (lower, upper)
        options = list(signed_rows(lower, upper, available, z))
        assert len(options) == len({(p, known) for p, _, known in options})
        if slots == 1:
            actual = {(p, known) for p, _, known in options}
            assert actual == direct_final(lower, upper, available, z), "final checks disagree"
            final_limits.append((lower, upper))
        for p, remaining, known_z in options:
            if len(prefix) == 4:
                fifth[prefix].append((p, known_z))
            visit(prefix + (p,), remaining, weight * factor_ratio(p), known_z)

    visit((), initial, Fraction(1), None)
    print("T =", TARGET)
    print("prefix counts at depths 0..6:", [visits[d] for d in range(SLOTS + 1)])
    for prefix in sorted(bounds):
        options = fifth[prefix]
        print("after", prefix, "next interval", bounds[prefix],
              "z-free options", [p for p, z in options if z is None],
              "z-bearing options", sum(z is not None for p, z in options))
    print("independently checked final intervals:", len(final_limits))
    print("largest final interval endpoint:", max(hi for _, hi in final_limits))
    print("six-prime completions:", finals)
    print("elapsed seconds:", round(perf_counter() - started, 3))
    if finals:
        raise SystemExit("a six-prime candidate survived")


if __name__ == "__main__":
    main()
