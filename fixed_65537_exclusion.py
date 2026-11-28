#!/usr/bin/env python3
"""Finite certificate: no solution with z=65537 and at most 128 extra simple primes.

Run: python3 fixed_65537_exclusion.py
Requires Python 3.9+ and its standard library. A limit or an unresolved
branch stops the run with an error. Elapsed time is purely informational.

Hypothetical root conditions, derived separately in the accompanying proof:
* Seven simple odd primes are 3,5,7,19,31,223,607. Further simple odd primes
  p are all 1 mod 3. The sole repeated odd prime is z=65537, with exponent e.
* With a the dyadic exponent, the residual abundancy identity is
    T = (1+2^(-a)) (1+z^(-e)) product_p(1+1/p).
* 128 | e, v_z(2^a+1)=1, a >= 48, and a = 16 mod 32. Valuations in the
  integer unitary divisor identity therefore give
    e = 1 + sum_p v_z(p+1),     a = 23 + sum_p v_2(p+1).
* The core successors c+1 exhaust the single available copies of 3,5,7,19.
  Thus the successor of each additional simple prime is 2^j z^b d, where
  j>=1 and d is a squarefree product of the remaining 31,223,607 and
  previously visited simple primes. No later prime divides an earlier p+1.
  Sources outside these successors can consume a simple prime; ignoring
  that consumption only enlarges the search.

At each prefix we first test whether it could be a completed solution.
If it continues, let m be the maximum number of remaining primes, B the
prefix abundancy, and b the cumulative exponent of z in its successors.
The missing z-valuation forces at least one remaining prime >= L, where
L = 2*z^ceil((least multiple of 128 >= 1+b, minus 1+b)/m) - 1.
The implementation also raises L to the next admissible ordering threshold.

Write R(x)=1+1/x and H for an upper bound on the dyadic and z corrections.
Then B R(p)<T, while T <= B H R(p)^m and T <= B H R(L) R(p)^(m-1)
for the next prime p. For either upper inequality T <= C R(p)^s with C<T,
Bernoulli's inequality gives C/T >= (1-1/(p+1))^s >= 1-s/(p+1).
Hence p <= floor(s*T/(T-C))-1. All bounds use exact rational arithmetic.
Integer comparisons and Fermat compositeness witnesses are the only filters
for prime candidates. Probable primes are retained, including any pseudoprimes.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import prod
from time import perf_counter

CORE = (3, 5, 7, 19, 31, 223, 607)
Z = 65537
MAX_PRIMES = 128
TIME_LIMIT = 40
NODE_LIMIT = 100000
CANDIDATE_LIMIT = 10**40


def ratio(x):
    return 1 + Fraction(1, x)


TARGET = 2 / prod(ratio(p) for p in CORE)


@lru_cache(None)
def may_be_prime(n):
    """Every rejected n has an exact small divisor or a Fermat witness."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        if n % p == 0:
            return n == p
    return all(pow(base, n-1, n) == 1 for base in (2, 3, 5, 7, 11))


def simple_products(available, limit, i=0, value=1, unused=()):
    if i == len(available):
        yield value, unused
        return
    p = available[i]
    yield from simple_products(available, limit, i+1, value, unused+(p,))
    if 2*value*p <= limit:
        yield from simple_products(available, limit, i+1, value*p, unused)


def options(lower, upper, available):
    for d, unused in simple_products(available, upper+1):
        z_power = 0
        while 2*d <= upper+1:
            # Least j >= 1 for which 2^j d >= lower+1.
            exponent = max(1, ((lower+d)//d - 1).bit_length())
            p = (d << exponent) - 1
            while p <= upper:
                if p >= lower and p % 3 == 1 and may_be_prime(p):
                    yield p, unused+(p,), exponent, z_power
                exponent += 1
                p = (d << exponent) - 1
            d *= Z
            z_power += 1


class Certificate:
    def __init__(self):
        self.visits = Counter()
        self.max_upper = 0
        self.started = perf_counter()

    def visit(self, prefix, available, weight, dyadic_sum, z_sum):
        depth = len(prefix)
        self.visits[depth] += 1
        if sum(self.visits.values()) > NODE_LIMIT or perf_counter()-self.started > TIME_LIMIT:
            raise RuntimeError("resource cap, certificate incomplete")
        a_if_done = 23 + dyadic_sum
        e_if_done = 1 + z_sum
        if a_if_done >= 48 and a_if_done % 32 == 16 and e_if_done % 128 == 0:
            if weight * ratio(2**a_if_done) * ratio(Z**e_if_done) == TARGET:
                raise RuntimeError(f"completed candidate {prefix}: exclusion failed")
        remaining = MAX_PRIMES-depth
        if remaining == 0:
            return

        # A continuation uses at least one more v2, even if fewer than
        # the allocated slots are filled. Round up to the required residue.
        a_min = max(48, a_if_done+1)
        a_min += (16-a_min) % 32
        e_min = 128*((e_if_done+127)//128)
        missing = e_min-e_if_done
        largest_exponent = (missing+remaining-1)//remaining
        previous = prefix[-1] if prefix else 0
        largest_min = max(previous+1, 2*Z**largest_exponent-1)

        # Replacing denominators by smaller powers of two relaxes upper bounds.
        h = ratio(2**min(a_min, 256)) * ratio(2**min(16*e_min, 256))
        basic = weight*h
        forced = basic*ratio(min(largest_min, 2**256))
        if not weight < TARGET:
            raise RuntimeError("invalid prefix weight")
        lower = max(previous+1, int(1/(TARGET/weight-1))+1)

        if remaining == 1 and forced < TARGET:
            return
        if basic >= TARGET:
            raise RuntimeError(f"no finite upper bound after {prefix}")
        upper = int(remaining*TARGET/(TARGET-basic))-1
        if forced < TARGET:
            upper = min(upper, int((remaining-1)*TARGET/(TARGET-forced))-1)
        if upper < lower:
            return
        if upper > CANDIDATE_LIMIT:
            raise RuntimeError(f"candidate cap after {prefix}: {upper}")
        self.max_upper = max(self.max_upper, upper)
        for p, reduced, v2, vz in options(lower, upper, available):
            self.visit(prefix+(p,), reduced, weight*ratio(p), dyadic_sum+v2, z_sum+vz)


def main():
    core_two = sum(((c+1) & -(c+1)).bit_length()-1 for c in CORE)
    if core_two != 23 or TARGET != Fraction(4196191, 4194304):
        raise RuntimeError("invalid core input")
    run = Certificate()
    run.visit((), (31, 223, 607), Fraction(1), 0, 0)
    print("excluded every number of additional simple primes from 0 through", MAX_PRIMES)
    print("visited prefixes:", sum(run.visits.values()))
    print("maximum prefix depth:", max(run.visits))
    print("largest next-prime upper bound:", run.max_upper)
    print("unfinished branches: 0")
    print("elapsed seconds:", round(perf_counter()-run.started, 3))


if __name__ == "__main__":
    main()
