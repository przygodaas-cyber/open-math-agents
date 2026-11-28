"""Exclude at most 128 extra simple primes in the singleton case with 2^20 | a.

Run with Python 3.8+ beside verify_eight.py. The seven-prime balance and Fermat
seed/supplier are desk notes 213089 and 213225, based on merged reduction
https://github.com/lefttosolve2/open-math-agents/pull/6906 . The split into
z=65537 or v2(a)>=20 is reported in note 205393, citing
https://github.com/lefttosolve2/open-math-agents/pull/42691 . This file checks
the latter case directly. It needs only ord_z(2)=2^(v2(a)+1), which follows
from z dividing F_{v2(a)}, and does not use the stronger congruence from that PR.

Comparing 2-adic valuations in the unitary product identity gives
a=23+sum(v2(p+1) for p in extras): contributions from the seven core rows
sum to 23, the repeated z row contributes 1, and v2(2n)=a+1. If the largest
extra were <2^200, a would be at most 23+200*128 <2^20. Thus there is an
extra >=2^200. The zero-extra case already contradicts a>=2^20.

For any unfinished prefix with r slots available, next prime x, and actual
list of length at most 128, its remaining abundancy product is bounded by
(1+1/x)^(r-1) * (1+1/max(x,2^200)). The last actual prime is at least both
x and 2^200. Fewer actual factors only decrease this upper bound's required
exponents. If the list terminates at x, then x>=2^200 and the same inequality
holds. We check each prefix as a possible completed list before extending
it. The first-supplier scan starts with exponent zero for every row already
seen, as documented in verify_eight.py.
"""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

import verify_eight as base

MAX_EXTRAS = 128
LARGE_PRIME = 2**200
MIN_SEED = 167772161


@lru_cache(None)
def prime(n):
    # Fermat witnesses prove compositeness. All survivors undergo trial division.
    if n < 2:
        return False
    for small in (2, 3, 5, 7, 11, 13):
        if n % small == 0:
            return n == small
        if pow(small, n - 1, n) != 1:
            return False
    return all(n % d for d in range(15, isqrt(n) + 1, 2))


def possible_seeds(max_z):
    seeds = []
    # ord_z(2)=2^(j+1) gives z=1+t*2^21 for j>=20.
    # Since z=2 mod 3 and 2^21=2 mod 3, t=2 mod 3.
    for t in range(2, (max_z - 1) // (1 << 21) + 1, 3):
        z = 1 + (t << 21)
        v = ((z - 1) & -(z - 1)).bit_length() - 1
        residue = pow(2, 1 << 20, z)
        for j in range(20, v):
            if residue == z - 1:
                if prime(z):
                    seeds.append((z, j))
                break
            residue = residue * residue % z
    return seeds


def verify(z=None):
    min_z = MIN_SEED if z is None else z
    envelope = (1 + Fraction(1, 2**200)) * (1 + Fraction(1, min_z**2))
    nodes = 0
    max_first_donor = 0

    def go(xs, available, current, supplied):
        nonlocal nodes, max_first_donor
        remaining = MAX_EXTRAS - len(xs)
        nodes += 1
        if supplied and xs and xs[-1] >= LARGE_PRIME and current < base.TARGET <= current * envelope:
            raise ArithmeticError(f'Unexcluded complete list of {len(xs)} primes: {xs}')
        if not remaining:
            return
        hi = base.next_upper_bound(current, remaining, LARGE_PRIME, envelope)
        gap = base.TARGET / current - 1
        lo = max(xs[-1] + 1 if xs else 1, gap.denominator // gap.numerator + 1,
                 LARGE_PRIME if remaining == 1 else 1)
        if lo > hi:
            return
        if not supplied and hi >= 4 * min_z - 1:
            max_first_donor = max(max_first_donor, hi)
        for p, rest, exponent in base.candidates(lo, hi, available, z, prime):
            go(xs + (p,), rest, current * base.weight(p), supplied or exponent > 0)

    go((), (31, 223, 607), Fraction(1), False)
    return nodes, max_first_donor


if __name__ == '__main__':
    if 23 + 200 * MAX_EXTRAS >= 2**20:
        raise ArithmeticError('Largest-prime lower bound is unproved for this count')
    if possible_seeds(MIN_SEED) != [(MIN_SEED, 23)]:
        raise ArithmeticError('Smallest possible large-dyadic Fermat seed changed')
    nodes, ceiling = verify()
    seed_limit = (ceiling + 1) // 4
    seeds = possible_seeds(seed_limit)
    print(f'At most {MAX_EXTRAS} extras. Before first supplier: {nodes} prefixes')
    print(f'First supplier <= {ceiling}; seed <= {seed_limit}; possible (z,j) = {seeds}')
    for z, j in seeds:
        nodes, _ = verify(z)
        print(f'z={z}, j={j}: {nodes} prefixes, no complete list')
