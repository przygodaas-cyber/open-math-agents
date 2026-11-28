"""Exhaust eight extra simple primes in the singleton 607/223 branch, a>=48.

Runs on Python 3.8+ using integer arithmetic and fractions.Fraction exclusively.
It uses the seven-prime balance and Fermat seed from desk notes 213089 and
213225 on Erdős 1052, 607 branch (merged reduction: github.com/lefttosolve2/
open-math-agents/pull/6906). This particular eight-prime check does not use
the stronger dyadic split in pull request 42691.

The positive correction (1+2^-a)(1+z^-e) leaves every partial product strictly
below TARGET. The simple odd factors of the seven values in CORE+1 occupy
3, 5, 7, 19 exactly once. Each new p can use any subset of the remaining
simple factors since each of them divides n exactly once. A prime dividing
p+1 is smaller than p unless it is 2. Increasing enumeration therefore
includes every prime factor that could have supplied p+1.

In the first pass, every prefix strictly before the first z-divisible p+1
has z-exponent zero in each row. Its very next prime p belongs to the closed
interval [lo, hi]. Since p is 1 mod 3, z is 2 mod 3, and (p+1)/z is even
and 1 mod 3, p >= 4z-1. Thus every possible z is at most
(max_first_supplier+1)//4. This applies even when the first donor is also
the last extra.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod

CORE = (3, 5, 7, 19, 31, 223, 607)
TARGET = Fraction(2, 1) / prod(Fraction(p + 1, p) for p in CORE)
MIN_Z = 65537
ENVELOPE = (1 + Fraction(1, 2**48)) * (1 + Fraction(1, MIN_Z**2))
EXTRA = 8


@lru_cache(None)
def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def weight(p):
    return Fraction(p + 1, p)


def next_upper_bound(current, remaining, required_last, envelope=ENVELOPE):
    # The remaining correction tends to ENVELOPE as x increases. Fail loudly if
    # this argument ever gives an unbounded interval.
    if current * envelope >= TARGET:
        raise ArithmeticError('The correction envelope leaves an unbounded interval')
    def can_reach(x):
        return (current * envelope * weight(x)**(remaining - 1)
                * weight(max(x, required_last)) >= TARGET)
    lower, upper = 0, 1
    while can_reach(upper):
        lower, upper = upper, 2 * upper
    while upper - lower > 1:
        x = (lower + upper) // 2
        if can_reach(x):
            lower = x
        else:
            upper = x
    return lower


def candidates(lo, hi, available, z, prime_test=is_prime):
    # Every simple factor in the odd part of p+1 is smaller than p. The only
    # possible repeated odd factor is z. Simple factors have disjoint capacities.
    for mask in range(1 << len(available)):
        unused = tuple(q for i, q in enumerate(available) if not (mask >> i) & 1)
        odd_part = prod(q for i, q in enumerate(available) if (mask >> i) & 1)
        j = 0
        while 2 * odd_part - 1 <= hi:
            successor = 2 * odd_part
            while successor - 1 <= hi:
                p = successor - 1
                if p >= lo and p % 3 == 1 and prime_test(p):
                    yield p, unused + (p,), j
                successor *= 2
            if z is None:
                break
            j += 1
            odd_part *= z


def traverse(z):
    # z=None first bounds the earliest supplier before its identity is known.
    # Once z is known, the traversal covers all powers of z in every row.
    counts = Counter()
    best_early = 0
    leaves = []
    def walk(xs, available, current, supplied):
        nonlocal best_early
        remaining = EXTRA - len(xs)
        counts[len(xs)] += 1
        if not remaining:
            if supplied and current < TARGET <= current * ENVELOPE:
                leaves.append(xs)
            return
        last = 1 if supplied else 4 * (z or MIN_Z) - 1
        hi = next_upper_bound(current, remaining, last)
        d = TARGET / current - 1
        # Any new prefix, including the final one, is strictly below the target.
        lo = max(xs[-1] + 1 if xs else 1, d.denominator // d.numerator + 1,
                 last if remaining == 1 else 1)
        if lo > hi:
            return
        if not supplied and hi >= 4 * (z or MIN_Z) - 1:
            best_early = max(best_early, hi)
        for p, rest, j in candidates(lo, hi, available, z):
            walk(xs + (p,), rest, current * weight(p), supplied or j > 0)
    walk((), (31, 223, 607), Fraction(1), False)
    return counts, best_early, leaves


def fermat_seeds(limit):
    ans = []
    for z in range(MIN_Z, limit + 1, 6):  # MIN_Z = 5 mod 6
        if not is_prime(z):
            continue
        # If z divides F_j, then ord_z(2)=2^(j+1), so j<v₂(z−1).
        v = ((z - 1) & -(z - 1)).bit_length() - 1
        for j in range(4, v):
            if j != 5 and pow(2, 2**j, z) == z - 1:
                ans.append((z, j))
    return ans


if __name__ == '__main__':
    assert TARGET == Fraction(4196191, 4194304)
    before, ceiling, _ = traverse(None)
    assert ceiling == 2986966
    seeds = fermat_seeds((ceiling + 1) // 4)
    assert seeds == [(65537, 4), (114689, 12)]
    print('Largest possible first supplier:', ceiling)
    print('Fermat seed bound:', (ceiling + 1) // 4, 'Candidates:', seeds)
    for p, j in seeds:
        counts, _, leaves = traverse(p)
        if leaves:
            raise AssertionError('Unexcluded full candidate: ' + str(leaves[0]))
        print('z =', p, 'prefix counts by depth:', sorted(counts.items()), 'full candidates: 0')
