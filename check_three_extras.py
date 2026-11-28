"""Reproduce the three-extra-prime exclusion for the 607 family of Erdos 1052.

Run with Python 3.8+ (standard library only). All comparisons are exact.
The hypotheses used in the finite part are explained in three-extras.md.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

SCALE = 10**9
LOW = F(449466, SCALE)
HIGH = F(449896, SCALE)
CORE = {3, 5, 7, 19, 31, 223, 607}
AVAILABLE = {31, 223, 607}


@lru_cache(None)
def factor(n):
    """Prime factorization with multiplicity, by integer trial division."""
    factors = []
    q = 2
    while q * q <= n:
        while n % q == 0:
            factors.append(q)
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        factors.append(n)
    return tuple(factors)


def strict_integers(lo, hi):
    """Every integer x with lo < x < hi."""
    return range(lo.numerator // lo.denominator + 1,
                 (hi.numerator - 1) // hi.denominator + 1)


def local_constraints(extras):
    """Return repeated primes forced by the listed successors, or reject."""
    used = set()
    repeated = set()
    for i, p in enumerate(extras):
        if p in CORE or p % 3 != 1 or factor(p) != (p,):
            return None
        for q in factor(p + 1):
            if q == 2:
                continue
            if q in CORE or q in extras[:i]:
                if q in used or (q in CORE and q not in AVAILABLE):
                    return None
                used.add(q)
            else:
                if q < 2626:
                    return None
                repeated.add(q)
    if repeated.intersection(extras):
        return None
    return repeated


def main():
    first = []
    pairs = []
    triples = []
    for p in strict_integers(1/HIGH, 3/LOW):
        if local_constraints((p,)) is None:
            continue
        first.append(p)
        lp = LOW - F(1, p)
        hp = HIGH - F(1, p)
        assert lp > 0 and hp > 0
        for q in strict_integers(max(F(p), 1/hp), 2/lp):
            if local_constraints((p, q)) is None:
                continue
            lq, hq = lp - F(1, q), hp - F(1, q)
            assert lq > 0 and hq > 0  # This certifies that all tails are finite.
            tail = strict_integers(max(F(q), 1/hq), 1/lq)
            pairs.append((p, q, tail.stop - 1))
            for t in tail:
                forced = local_constraints((p, q, t))
                if forced is not None:
                    triples.append(((p,q,t),forced))
    assert len(first) == 15 and len(pairs) == 171
    assert max(x[2] for x in pairs) == 79076
    assert len(triples) == 213

    # Every forced repeated odd divisor of a successor is at most (79076+1)/2.
    # Thus any two distinct forced repeats are different from the >=65537 seed.
    # The parity of |S| gives |S| >= 4, which strengthens both budgets.
    large = [(xs, d) for xs,d in triples if len(d)<2 or all(r>=3676 for r in d)]
    assert len(large) == 22
    kept = [(xs, d) for xs,d in large
            if len(d)<2 or sum(F(7,r) for r in d) <= F(4,2097)]
    assert kept == [((3967,7933,13963),{3491})]

    xs, _ = kept[0]
    exact = F(4196191,4194304)/prod(1+F(1,p) for p in xs)
    upper = (1+F(1,2**32))*(1+F(1,3491**2))*(1+F(1,65537**2))
    assert exact == F(14993732085919,14993730830336) and upper < exact
    print('15 first primes; 171 two-prime prefixes; largest possible third prime 79076.')
    print('213 triples after simple capacity; 22 after the repeated-prime floor.')
    print('Only', xs, 'survives the reciprocal budget; exact abundancy excludes it.')


if __name__ == '__main__':
    main()
