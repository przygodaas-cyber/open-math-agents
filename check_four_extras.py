"""Exclude four extra simple primes whenever there are at least 11 repeats.

Run with check_three_extras.py in the same directory. All bounds are exact.
"""
from collections import Counter
from fractions import Fraction as F
from math import prod

from check_three_extras import HIGH, LOW, local_constraints, strict_integers

CAP = F(2101, 2097)
EXACT = F(4196191, 4194304)
S = 11


def slack(forced):
    return CAP / prod(F(z+1, z-S-2) for z in forced)


def main():
    prefixes = Counter()
    final = Counter()
    remaining = []
    max_tail = 0

    def search(xs, lo, hi):
        nonlocal max_tail
        k = 4-len(xs)
        # The explicit check makes an infinite or improperly truncated tail fail.
        assert 0 < lo < hi
        candidates = strict_integers(max(F(xs[-1] if xs else 0), 1/hi), k/lo)
        if k == 1:
            max_tail = max(max_tail, candidates.stop-1)
        for p in candidates:
            if p % 6 != 1:
                continue
            new = (*xs, p)
            forced = local_constraints(new)
            if forced is None:
                continue
            c = slack(forced)
            if c < 1:
                continue
            prefixes[len(new)] += 1
            if k > 1:
                search(new, lo-F(1,p), hi-F(1,p))
                continue
            required = EXACT / prod(1+F(1,q) for q in new)
            if required <= 1:
                continue
            final['positive'] += 1
            # For the remaining repeats, sum(1/z) <= (c-1)/(S+3).
            # Their sum of inverse squares is at most the square of this sum.
            delta = ((c-1)/(S+3))**2
            upper = (1+F(1,2**48))*prod(1+F(1,z**2) for z in forced)/(1-delta)
            if required <= upper:
                remaining.append((new, forced, required, delta))

    search((),LOW,HIGH)
    assert prefixes == {1:2, 2:7, 3:184, 4:43}
    assert max_tail == 287835 and final['positive'] == 36
    assert len(remaining) == 1
    xs, forced, required, delta = remaining[0]
    assert xs == (3967,7933,14821,237151) and forced == {7411}
    assert required == F(3774274440073849423,3774274391932665856)
    when_two = 1+F(1,7411**2)
    when_larger = (1+F(1,2**48))*(1+F(1,7411**3))/(1-delta)
    assert when_larger < required < when_two
    print('2 first primes, 7 pairs, 184 triples; maximum fourth prime 287835.')
    print('43 quadruples, including 36 with positive residual.')
    print('Only', xs, 'passes the continuous bound; both exponent ranges fail.')


if __name__ == '__main__':
    main()
