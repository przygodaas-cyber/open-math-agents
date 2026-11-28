"""Reproduce the singleton split from classical prime factors of Fermat numbers.

See project PR https://github.com/lefttosolve2/open-math-agents/pull/42691 and
the factor table https://www.fermatsearch.org/factors/faclist.php (rows 6–19).
The script checks all primalities, divisibilities, congruences and obstructions.
The factor tables identify starting points; recursive Lucas certificates prove
their primality without external data. The factorization of the F14 root
minus one uses the certificate in the cited upstream PR.

In the singleton case desk note 213225 proves j=v2(a)>=4, j!=5, and the
unique repeated odd prime z is 2 mod3 and divides F_j = 2^(2^j)+1. Then
all support primes equal to 2 mod3 outside the core must coincide with z.
Every forced prime equal to 1 mod3 is simple; each odd prime dividing its
successor (p+1) is forced in turn by sigma*(n)=2n. If such a non-core
simple prime supplies one of 3,5,7,19 its contribution duplicates that of
the core, contradicting that saturated prime's exponent of one.

The split follows after excluding all j=6,...,19. For j=4 the prime F_4 is
65537. At j>=20, 2^20 divides a.
"""
from functools import lru_cache
from math import gcd, isqrt, prod


# Prime divisors of F_j from the Fermat factor tables, followed by odd primes
# dividing the previous term plus one. A pair of separate singleton chains
# forces two distinct repeated primes. A terminal saturated prime gives an
# immediate contradiction, and any other terminal must be the Fermat seed z.
CHAINS = {
    6: [(274177, 137089, 5)],
    7: [(5704689200685129054721, 7)],
    8: [(93461639715357977769163558199606896584051237541638188580280321, 6813678835133)],
    9: [(2424833,), (7455602825647884208337395736200454918783366342657,)],
    10: [(6487031809, 5)],
    11: [(319489, 5)],
    12: [(114689,), (26017793,)],
    13: [(3603109844542291969, 5)],
    14: [(116928085873074369829035993834596371340386703423373313, 9661881871, 603867617)],
    15: [(1214251009, 5)],
    16: [(825753601, 113)],
    17: [(31065037602817, 67, 17)],
    18: [(13631489,), (81274690703860512587777,)],
    19: [(646730219521, 323365109761, 161682554881, 149)],
}
# n: (primitive-root witness, factorization of n-1).
LUCAS_CERTIFICATES = {
    150946423: (6, ((2, 1), (3, 1), (11, 1), (47, 1), (48661, 1))),
    525050549: (3, ((2, 2), (11, 1), (2687, 1), (4441, 1))),
    825753601: (23, ((2, 19), (3, 2), (5, 2), (7, 1))),
    905678539: (2, ((2, 1), (3, 1), (150946423, 1))),
    1084262953: (5, ((2, 3), (3, 1), (45177623, 1))),
    1214251009: (7, ((2, 21), (3, 1), (193, 1))),
    2937316727: (5, ((2, 1), (2833, 1), (518411, 1))),
    6130957841: (3, ((2, 4), (5, 1), (7, 1), (10948139, 1))),
    6487031809: (7, ((2, 14), (3, 2), (29, 1), (37, 1), (41, 1))),
    72174509311: (3, ((2, 1), (3, 1), (5, 1), (11299, 1), (212923, 1))),
    220714482277: (5, ((2, 2), (3, 2), (6130957841, 1))),
    646730219521: (93, ((2, 21), (3, 2), (5, 1), (7, 1), (11, 1), (89, 1))),
    733803839347: (2, ((2, 1), (3, 1), (2203, 1), (55515497, 1))),
    25353082741699: (2, ((2, 1), (3, 2), (16879, 1), (83447159, 1))),
    31065037602817: (5, ((2, 19), (3, 1), (7, 1), (2821517, 1))),
    31618624099079: (17, ((2, 1), (1789, 1), (10079, 1), (876769, 1))),
    643620696810643: (2, ((2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1))),
    1143290228161321: (26, ((2, 3), (3, 2), (5, 1), (29, 1), (101, 1), (1084262953, 1))),
    9243081088796207: (5, ((2, 1), (20939, 1), (220714482277, 1))),
    514601075709020317: (5, ((2, 2), (3, 1), (594163, 1), (72174509311, 1))),
    761145015334071629: (2, ((2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1))),
    3603109844542291969: (11, ((2, 19), (3, 1), (4363, 1), (525050549, 1))),
    43226490359557706629: (6, ((2, 2), (3, 1), (7, 1), (514601075709020317, 1))),
    5704689200685129054721: (21, ((2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1))),
    8717008205877092841673: (10, ((2, 3), (3, 2), (188107, 1), (643620696810643, 1))),
    81274690703860512587777: (3, ((2, 23), (29, 1), (293, 1), (1259, 1), (905678539, 1))),
    1057372046781162536274034354686893329625329: (11, ((2, 4), (3, 1), (8861, 1), (10608557, 1), (25353082741699, 1), (9243081088796207, 1))),
    7455602825647884208337395736200454918783366342657: (3, ((2, 11), (19, 1), (47, 1), (82488781, 1), (1143290228161321, 1), (43226490359557706629, 1))),
    116928085873074369829035993834596371340386703423373313: (5, ((2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1))),
    93461639715357977769163558199606896584051237541638188580280321: (43, ((2, 11), (3, 1), (5, 1), (7, 1), (13, 1), (31618624099079, 1), (1057372046781162536274034354686893329625329, 1))),
}

CORE = {3, 5, 7, 19, 31, 223, 607}
SATURATED = {3, 5, 7, 19}


def require(condition):
    if not condition:
        raise ArithmeticError('Certificate failed')


def divides_fermat(q, j):
    return pow(2, 1 << j, q) == q - 1


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 != 0 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


@lru_cache(None)
def certify_prime(n):
    # For each prime p dividing n these tests force ord_p(witness)=n-1, hence
    # n-1 <= p-1 and p=n. Recursion bottoms out at exact trial division.
    if n < 10**8:
        require(trial_prime(n))
        return
    witness, factors = LUCAS_CERTIFICATES[n]
    require(all(1 < q < n and exponent > 0 for q, exponent in factors))
    require(prod(q**exponent for q, exponent in factors) == n - 1)
    require(pow(witness, n - 1, n) == 1)
    for q, _ in factors:
        certify_prime(q)
        require(gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1)


def verify(j, chains):
    forced_repeated = set()
    for chain in chains:
        certify_prime(chain[0])
        require(2 not in chain and divides_fermat(chain[0], j))
        for p, q in zip(chain, chain[1:]):
            require(p not in CORE and p % 3 == 1)
            require(trial_prime(q) and (p + 1) % q == 0)
        end = chain[-1]
        if end in SATURATED:
            require(len(chain) > 1)
            return 'saturated core prime'
        require(end % 3 == 2 and end not in CORE)
        if not divides_fermat(end, j):
            return 'forced repeated prime does not divide F_j'
        forced_repeated.add(end)
    require(len(forced_repeated) >= 2)
    return 'two distinct repeated primes'


if __name__ == '__main__':
    require(sorted(CHAINS) == list(range(6, 20)))
    require((1 << (1 << 4)) + 1 == 65537 and trial_prime(65537))
    for j, chains in CHAINS.items():
        print(f'j={j}: {verify(j, chains)}')
    print(f'{len(LUCAS_CERTIFICATES)} recursive Lucas certificates checked')
