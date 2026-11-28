"""Reproduce the fixed-core extension calculation for Left to Solve note 183882 (Python 3)."""
from itertools import combinations
from math import gcd

ROWS = (
    (591, 217, 5, [0]),
    (1143, 80, 7, [381, 508, 762]),
    (1925, 17, 46, [0, 35, 140, 175, 420, 560, 630, 770, 1470, 1610, 1680]),
    (2045, 13, 1, [0]),
    (6135, 13, 2, [1227, 2045, 2454, 4090]),
    (11667, 95, 1, [0]),
    (17177, 21, 1, [0]),
    (24949, 27, 11, [0, 818, 2045, 2454, 6135, 6544, 7362, 8998, 16360, 19632, 22086]),
)


def completions(a, b, modulus):
    half = (modulus + 1) // 2
    return (2*a-b) % modulus, (2*b-a) % modulus, ((a+b)*half) % modulus


def unit_core(q, g, t):
    orbit = {1}
    x = g % q
    while x != 1:
        assert x not in orbit
        orbit.add(x)
        x = x*g % q
    return orbit | {t*x % q for x in orbit}


def is_free(points, q):
    # Direct midpoint test, independent of the upper-bound search.
    return all((2*b-a) % q not in points for b in points for a in points if a != b)


def reaches_size(available, target, modulus, normalize=False):
    # In the only normalized search (mod 55, target 12), any 12 residues contain a
    # pair with unit difference. Otherwise subtract one selected residue; all
    # differences would be multiples of 5 only, or of 11 only, limiting size to 11.
    # Translation and multiplication by a unit send a unit-difference pair to 0,1.
    target_set = set(available)
    masks = {}
    for a, b in combinations(target_set, 2):
        forbidden = sum(1 << c for c in set(completions(a, b, modulus)))
        masks[a, b] = masks[b, a] = forbidden
    candidates = sum(1 << a for a in target_set)
    initial = []
    if normalize:
        assert modulus == 55 and target == 12 and len(target_set) == 55
        initial = [0, 1]
        candidates &= ~(3 | masks[0,1])
    nodes = 0
    def search(chosen, remaining, need):
        nonlocal nodes
        nodes += 1
        if not need:
            return True
        while bin(remaining).count("1") >= need:
            bit = remaining & -remaining
            remaining ^= bit
            x = bit.bit_length()-1
            descendants = remaining
            for a in chosen:
                descendants &= ~masks[a,x]
            if search(chosen+[x], descendants, need-1):
                return True
        return False
    found = search(initial, candidates, target-len(initial))
    return found, nodes


def main():
    for q, g, t, extras in ROWS:
        core = unit_core(q, g, t)
        assert is_free(core | set(extras), q)
        excluded = set(core)
        for a, b in combinations(core, 2):
            excluded.update(completions(a, b, q))
        available = sorted(set(range(q)) - excluded)
        # The check below bounds every completion: any additions must themselves
        # constitute a 3AP-free set in this cyclic subgroup of Z/qZ.
        d = q
        for x in available:
            d = gcd(d, x)
        small_mod = q // d
        quotients = [x//d for x in available]
        found, nodes = reaches_size(quotients, len(extras)+1, small_mod, normalize=(q == 1925))
        assert not found, (q, "extension found")
        print(q, len(core), len(available), small_mod, len(extras), len(core)+len(extras), nodes)


if __name__ == "__main__":
    main()
