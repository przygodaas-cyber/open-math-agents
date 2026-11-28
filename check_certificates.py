"""Independently verify finite lower bounds for p | z^e+1 in the one-repeated-prime case of Erdős 1052.
The branch provides m | e and every odd prime divisor of z^e+1 equals 1 modulo 3.
The elementary order argument supplies 2m | p-1. The verifier checks all p = 1 mod 6m
up to each bound, counting arithmetic witnesses explicitly. Standard Python 3.8+ only.
"""
from math import isqrt

CASES = [
    (11,512,1075201,179200,[(380929,190464,12289),(675841,33792,184321)]),
    (13,512,3348481,334848,[(737281,30720,667649),(783361,130560,61441),
        (1038337,259584,79873),(1907713,953856,18433),(2061313,1030656,18433),(2350081,1175040,61441)]),
    (17,512,2552833,1276416,[(1038337,39936,79873),(1907713,953856,70657),(2061313,1030656,101377)]),
    (19,4096,1133985793,566992896,[(87736321,43868160,1032193),(98697217,3084288,2056193),
        (175472641,12533760,65537),(178913281,3727360,1032193),(382894081,95723520,163841),
        (396066817,22003712,65537),(468221953,78036992,65537),(792133633,33005568,139788289),
        (931184641,465592320,48283649),(1045585921,104558592,1097729),(1096949761,548474880,219389953)])]

def prime_table(N):
    keep = bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if keep[p]: keep[p*p::p] = bytes((N-p*p)//p+1)
    return [p for p in range(2,N+1) if keep[p]]

def progression(step,N,small):
    # Sieve the indices, not integers. Skip p itself if p is in the progression.
    n = (N-1)//step
    keep = bytearray([1])*(n+1)
    for q in small:
        if step%q == 0: continue
        j = (-pow(step,-1,q))%q
        if j*step+1 == q: j += q
        if j <= n: keep[j::q] = bytes((n-j)//q+1)
    return [1+step*j for j in range(1,n+1) if keep[j]]

def factor_list(n, small):
    res = []
    for q in small:
        if q*q > n: break
        while n%q==0:
            res.append(q)
            n //= q
    return res + ([n] if n>1 else [])

def duplicated_prime(p,z,small):
    used = set()
    def descend(q):
        if q == 2 or q == z: return False
        if q in used: return True
        used.add(q)
        return any(descend(r) for r in factor_list(q+1,small))
    return descend(p)

def show_period(z,m,p,E,small):
    assert E % m == 0
    h = E//m
    x = pow(z,m,p)
    assert pow(x,h,p)==p-1
    # The order divides 2h; no prime divisor of 2h can be cancelled.
    assert pow(x,2*h,p)==1
    assert all(pow(x,2*h//r,p)!=1 for r in set(factor_list(2*h,small)))

def verify(z,m,N,E0,witnesses):
    small = prime_table(isqrt(N+1))
    # Any compatible odd source prime is 1 mod 2m; it must also be 1 mod 3.
    all_dyadic = progression(2*m,N,small)
    allowed = set(progression(6*m,N,small))
    impossible = set()
    certs = {p:(E,q) for p,E,q in witnesses}
    assert len(certs) == len(witnesses)
    totals = [0,0,0,0]
    for p in all_dyadic:
        if p not in allowed:
            impossible.add(p)
            continue
        odd = p-1
        while odd%2==0: odd//=2
        # Fermat: the order of x divides p-1. Raising to its full odd part
        # detects an odd order, which is incompatible with x^j = -1.
        if pow(pow(z,m,p),odd,p)==1:
            totals[0] += 1
        elif duplicated_prime(p,z,small):
            totals[1] += 1
        elif p in certs:
            E,q = certs.pop(p)
            assert q in impossible and q<p
            show_period(z,m,p,E,small)
            assert pow(z,E,q)==q-1
            totals[2] += 1
        else:
            assert p == N
            show_period(z,m,p,E0,small)
            assert all(pow(z,E0,q)!=q-1 for q in all_dyadic if q<N)
            totals[3] += 1
            continue
        impossible.add(p)
    assert not certs and totals[-1] == 1
    print(f'z={z}, p>={N}, admissible progression primes={len(allowed)}, exclusions odd-order/tree/smaller, survivor={totals}')
if __name__ == '__main__':
    for row in CASES: verify(*row)
