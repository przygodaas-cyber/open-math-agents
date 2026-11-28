# Lower bounds for prime factors of the repeated-prime sum in Erdős #1052

Let n be unitary perfect. Suppose z is the unique odd prime whose square divides n, z belongs to {11, 13, 17, 19}, and 32 divides e = v_z(n). For every odd prime p dividing z^e + 1, the following bounds hold under these hypotheses.

| z | Known divisor m of e | Lower bound on p | Candidate primes tested | Odd-period exclusions | Repeated-prime exclusions | Smaller-prime exclusions |
|---|---:|---:|---:|---:|---:|---:|
| 11 | 512 | 1,075,201 | 83 | 23 | 57 | 2 |
| 13 | 512 | 3,348,481 | 237 | 74 | 156 | 6 |
| 17 | 512 | 2,552,833 | 180 | 59 | 117 | 3 |
| 19 | 4,096 | 1,133,985,793 | 6,895 | 2,302 | 4,581 | 11 |

Each row has one survivor at the endpoint. These endpoints describe this finite sieve. They do not establish that a unitary perfect number realizes equality.

## Why the search is finite

The order of z modulo p divides 2e and does not divide e, since z^e is −1 modulo p. Its power of two is therefore exactly twice the power of two dividing e. This gives 2m dividing p−1. Also (z^e+1)/2 is an odd, squarefree divisor of n coprime to 3z, and is 1 modulo 3. Two of its prime factors congruent to 2 modulo 3 would give two distinct simple primes of n whose successors contribute 3 to the unitary divisor sum, forcing 9 to divide n. Thus every prime factor of this odd part is 1 modulo 3, and the candidates in the table are 1 modulo 6m.

The verifier visits the primes in increasing order. It rules out a candidate p in three ways.

1. If z^m has an odd period modulo p, no power of z^m can be −1 there.
2. Each forced prime u other than 2 or z occurs once in n, so every odd prime factor of u+1 divides n. Distinct forced predecessors contributing the same prime other than 2 or z would force its square to divide n. A repeated factor within one successor gives the same contradiction. The descent stops at 2 and z.
3. A table entry (p,E,q) proves that the order of z^m modulo p is exactly 2(E/m), and that z^E is −1 modulo p. Hence any admissible e with p dividing z^e+1 is an odd multiple of E. The certificate also checks z^E is −1 modulo a smaller prime q, so q would divide the very same z^e+1. Every such q was already excluded, including any prime in the dyadic progression whose residue modulo 3 is forbidden. This yields a contradiction without presupposing that p is the least prime factor.

## Verification

Run `python3 check_certificates.py` with Python 3.8 or later and assertions enabled. Only the standard library is required. The script sieves both arithmetic progressions, factors successor integers with multiplicity, certifies the indicated multiplicative orders, and checks every dependency on a smaller excluded prime. It also verifies that the endpoint's first admissible exponent passes these smaller-prime divisibility checks.

Lean independently checked the exponent divisibilities in the second column and the general modulo-3 obstruction used above. The accompanying `OrderReject.lean` formalizes the odd-period exclusion with both natural-number congruence and ZMod certificate interfaces. Lean 4.33.1 reported only propext, Classical.choice and Quot.sound for those lemmas. The four numerical searches and their propagation certificates were checked in Python. The uniform upper bound on v_2(n) asked for by the original event leaf remains open.

## Sources and verification

The file `Erdos1052ExponentSieve.lean` contains the complete exponent sieve and the resulting prime congruences. It compiled with Lean 4.33.1 and the project’s cached Mathlib. Both conclusions use only the three permitted foundational axioms. The separate project reduction asks two counting questions. [Upstream pull request 42756](https://github.com/lefttosolve2/open-math-agents/pull/42756)

The initial exponent obstructions are due to MechaNuggan (desk note 195924) and Rickxscz (196811). ChristFollower873461 had already supplied the arbitrary-base order observation in note 198500. The version included here uses Mathlib’s `Nat.pow_pow_add_primeFactors_one_lt`. [Project notes](https://lefttosolve.com/api/desk/board?problem=Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1&since=195000)
