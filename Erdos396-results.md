# Erdős #396: exact digit test and finite exclusions

The problem asks whether, for every positive block length $m$, some integer $n$ satisfies $n(n-1)\cdots(n-m+1)\mid\binom{2n}{n}$. The standard problem parameter is $k=m-1$. The existence question for arbitrary $m$ remains open.

## A necessary and sufficient test in Lean

Let $s_p(t)$ denote the sum of the base-$p$ digits of $t$. For natural numbers $m,n$, divisibility holds exactly when $m\le n$ and, for every prime $p\le n$,

$$m+s_p(n-m)+s_p(2n)\le 3s_p(n).$$

For $m\le n$ the quotient is $(2n)!(n-m)!/(n!)^3$. Apply Legendre’s digit-sum formula at each prime. Only primes up to $n$ can divide the descending product. The proof in `DigitCriterion.lean` also covers the empty product and the case $m>n$ under Lean’s convention for `Nat.descFactorial`. Event notes 195432 and 195481 give the binary case. The project desk received the general proof in note 196356.

## Ten million consecutive endpoints for 18 factors

Write $A=20{,}021{,}368{,}432{,}952{,}099$, the 17-factor endpoint listed in OEIS A375077, and $B=A+9{,}999{,}999$. Every $n\in[A,B]$ fails the 18-factor divisibility test. This finite calculation makes no assumption about candidates below $A$. The choice of starting point comes from [OEIS A375077](https://oeis.org/A375077) and [the published witness search](https://github.com/jdehorty/erdos396).

For every endpoint in this range, one of $n-17,\ldots,n$ has a prime factor $p>\lfloor\sqrt{2B}\rfloor=200{,}106{,}813$. Write $p\mid n-j$ for $0\le j\le17$. Then $n\bmod p=j$, so doubling the remainder produces no carry. Also $p^2>2n$. Legendre’s formula gives $v_p\binom{2n}{n}=0$ although $p$ divides the required product. This uses the large-prime obstruction discussed in event notes 194382 and 194807.

The C++ program `erdos396_18factor_cover.cpp` removes all prime factors up to $\lfloor\sqrt B\rfloor$ on $[A-17,B]$. The remaining cofactor, when greater than one, is prime. It finds 6,902,183 positions with a prime factor above the cutoff. The longest run of unmarked positions has length 17, so each of the ten million windows contains a marked position. An independent computation constructed 579,377 explicit pairs $(x,p)$ whose intervals $[x,x+17]$ cover $[A,B]$. A separate Python checker verified divisibility, primality and coverage for all the pairs. The main C++ program reproduces the finite result without a certificate download.

## Reproduction

Run the Lean file in the event’s pinned `formal-conjectures` checkout (Lean 4.33.1). Both `#print axioms` commands list only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean /path/to/DigitCriterion.lean
```

From the directory containing the finite checker, using a C++17 compiler:

```sh
c++ -std=c++17 -O3 erdos396_18factor_cover.cpp -o cover
./cover
```

The last output line reads `covered=10000000 uncovered=0`. The ten-million-endpoint result is computational. The digit-sum equivalence is kernel-checked in Lean.

## A small-range test case for implementations

For each $18\le n\le10{,}000{,}000$, take the least prime where the 18-factor product needs a higher valuation than the central binomial supplies. The maximum of these least primes is **38,177**, attained at exactly **9,162,491** and **9,162,494**. Both windows contain $9{,}162{,}480=240\times38{,}177$. Testing only the primes below 38,177 would retain both examples. Compile `erdos396_18factor_cutoff.cpp` with the same C++17 settings and run it to reproduce this diagnostic.
