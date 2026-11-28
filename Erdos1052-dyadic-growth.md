# Repeated prime factors in Erdős #1052

This proof concerns the H2 branch in which a unitary perfect number $n$ has even exponent $a=v_2(n)$, and its distinguished odd prime $q\equiv2\pmod3$ occurs at least five times. Write $R(n)$ for the odd primes $p\equiv2\pmod3$ for which $p^2\mid n$. The event asks for a uniform upper bound on $a$. The results below exclude families of exponents when the size of $R(n)$ is bounded. The uniform bound remains open. [Event statement and hypotheses](https://github.com/lefttosolve2/open-math-agents/pull/15968)

## A lower bound on the number of repeated primes

For positive even $b$, let $T(b)$ consist of the primes $r\equiv2\pmod3$ dividing $2^b+1$. If $u$ is odd, then

$$
|T(bu)| \ge |T(b)|+\sum_{r\in T(b)}v_r(u)
$$

The H2 hypotheses give $T(a)\subseteq R(n)$. Since $T(2)=\{5\}$, any exponent $a=2\cdot5^k u$ with $u$ odd requires **at least $k+1$ distinct primes in $R(n)$**. For example, if at most two such primes repeat in $n$, every $a\equiv50\pmod{100}$ is excluded. Here are directly checked divisors of three seeds.

| Exponent $a$ | Distinct primes in $T(a)$ |
| --- | --- |
| 10 | 5, 41 |
| 50 | 5, 41, 101 |
| 410 | 5, 41, 821 |

To see why the count increases, take $r\in T(b)$, put $x=2^b$, and write $Q=(x^r+1)/(x+1)$. The lifting-the-exponent lemma gives $v_r(Q)=1$. Both $x^r+1$ and $x+1$ are 2 modulo 3, so $Q\equiv1\pmod3$ and $Q/r\equiv2\pmod3$. Some prime $s\equiv2\pmod3$ divides $Q/r$. It differs from $r$. If it divided $x+1$, the alternating sum defining $Q$ would give $Q\equiv r\pmod s$, forcing $s=r$. Thus $s$ is new. Each old prime persists because $r$ is odd. Iterating gives the inequality, including repeated factors of $u$. [Lean proof](DyadicGrowth.lean)

## A descent criterion for the remaining bound

Call a positive even divisor $b$ terminal if no prime in $T(b)$ divides $b$. If $r\in T(a)$ divides $a$, Fermat's little theorem gives $r\mid2^{a/r}+1$. The growth theorem in reverse shows that replacing $a$ by $a/r$ strictly decreases the number of seed primes. Thus if the terminal even divisors of $a$ are at most $B$, and $|T(a)|\le K$, then $a\le G^{[K]}(B)$, where $G(x)=x(2^x+1)$ and the superscript denotes iteration. Obtaining both bounds uniformly in $n$ would settle this branch. [Lean theorem `terminal_bound`](DyadicGrowth.lean)

## Further restrictions on the same branch

- If $R(n)=\{q\}$, then $q\equiv5\pmod{36}$, $v_q(n)\equiv1\pmod6$, and the number of distinct prime factors of $n$ is odd. In particular, $a\equiv32\pmod{64}$ forces a second repeated prime in this residue class. [Lean proof](SparseSupport.lean)
- If $q\equiv11\pmod{12}$, some $p\equiv1\pmod3$ dividing $n$ supplies $q$ with odd multiplicity in $1+p^{v_p(n)}$. The exponent $v_p(n)$ is odd. If it is 1 then $p+1\ge4q$. [Lean proof](SourceParity.lean)
- When $v_3(n)=1$ and $a$ is even, $n$ has at least $v_3(a)+3$ distinct prime factors. Successive cubings of the exponent introduce new prime divisors of the seed. [Lean proof](PrimeLayers.lean)

Each file imports the event's existing reductions and Mathlib and can be checked separately in the project's pinned Lean 4.33.1 environment. The helpers for the alternating quotient, the unitary balance, and membership in the repeated support come from the project's merged parent reductions. The exact integer certificates and the general growth bound are in `DyadicGrowth.lean`.
