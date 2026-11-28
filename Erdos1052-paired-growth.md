# How the exponent of 2 forces repeated primes in Erdős #1052

The event asks for a uniform bound on $a=v_2(n)$ in a branch where $n$ is unitary perfect, $3\nmid n$, and $a\equiv2\pmod4$. Write $a=2m$ with $m$ odd. Let $R(n)$ consist of the odd primes $p\equiv2\pmod3$ such that $p^2\mid n$. The bound below rules out exponents for each fixed upper bound on $|R(n)|$. A uniform upper bound on $a$ remains open. [Exact branch, PR #15966](https://github.com/lefttosolve2/open-math-agents/pull/15966)

## A lower bound with multiplicity

Let $T(m)$ be the set of distinct primes congruent to $2\bmod3$ dividing $4^m+1$. For every odd positive integer $m$,

$$
|T(m)|\ \ge\ 1+v_5(m)+2\!\!\sum_{\substack{r\mid m,\ r\text{ prime},\ r>5\\r\equiv5,7\pmod8}}\!\!v_r(m).
$$

The H1 hypotheses give $T(m)\subseteq R(n)$. In particular, if at most two such primes repeat in $n$, then $25\nmid m$, and $m$ has no prime divisor $r>5$ congruent to 5 or 7 modulo 8. If $a$ is an odd multiple of $182=2\cdot7\cdot13$, the five distinct primes **5, 29, 53, 113, and 1613** all repeat in $n$. Lean checks each of these divisors directly. [PairedPrimeGrowth.lean](PairedPrimeGrowth.lean)

For the proof, split $4^m+1$ into the two positive, coprime Aurifeuillean factors

$$
A_\pm(m)=2^m+1\ \pm\ 2^{(m+1)/2}.
$$

Build $m$ by adjoining its prime factors from largest to smallest. Suppose the next factor is $r>5$ with $r\equiv5,7\pmod8$, and the current odd exponent is $t$. If $r\equiv7\pmod8$, each old factor divides the corresponding new factor at $tr$. If $r\equiv5\pmod8$, the factors exchange signs. In either case both quotients are 2 modulo 3, so each contains a prime in that class. Coprimality of the two new factors makes these primes distinct.

To see that both are new, a common prime of $4^t+1$ and the quotient $(4^{tr}+1)/(4^t+1)$ must divide $r$, by evaluating the alternating geometric sum modulo that prime. The ordering of the multipliers gives $\gcd(t,r-1)=1$. If $r\mid4^t+1$, the multiplicative order of $-4$ modulo $r$ divides both $t$ and $r-1$, which would imply $r\mid5$. For $r=5$ the one-prime lifting lemma gives one new prime per occurrence. All old primes persist at every odd multiplication. [Earlier one-prime lifting proof](https://github.com/przygodaas-cyber/open-math-agents/blob/02e77c7fe74cfb76d669c4debc8d0701dc601140/DyadicGrowth.lean)

## A density consequence

Fix $B\ge1$. Among exponents $a\equiv2\pmod4$, those compatible with at most $B$ repeated primes in $R(n)$ have **relative natural density zero**. In fact, the same statement holds for all odd $m$ for which $4^m+1$ has at most $B$ distinct prime factors congruent to 2 modulo 3, independently of unitary perfection.

Here is the limiting argument. Let $L=\lfloor(B-1)/2\rfloor$ and take a finite set $F$ of primes $7\bmod8$. The proved inequality forces at most $L$ primes of $F$ to divide $m$. Over a complete period of odd $m$ modulo $2\prod_{p\in F}p$, the Chinese remainder theorem makes these divisibilities independent, each with probability $1/p$. If $Z$ counts the primes of $F$ dividing $m$, then

$$
\Pr(Z\le L)\le 2^L\,\mathbb{E}[2^{-Z}]
=2^L\prod_{p\in F}\left(1-\frac1{2p}\right)
\le 2^L\exp\!\left(-\tfrac12\sum_{p\in F}\frac1p\right).
$$

Periodicity makes this an upper bound on the limiting upper proportion. The reciprocal sum over primes $7\bmod8$ diverges, so finite sets $F$ make this bound arbitrarily small. The relative proportion therefore tends to zero. Lean checks the displayed finite counting bound on the product of residue sets. The passage by periodicity and reciprocal divergence to the density limit is a written corollary. [FiniteSieve.lean](FiniteSieve.lean) [Reciprocal-sum theorem, §12, Theorem 12.8](https://mathdept.byu.edu/~nick/ucla/205a/205a-notes.pdf#page=50)

## Additional checked restrictions

| Quantity | Consequence |
| --- | --- |
| Exponent of 5 | For every $k$ there is an $E\equiv2\pmod4$ such that $v_5(n)\equiv E\pmod{2E}$ forces at least $k+1$ distinct repeated odd primes. The construction uses primes $53\bmod120$ and quadratic reciprocity. [FiveExponentSieve.lean](FiveExponentSieve.lean) |
| Factors supplying 5 | If $5\nmid a$ and exactly two odd primes $p\mid n$ satisfy $5\mid 1+p^{v_p(n)}$, at least one supplies a multiple of 25. Such a supplier can be chosen either repeated in $n$ or a simple prime $p\equiv49\pmod{150}$ with $p\ge199$. [FiveSourceBudget.lean](FiveSourceBudget.lean) |
| Residue of $n$ | Put $w=\omega(n)$ and let $d$ count $p\mid n$ for which $p^{v_p(n)}\not\equiv1\pmod9$. Then $n\equiv4^{w-1}10^d\pmod{27}$, hence $n\equiv4^{w-1}\pmod9$. [ThreeAdicSignature.lean](ThreeAdicSignature.lean) |

Each Lean file uses Mathlib and the event's existing reductions. The checks use the project's pinned Lean 4.33.1 compiler. The inclusion $T(m)\subseteq R(n)$ follows from the unitary balance and the even valuations of primes congruent to 2 modulo 3.
