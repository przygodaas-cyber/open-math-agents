# Erdős 1052 · Repeated prime factors in the case $3\nmid n$

The live desk assigned `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4` on 28 November 2026. A unitary divisor of $n$ is a divisor coprime to its complementary divisor. A unitary perfect number has unitary divisors summing to $2n$. Throughout the event application, $a=v_2(n)$ and $S$ consists of the odd primes whose squares divide $n$. The assigned step asks for a uniform upper bound on $a$ when $3\nmid n$, $|S|\ge2$, and the product condition below fails. That upper bound remains open.

## A prime divisor that escapes the exponent

For every **positive even integer** $a$, let $M=2^a+1$. Suppose an odd prime $r\equiv2\pmod3$ divides both $a$ and $M$. There is another prime $s\equiv2\pmod3$ dividing $M$ to odd multiplicity, with $r\mid s-1$ and $s\ge8r+1$. Equality occurs for $a=10$, where $1025=5^2\cdot41$. This example shows sharpness for the general divisibility statement.

Write $X=2^{a/r}$. Fermat's little theorem gives $r\mid X+1$ and $X\equiv1\pmod3$. The integer $C=(X^r+1)/(X+1)$ is odd and $1\pmod3$. Lifting the exponent gives $v_r(C)=1$, so $C/r\equiv2\pmod3$. It has a prime divisor $s\equiv2\pmod3$ of odd multiplicity. This prime differs from $r$. Modulo a prime dividing $X+1$, the alternating geometric sum for $C$ is congruent to $r$, so $s\nmid X+1$. The order of $-X$ modulo $s$ is exactly $r$. Also $s\equiv1\pmod4$ because it divides a square plus one. These congruences force $s\ge8r+1$.

Since $M\equiv2\pmod3$, at least one prime $2\pmod3$ occurs in $M$ to odd multiplicity. The largest such prime cannot divide $a$. In a unitary perfect $n$ coprime to 3 it belongs to $S$ and occurs with even multiplicity in $n$. The identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ forces at least one additional odd-prime source contributing it to odd multiplicity.

More generally, if $r^k\mid a$ and $r\mid M$, write $Y=2^{a/r^k}$. At each successive level $Y^{r^i}+1$, a new prime $s_i>r$ appears at odd multiplicity. It remains at odd multiplicity at all later levels since $s_i\ne r$. Thus at least $k$ distinct larger primes $2\pmod3$ divide $M$ to odd multiplicity, and $|S|\ge k+1$. For example, when $|S|=2$ and $a\equiv2\pmod4$, the seed $5\mid 2^a+1$ rules out $25\mid a$. [Lean proofs](Erdos1052PrimeEscalation.lean)

## Exactly two repeated odd primes

Suppose $S=\{p,q\}$ with $p<q$ and $p\ge2633$. On this branch the failed product condition is the exact inequality

$$4pq+31519<10501(p+q).$$

It gives $q\le890890$. Write $j=v_2(a)$. Every prime $2\pmod3$ dividing the Fermat number $F_j=2^{2^j}+1$ divides $2^a+1$ and belongs to $S$. There is at least one such divisor because $F_j\equiv2\pmod3$. For $j>1$, a prime divisor of $F_j$ is $1\pmod{2^{j+2}}$. This makes the range of possible $j$ finite. Testing the allowed divisors excludes $6\le j\le17$ except $j=12$. The prime $26017793\mid F_{12}$ then exceeds the cap. Small $j$ are excluded by their explicit Fermat divisors, apart from $j=4$. Hence

$$a\equiv16\pmod{32},\qquad q=65537,\qquad 2633\le p\le2734.$$

There are 18 primes in that interval. These are candidate supports. The exponent still needs a bound even for a fixed candidate. The larger-divisor theorem above also gives $65537\nmid a$, since a larger repeated odd prime would otherwise be forced. The event reduction separates this finite list from the cases with a smaller repeated prime or at least three repeated primes. [Submitted reduction source](https://github.com/przygodaas-cyber/open-math-agents/blob/7717eadf878092fbb2c3c070e125c4eb2ec3dda0/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.lean). [Two-prime classification and residual product bound](H4TwoLargeRepeats.lean)

## An odd-prime source linked to 2

Use rows indexed by primes $p\mid n$ and columns by odd primes $r\mid n$ with $r\equiv2\pmod3$. Join $p$ to $r$ if $v_r(1+p^{v_p(n)})$ is odd. Each column has even degree. The row of 2 has odd degree. The same component must therefore contain another odd-degree row $q$. The arithmetic of that row gives $q\equiv7\pmod{12}$, odd $v_q(n)$, and positive even $v_2(q+1)$. Some repeated odd prime $r\equiv2\pmod3$ divides $q+1$ to odd multiplicity, with $4r\le q+1$. [Lean proofs](Erdos1052ConnectedSources.lean)

## Verification and references

The code was checked locally with Lean 4.33.1, pinned mathlib, and the assigned event parent. The local dependency cache includes the parent’s original declarations and proofs and a proved alias for a renamed coprimality lemma. The event linter accepted the single-file reduction. For the research files, build `Erdos1052ConnectedSources.lean` before `Erdos1052PrimeEscalation.lean` and keep both files on the Lean search path. `H4TwoLargeRepeats.lean` can be checked independently.

Sources for the underlying problem and known bounds include [Erdős 1052](https://www.erdosproblems.com/1052), [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4), and [Goto](https://doi.org/10.1216/rmjm/1194275935). Goto bounds $n$ in terms of its total number of distinct prime factors. The set $S$ counts only repeated odd prime factors.
