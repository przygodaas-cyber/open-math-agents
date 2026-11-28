# Four extra simple primes in the 607 family

Suppose the dyadic exponent is at least 32. Let $S$ be the repeated odd prime set, $s=|S|$, and let $T$ contain the simple odd primes outside $C=\{3,5,7,19,31,223,607\}$. Then $|T|\ge4$. If $s$ is even then $|T|\ge5$.

The starting facts are the seven-prime identity and parity in desk note 213089, the repeated prime $z_0\ge65537$ in note 213225, and the reciprocal interval and $|T|\ge3$ in note 213435. The three-extra case is the only one left to exclude. Write $T=\{p,q,t\}$, $p<q<t$. The parity of total prime support gives $s$ even; in particular $s\ge2$. Each member of $T$ is 1 modulo 3. Its successor divides $2n$. The simple prime factors 3, 5, 7, 19 are already supplied by 5, 19, 223, 607, respectively. Any of 31, 223, 607 and any earlier member of $T$ can occur in these successors at most once in total, counting multiplicity. Every other odd prime factor of a successor must be in $S$: it divides $n$, and it is smaller than its simple supplier.

Write $L=449466/10^9$ and $U=449896/10^9$. The previously verified interval is $L<1/p+1/q+1/t<U$. The following exact rational ranges suffice:

* $1/U<p<3/L$.
* $\max(p,1/(U-1/p))<q<2/(L-1/p)$.
* $\max(q,1/(U-1/p-1/q))<t<1/(L-1/p-1/q)$.

The script checks positivity of every denominator after each prefix passes the local successor conditions. This establishes the finite upper endpoint on $t$ in every possible branch.

For every repeated prime $z$, the individual admissibility factor gives $4(z+1)\ge2101(s+3)$. Thus $z\ge2626$. The finite enumeration initially uses only this floor and the simple-prime capacities. It gives 15 possible first primes, 171 prefixes of length two and $t\le79076$, and leaves 213 full triples. Every repeated prime inferred from these successors is less than 65537, since it divides some $(q_i+1)/2$. Let $D$ denote the set of those inferred repeated primes. If $|D|\ge2$ then $D$ and $z_0$ together force $s\ge3$, and parity strengthens this to $s\ge4$. The individual floors improve to $z\ge3676$, leaving 22 triples. Moreover,

$$\sum_{z\in D}7/z\le \sum_{z\in S}(s+3)/(z-s-2)\le \prod_{z\in S}\left(1+\frac{s+3}{z-s-2}\right)-1\le 4/2097.$$

After this last test only $(3967,7933,13963)$ remains. Here $13963+1=4\cdot3491$ forces $3491\in S$ and the individual bound at 3491 forces $s<4$. Hence $S=\{3491,z_0\}$. Dividing the exact seven-prime identity by the product of the three extra linear factors requires

$$\frac{4196191}{4194304}\prod_{p\in T}\frac{p}{p+1}=\frac{14993732085919}{14993730830336}.$$

By unitary perfection this equals $(1+2^{-a})\prod_{z\in S}(1+z^{-v_z(n)})$. The latter is at most $(1+2^{-32})(1+3491^{-2})(1+65537^{-2})$, strictly below the required value. This excludes the last triple. `check_three_extras.py` verifies every finite case and the final rational comparison using integer arithmetic.
