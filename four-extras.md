# Four extras force at most nine repeated odd primes

In the 607 family, let $S$ and $T$ be the repeated odd primes and the extra simple odd primes as in the accompanying three-prime argument. Under $a\ge48$, if $|S|\ge11$ then $|T|\ne4$. With the three-extra exclusion this gives $|T|\ge6$ whenever $|S|$ is odd and at least 11. The prior singleton result and parity therefore force $|S|\in\{3,5,7,9\}$ in every four-extra case.

Write $s=|S|$. For a four-prime prefix, let $D$ contain all repeated factors forced by its successors, counting each prime once. The three-prime proof explains their identification using the exhausted simple valuations. At $s\ge11$ every factor $(z+1)/(z-s-2)$ increases with $s$. Consequently

$$C_D=\frac{2101}{2097}\prod_{z\in D}\frac{z-13}{z+1}\ge1,\qquad
 \sum_{z\in S\setminus D}1/z\le(C_D-1)/14.$$

Indeed, the product of the unaccounted factors exceeds one plus the sum of $14/z$ over the remaining primes. Put $d=((C_D-1)/14)^2<1$. The sum of all remaining inverse squares is at most $d$. For $u_z=z^{-v_z(n)}$, the elementary inequalities $1+u_z\le1/(1-u_z)$ and $\prod(1-u_z)\ge1-\sum u_z$ bound the remaining abundancy product by $1/(1-d)$.

At each prefix of length $i$, subtract its reciprocal sum from the strict endpoints $L,U$ of the three-prime note, obtaining $l,h$. Each next prime lies strictly between $\max(p_{i},1/h)$ and $(4-i)/l$, taking $p_0=0$. The upper endpoint remains strict when one prime is left because the original lower inequality is strict. Reject prefixes violating the successor capacities or $C_D\ge1$. Every remaining prefix has $0<l<h$. This gives 2 first primes, 7 pairs, 184 triples, and a largest possible final prime of 287835. The 43 full quadruples include 36 where the exact residual $R=(4196191/4194304)\prod_{p\in T}p/(p+1)$ exceeds 1.

The inequality $R\le(1+2^{-48})\prod_{z\in D}(1+z^{-2})/(1-d)$ leaves only $(3967,7933,14821,237151)$ with $D=\{7411\}$. Its exact residual $3774274440073849423/3774274391932665856$ lies strictly below $1+7411^{-2}$ and strictly above $(1+2^{-48})(1+7411^{-3})/(1-d)$. This excludes every possible exponent at 7411. The companion script verifies the finite enumeration and inequalities using exact rational arithmetic.
