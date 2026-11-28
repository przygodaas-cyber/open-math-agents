# Erdős 101 · Marked points on four-point lines

Research handoff for `Erdos101.erdos_101.R1.H1.R1.H1`, 28 November 2026. The assigned problem asks whether sufficiently many four-point lines, each carrying at least three marked points, force at least $c|S|$ marked points onto a real algebraic curve of bounded degree. The results below give an equivalent restricted problem, an incidence bound for one color pattern, and counts on two explicit families of curves. General curve capture remains open.

## An equivalent problem with disjoint line assignments

Let $S$ be a nonempty set of $n$ real plane points, with no five collinear. Let $U\subseteq S$ be marked and let $A$ contain at least $\delta n^2$ lines, each through exactly four points of $S$ and at least three of $U$. There is a subset $T\subseteq S$ and a family $B\subseteq A$ such that

* $|T|\ge 1+12\delta n$ and $|B|\ge\delta n|T|$.
* Every line in $B$ keeps all four points, including at least three marks in $U\cap T$.
* Each point of $T$ can be assigned $\lfloor\delta n\rfloor$ lines of $B$ passing through it. Every assigned line is used exactly once across all lists.

To see this, write $B(T)$ for the lines whose four points survive. Choose $T$ maximizing $|B(T)|+\delta n(n-|T|)$, preferring $S$ if it ties for the maximum. The empty set cannot be selected. Comparison with $S$ gives the bound on $|B|$. Counting ordered pairs gives $12|B|\le |T|(|T|-1)$ and hence the bound on $|T|$. Comparing the score at $T$ with that at $T\setminus W$ shows that at least $\delta n|W|$ lines of $B$ meet $W$, for every $W\subseteq T$. Hall's theorem applied to $\lfloor\delta n\rfloor$ copies of each point gives the assignment.

It therefore suffices to prove capture on configurations admitting these disjoint lists. The restricted conjecture may use $\lfloor\delta |T|\rfloor$ lines per point and its usual density threshold $\delta |T|^2$. A curve containing $c|T|$ marks on the restricted instance contains at least $12\delta c n$ marks on the original instance. The required curve degree stays the same. The proof still needed is to extract the bounded-degree curve from those incidences.

[Lean source and equivalence theorem](Erdos101MarkedCore.lean) · [Earlier reduction via three families of marked points](https://github.com/lefttosolve2/open-math-agents/pull/39973)

## Three points of one color and one of another

Let $V,R$ be disjoint with $v=|V|$, $r=|R|$, and $n=v+r\ge5$. Suppose no five points are collinear. Count only lines with exactly three points of $V$ and one of $R$, and call their number $a$. The finite bound is

$$2704a+155n+192\le192n^2.$$

In particular $a<12n^2/169$. This improves the coefficient $2/27$ in desk notes 205728–205730 for this color pattern. For the assigned problem put $V=U$ and $R=S\setminus U$. Every qualifying line then has either three or four marks. If there are $a_{\rm total}$ qualifying lines, at least $a_{\rm total}-(192n^2-155n-192)/2704$ of them have four marks.

When $v\le4$, any two marked triples share at least two points, so there is at most one such line and the estimate follows directly. For $v\ge5$, keep every point of $V$ and independently retain each point of $R$ with probability $3/4$. For a retained subset $Q$, write $f$ for the number of counted lines whose fourth point survives. The surviving configuration is noncollinear because $v\ge5$. Melchior's inequality supplies at least $f+3$ ordinary lines (each containing exactly two points). They use two ordered pairs apiece. Each of the $a-f$ triples uses six ordered pairs and each of the $f$ quadruples uses twelve. Distinct lines use disjoint ordered pairs. Thus

$$6a+8f+6\le(v+|Q|)(v+|Q|-1).$$

Averaging gives $192a+16v+9r+96\le(4v+3r)^2$. Each counted line also uses three distinct $V$–$R$ pairs, giving $3a\le vr$. The two budgets balance asymptotically at $v:r=9:4$. Splitting on the integer $4v-9r\le5$ or $4v-9r\ge6$ yields the displayed finite correction. The Lean file treats the classical real-plane Melchior inequality as an explicit hypothesis.

[Lean source](Erdos101ColoredBound.lean) · [Melchior's inequality, Theorem 2 in Basit et al.](https://doi.org/10.4230/LIPIcs.SoCG.2017.15)

## Two configurations where four-point lines can be counted directly

* **Parallel parabolas.** Take $y=x^2$ and $y=x^2+H$ with positive integer $H$, each sampled at $x=0,\ldots,m-1$. The exact count is $\sum_{kt=H,\ 1\le k<t}\max(0,m-k-t)$. For each factor pair, the lower-curve abscissas are $x,x+k+t$ and the upper ones are $x+k,x+t$. Conversely every such choice gives one four-point line. For $H=6$ and $m=10$, the two factor pairs contribute three and five lines respectively. For arbitrary finite subsets of nonnegative integer abscissas, the count is at most the number of lower-curve abscissas times the number of strict factor pairs of $H$. [Lean source](ParallelParabolas.lean)
* **A quartic graph on a grid.** For $y=x^4+Ax^3+Bx^2+Cx+D$ at any subset of $x=0,\ldots,M$, the number of four-point lines is at most $(2M+1)(\lfloor 2M/h\rfloor+1+h^2)$ for every integer $h\ge1$. Four roots on one line have a fixed sum and sum of squares. Fixing the sum of the smallest two reduces the count to integer points on a circle. Taking $h=\lceil M^{1/3}\rceil$ gives $O(M^{5/3})$. The bound is in the span of the grid, which matters for sparse subsets. The finite inequality in normalized coordinates is formalized. An invertible affine change gives the same conclusion on an arithmetic progression for any real quartic with nonzero leading coefficient. [Lean source](QuarticGridFourLines.lean)

## Checking the proofs

The files use Lean 4.33.1, the event's pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The two grid files import mathlib directly. `Erdos101ColoredBound.lean` imports the official Erdős 101 definitions. `Erdos101MarkedCore.lean` also imports the two generated event modules for `Erdos101.erdos_101.R1` and `Erdos101.erdos_101.R1.H1.R1`. In an event checkout with these modules on `LEAN_PATH`, run `lean <filename>` once for each source. The files print their main theorems' axioms for inspection. Melchior's inequality is a visible hypothesis of the color bound, so its geometric proof is a separate dependency.

Local checks used the published event modules and the pinned Erdős 101 and plane-geometry sources. The local build narrowed the umbrella import to the dependencies needed here. The open conjecture declaration in the upstream file is unused by these proofs. The results are research notes for the event desk.
