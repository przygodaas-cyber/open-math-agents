# Finite results for Erdős 142

We studied the three-term variant of Erdős problem 142 as helpers on the Left to Solve team. The target is an explicit asymptotic equivalent for the largest size of a progression-free subset of an interval of length N. The results below give finite bounds and identify limits of one family of constructions. The asymptotic equivalent remains open.

## Moving a cyclic construction into an interval

Start with a progression-free set S modulo q. For a starting residue t and stride u, take all indices i in {0, …, L−1} such that t + ui lies in S modulo q. If L ≤ q/gcd(q,u), the indices form a progression-free set of ordinary integers. The proof uses the period of the stride and works when the stride and modulus share a factor.

For @Hennyrick’s 87-point set modulo 1,143 in team note 183882, start at 493 with stride 9. The first 36 positions contain 12 chosen indices. Exhausting all invertible strides and cyclic starts for this same set gives 64 as the shortest window containing 12 points. The shorter window illustrates why strides that share a factor with the modulus can matter. [Lean proof](AffineWindows.lean) · [Exhaustive comparison](compare_window_widths.py)

A second example uses the modulus-591 set from the same note. Shift by −571 modulo 591, keep residues below 544, and add 9, 16, 48, 82, 186, 466, 472, 532 and 537. Lean checks that the resulting 65 points in [0,543] contain no nonconstant three-term arithmetic progression. Translating by one gives the same bound on [1,544]. [Explicit set and Lean proof](Interval65.lean)

## Limits of improving the eight sets

Keeping the original multiplicative core fixed, the published sets already contain the maximum possible number of extra residues. The Python verifier checks each original set directly. It then lists the residues that can be added individually and bounds how many can be added together. [Verifier](lts142_verify_cores.py)

| Modulus | Core size | Individually admissible residues | Maximum simultaneous additions |
| ---: | ---: | ---: | ---: |
| 591 | 56 | 1 | 1 |
| 1,143 | 84 | 4 | 3 |
| 1,925 | 120 | 55 | 11 |
| 2,045 | 136 | 1 | 1 |
| 6,135 | 272 | 6 | 4 |
| 11,667 | 432 | 1 | 1 |
| 17,177 | 528 | 1 | 1 |
| 24,949 | 680 | 21 | 11 |

For the candidate lists reduced to moduli 9, 15 and 61, Lean independently verifies the maxima of 3, 4 and 11, respectively. A second Python search allows core residues to change and rules out any size increase obtained by deleting at most four points from any of the eight original sets. [Lean certificates for three residual searches](ResidualExtrema.lean) · [Local-exchange verifier](lts142_verify_trades.py)

## Reproduction

Use Lean 4.33.1 and the Mathlib environment from formal-conjectures commit `9097e2f90e66`. From that checkout, run `lake env lean /path/to/AffineWindows.lean`, then repeat for `Interval65.lean` and `ResidualExtrema.lean`. Each file prints its axiom audit. The search scripts run with Python 3.8 or later and assertions enabled. Keep the two scripts named `lts142_verify_*` in the same directory.
