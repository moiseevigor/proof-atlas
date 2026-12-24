# Positivity in real arithmetic

Freeze before sampling. Run the pinned arithmetic selector with batch 5
(sixth), after the five named samples. Require an explicit strict comparison
with zero in the hypotheses. Keep the next 24 nlinarith inequalities in
the same hash order including failures. Compare projected compiled types.

Retain the fifth batch metrics. Count an additional goal only if the grouped
check holds, its exact difference times the inferred multiplier reconstructs
the support sum, and a sign tree establishes strict positivity. Check each
leaf against a scoped outer comparison, numeral or square. Products require
all factors positive for strictness. Sums of nonnegative terms require one
positive summand. Unsupported factors block division. These are arithmetic
interpretations of compiled evidence, not additional Lean declarations.

Separately count sign trees for the negated auxiliary inequality terms.
Exclude equality terms and uses of the opposite assumption. Replay each
tree using exact polynomial arithmetic and require equality to the displayed
contribution. Report complete sign coverage together with goal coverage.
A repeated factor can meet the older identity metric without justifying
division. Do not equate that metric with a complete direct proof.

## Sixth sample results

Frozen reader 166e422. All 24 compiled with Lean 4.33.1 and reported only
propext, Classical.choice and Quot.sound. No sixth-sample projected type
repeated an earlier one under tests/arithmetic_overlap.py. This comparison
cannot exclude equivalent formulations or model training overlap.
The 335,283 stored nodes represent 140,389,132 expanded body occurrences.

| Measurement | Frozen | After inspecting misses |
|---|---:|---:|
| Signed sums verified, 320 terms | 24/24 | 24/24 |
| Referenced hypotheses | 68/68 | 68/68 |
| Square links | 308/312 | 312/312 |
| Auxiliary inequality signs replayed | 218/219 | 219/219 |
| Single positive constant coefficient | 15 | 15 |
| Repeated differences with verified identity and full links | 7 | 8 |
| Nonconstant or repeated positive multiplier detected | 5 | 6 |
| Extended goal identity coverage | 22/24 | 24/24 |
| Full links and positive coefficient, including constants | 19/24 | 21/24 |
| Mobile links checked | 3,172 | 3,187 |

The frozen extended score tied the previous criterion. Four positive witnesses
overlapped the seven factored cases. A fifth failed the full link check.
For 21842, le_of_eq_of_le hid four square uses. For 3065 the matcher did
not recognize Real.sqrt. With r = √(yz), the three terms give

    z(x²y + z − 2xr) = (xr − z)² − x²(r² − yz).

The equality term vanishes and z > 0 allows division. The corrected run
is development evidence. Three multipliers remain unproved by these rules
(plus_48428, 12056 and 30699). For instance 3 + 2(abc − 1) needs
rearrangement to 1 + 2abc. The identity alone does not permit division.

An exploratory check (pipe tests/arithmetic.mjs output into
python3 tests/cyclic_signs.py) found nontrivial cyclic groups among the
auxiliary inequalities in six proofs, plus_48428, 19885, plus_21655,
12056, plus_26665 and 30699. This compares polynomial multisets only.

## Earlier worked example

For plus_56318 let S = a+b+c > 0, H = a²+b²+c²+3(ab+bc+ca) ≥ 0 and
D = 2(a⁵+b⁵+c⁵) − a(b⁴+c⁴) − b(c⁴+a⁴) − c(a⁴+b⁴).
The reader finds 8S > 0. The orbit check finds six triples. Grouping by
hand and checking each term by expansion gives 8SD = Σcyc F(a,b,c) with

    F(x,y,z) = (x²−y²)² [x²+7y²+(x+y)²+2(z−x)²] + H(x−y)² [y²+3x²].

For rotations abc, bca and cab the six coefficients respectively use terms
(4,7,17,18,9,12), (6,2,15,16,8,11) and (1,3,13,14,5,10).
