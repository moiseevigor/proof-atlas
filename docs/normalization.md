# Positive polynomial multipliers

Run tests/select_arithmetic.py with batch 6 (seventh) after the sixth sample.
Keep the same strict-comparison stratum and all 24 selected examples.
Exclude prior IDs and normalized statements as in docs/positivity.md and
report any projected type matches separately. Freeze before selection.

For exact real differences whose residual weights lack a strict sign tree,
expand the sum of weights over strictly positive outer variables by binder
route. Use bounded sparse integer polynomials. First try nonnegative
coefficients. Otherwise try removing one square k (u ΣXᵢ − vY)² where
the monomials come from even powers, 1 ≤ u ≤ 6 and 1 ≤ v ≤ 8. Choose
the least positive integer k covering all negative cross coefficients.
Require the remaining polynomial to be nonempty with positive coefficients.
Test cyclic invariance by rotating three variable IDs and comparing coefficients.

Require the previous grouped check and either a positive constant multiple
or a positive multiplier witness for the goal (direct). Report priorDirect
without the new fallback, and allSigns requiring auxiliary inequality sign
replay as well. Python independently checks the displayed weight, sign tree,
rotation and product against the compiled certificate. Equality terms rely
on their original sign proofs. This is a bounded algebraic interpretation.

## Three development cases

On the sixth sample, direct coverage changed from 21 to 24 proofs. All
three new multiplier forms were invariant under cyclic rotation and all
219 auxiliary inequality signs replayed. Chrome checked 3,196 links.

* plus_48428 has W = 24 + 8(x+y+z) + 2(xy+yz+zx).
* 12056 has W = 1 + 2abc. The equation abc = 1 is unnecessary for this sign.
* 30699 uses terms 5, 10, 15, 19, 21 and 22. Put A = ab², B = bc²,
  C = ca², T = abc, S = A+B+C, Q = A²+B²+C² and P = AB+BC+CA.

The last goal difference is D = Q + 6T² − 3TS. Collecting the six weights gives

    W = 35670 Q + 33720 P − 72810 ST + 92880 T²
      = 3641 (2S − 5T)² + 21106 Q + 4592 P + 10 ST + 1855 T².

The square accounts for −72820 ST. The remaining 10 ST is positive.
All six weights and both lines were checked by coefficient comparison.
The square and rotation were detected automatically. The letter substitutions
are editorial. The square is derived from the weights and has no separate
Lean occurrence. The original signed terms and positivity hypotheses have
their own links.

## Seventh sample

All 24 selections compiled with Lean 4.33.1. The frozen run at 633d650
checked 316 signed terms, 339 square links, 67 referenced hypotheses,
212 auxiliary signs and 3,194 mobile links. All identities passed. Both
direct scores were 23/24. The missed 40120 repeats the projected statement
of plus_26678 from the fifth sample. Without that row there were 23 distinct
cases with 87,994,133 expanded body occurrences, 311 signed terms, 338
square links, 65 referenced hypotheses and 211 auxiliary signs. Both old
and new rules achieved 23/23, including 15 constant and eight repeated
multipliers. There was no incremental gain or fresh test of square removal.

Supplementary replay with --prefer-expansion on tests/arithmetic.mjs found
seven positive polynomial forms for those eight repeated multipliers.
33763 retained the existing sum of squares. Three weights were invariant
under cyclic rotation (plus_28347, plus_8321 and plus_640). After the
evaluation the reader also tests rotation for direct factorizations while
keeping the shorter proof. The 3,194 mobile link checks passed again.
