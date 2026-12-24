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
