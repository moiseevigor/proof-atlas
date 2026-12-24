# Strategy evidence protocol

Run the arithmetic protocol with BATCH=3 and a fresh output directory alongside holdout, replication and third. Take the next 24 single-tactic nlinarith real inequalities, excluding all original IDs and previous evaluation IDs and normalized statements. Count compilation failures without substitution and report any repeated projected type separately. Freeze before selection.

For each direct contradiction, partition the sum by the occurrence of its contrary assumption in the individual sign proofs. Keep multiple uses and the exact positions of every traced outer hypothesis and square. The diagram moves the other summands to the opposite side by reversing their signs. This identifies the certificate's supporting facts, without claiming the author's intention or logical necessity.

The grouped test requires the previous arithmetic criteria, one contradiction with a traced contrary assumption, both sides present, coverage of every referenced outer hypothesis and square use in sign proofs, and independent exact cancellation of the rearrangement. The stricter gap test requires a single isolated term equal to a positive rational multiple of the theorem's upper minus lower expression. Compare the full coefficient maps with the target obtained separately from the statement. Report how many supporting terms actually have a hypothesis or square trace. A grouped identity alone does not establish a positive constant multiplier. Neither test measures comprehension.

## Frozen fourth sample (747e929)

The 24 additional Goedel-LM/Lean-workbook-proofs scripts compiled under Lean 4.33.1 with the same Mathlib snapshot and settings as [the arithmetic audit](arithmetic.md). No fourth-batch compiled statement repeated under the type-tree comparison. The selection is limited to short, single-tactic real inequalities. It contains 519,408 stored nodes including statements and 525,440,492 expanded body occurrences. The largest body, plus_76182, has 341,076,661 occurrences, 40 signed terms and ten terms using the contrary assumption.

| Measurement | Result |
|---|---:|
| Complete cancellation and reference check | 24/24 |
| Rearranged identity with an actual use of the contrary assumption | 23/24 |
| Single isolated term, positive constant multiple of the stated gap | 13/24 |
| Multiple terms using the contrary assumption | 10/24 |
| Referenced outer hypotheses located in sign proofs | 48/48 |
| Compiled square uses located in sign proofs | 411/411 |
| Supporting terms with an outer hypothesis or square trace | 330/338 |

All 399 signed terms retained their routes. The Chrome component test at 360 px checked 3,378 links. The eight supporting terms without a square or hypothesis trace remain inspectable. Counting references does not prove that the argument is minimal. The grouped check does not imply the stronger gap check.

### A contradiction independent of the goal

In plus_33177, the negated goal has no references. Of five outer hypotheses, the proof uses the two equalities abc = 1 and a² + b² + c² + 2abc = 1. Substitution gives a² + b² + c² = −1, contradicting nonnegativity. A separate Lean theorem derived False from only these equalities and reported propext, Classical.choice and Quot.sound. This proof passed the cancellation check and failed both goal-dependent criteria. It remains in their denominators. An independent contradiction is a different proof strategy, not an invalid Lean theorem.
