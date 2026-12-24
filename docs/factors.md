# Repeated inequalities

Freeze the reader and scoring before opening batch 4 (fifth). Use the fourth
sample's selection procedure in tests/select_arithmetic.py, excluding all four
earlier selections by name and whitespace-normalized statement, plus the
initial problem IDs. Keep 24 selected nlinarith inequalities including failures.
This tests new examples from the same workbook and tactic family.

For a real cancellation, partition signed terms by use of the contrary binder.
Find a shared subtraction D in the products on that side. Strip paired signs
and zero wrappers, keeping one exact occurrence per term. Display D times the
sum of residual weights. The opposite side R adds sign-reversed support terms.
No division by the sum of weights is justified by this rewrite.

Score a repeated-use proof only if the grouped strategy check passes, each
product reconstructs the original polynomial, the displayed product equals R,
the left expression is shorter in Unicode characters, and D is a positive
rational multiple of upper minus lower. Report unit scale separately. Combine
with the prior single-use score on disjoint proofs. Measure links separately
from interpreting a sign proof or establishing human comprehension.
