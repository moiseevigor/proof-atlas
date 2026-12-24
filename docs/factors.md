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

## Fifth sample

Protocol and reader frozen at 095dac0. All 24 compiled with Lean 4.33.1
using only propext, Classical.choice and Quot.sound in the axiom reports.
tests/arithmetic_overlap.py found no fifth-sample repeats against the site
sample and four earlier batches under its projected type comparison. This
does not exclude algebraic equivalence or overlap in model training.

| Check | Result |
|---|---:|
| Expanded proof occurrences / stored nodes | 74,028,792 / 267,868 |
| Cancellation, signed terms | 24/24, 263 |
| Outer hypothesis and square references | 48/48, 281/281 |
| Supporting terms traced to either kind of reference | 236/237 |
| Rearranged sum using the contrary assumption | 23/24 |
| Single term with constant positive scaling | 20/24 |
| Repeated differences, unit / other positive scale | 1 / 1 |
| Combined | 22/24 |
| Mobile component links checked at 360 px | 2,341 |

Only two proofs exercised repeated differences. Their left sides went from
362 to 188 characters in total, excluding the unchanged right sides. This
measures local compression. The sample gives little precision about the
success rate on complex repeated uses. On the earlier development batch
10/10 repeated cases passed, eight with scale one.

### Reading the two identities

In plus_76556 write P = xyz and D = (1+x)(1+y)(1+z) − 8. Terms 2 and 7
give D + (P−1)D. After sign reversal, terms 5, 4, 3 give the squares below.
Terms 1 and 6 give (P−1)P and terms 8 through 10 give the remaining products.

    PD = yz(x−1)² + xz(y−1)² + xy(z−1)² + (P−1)(P+xy+xz+yz).

With nonnegative variables and P ≥ 1 the right side is nonnegative and P
is positive. The final grouping and sign argument are a manual reading.
The left factorization was automatic. Exact polynomial expansion checked
all ten term assignments and the displayed identity.

For plus_26678 take s = a₁+a₂ and r = √(a₁a₂). Three terms give
(s−2r)(2a₁+2a₂−(s−2r)). Simplifying by hand gives
(s−2r)(s+2r) = (a₁−a₂)² using r² = a₁a₂. The extracted difference is
twice the requested gap. Positivity of the inputs gives s+2r > 0.

### Two exclusions

* plus_66579 derives a contradiction independently of the goal. Indeed
  abc = 1 gives ab+bc+ca ≥ 3 by AM–GM for positive inputs, while another
  hypothesis requires ab+bc+ca = 1.
* plus_56318 term 19 equals 8(a+b+c) times the gap. A hypothesis supplies
  a+b+c > 0. The single-term criterion requires a constant multiplier.
  Detecting such sign witnesses is a separate follow-up.
