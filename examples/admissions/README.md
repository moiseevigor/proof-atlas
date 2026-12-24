# Berkeley graduate admissions, 1973

The [R dataset documentation](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/UCBAdmissions.html) describes 4,526 observations in six departments. It references [Bickel, Hammel and O’Connell (1975)](https://doi.org/10.1126/science.187.4175.398). This edition analyzes the dataset. The [Markdown manuscript](admissions.md) and the standardization below are editorial reconstructions. They do not reproduce the article or its statistical analysis.

The [archived CSV](UCBAdmissions.csv) came from [Rdatasets](https://raw.githubusercontent.com/vincentarelbundock/Rdatasets/master/csv/datasets/UCBAdmissions.csv). Its SHA-256 is `92ae5a362fd3a09847ee388823286381b847b48fd1c9a1eca387c987a1b5eba3`. All 24 frequencies were compared with the [R source array](https://raw.githubusercontent.com/wch/r-source/trunk/src/library/datasets/data/UCBAdmissions.R) using admission status, group and department as keys. The external URLs can change. The installed example checks the archived CSV offline.

## Read the evidence

```sh
proof-atlas init admissions --example admissions
proof-atlas serve admissions
```

Open **Admissions by department**. The first pair of data records gives 512 admissions and 313 rejections, hence 825 observations. Expand the manuscript excerpt to see 512/825 in the first department. Select **1, 2** to [inspect both records](../../docs/manuscripts.md#trace-a-denominator-to-the-archived-records). Use **Download audited CSV** to save the verified bytes. The row numbers exclude the header.

Return to the comparison. The pooled fractions are 1,198/2,691 and 557/1,835 in the dataset’s column order. The first is higher in departments C and E. The second is higher in A, B, D and F. A claim of reversal in every department fails.

For the additional Lean check of the raw CSV records and Markdown fractions, run `proof-atlas init audit --example admissions-audit` and `proof-atlas serve audit`. Select a total to inspect the proposed cell and both input record numbers. The [transcription guide](../../docs/manuscripts.md#check-csv-records-against-the-manuscript-in-lean) describes the parser, its limits and how to reproduce the proofs.

For one Lean theorem that computes the rates from those records, use `proof-atlas init linked --example admissions-linked` and `proof-atlas serve linked`. The [linked analysis](../../docs/manuscripts.md#derive-the-rates-directly-from-the-csv) exposes all 24 result cells. Each fraction, percentage and comparison sign opens its compiled check. Expand **Dept A** to [compare the two shares and contributions](../../docs/manuscripts.md#explain-each-rows-contribution) while keeping the admission fraction fixed.

Choose **Trace a result to CSV records** to [follow a rate or comparison sign](../../docs/manuscripts.md#trace-a-result-to-all-contributing-records) through the arithmetic to all contributing record pairs.

## Change the weights

For department i and group g write aᵢᵍ for admissions and nᵢᵍ for the total. Pooling divides the sum of admissions by the sum of totals separately for each group. This weights departments according to each group's own distribution across departments.

For a second comparison give both groups the same weights. Use wᵢ = (nᵢ¹ + nᵢ²) / 4526. For example, department A has weight 933/4526 in both calculations. Summing wᵢ × aᵢᵍ / nᵢᵍ gives about 38.73% and 43.00%. This particular reference distribution changes the ordering. The observed data do not determine which reference distribution answers a particular research question.

Open **How the argument maps to Lean**. The two common-weight equalities clear denominators by multiplying by the product of the six group totals and the combined sample size. Lean checks the resulting equalities on natural numbers and the final comparison of the exact fractions. The Python generator checks cell labels, positive denominators, the choice of weights and rounding. A reviewer must assess the interpretation and the choice of reference population. No causal inference or significance test is included.

## Rebuild

With Lean 4.33.1 on PATH, run from the repository root

```sh
proof-atlas annotate examples/admissions/admissions.md examples/admissions/plan.json rebuilt --compile
proof-atlas check rebuilt
proof-atlas pack rebuilt rebuilt.zip
cmp rebuilt.zip src/proof_atlas/admissions.zip
```

## Minimum switches across departments

Use `proof-atlas init experiment --example reversals` and `proof-atlas serve experiment`. The [fixed-total comparison](../../docs/manuscripts.md#how-many-outcomes-would-reverse-the-order) allows changes anywhere in the table. Open **Switch limits and effect per observation** to compare how changing the method changes the influence of each observation. The Lean proof reads the embedded records, computes the limits and checks the minimum for each method. The two minima concern hypothetical changes. They say nothing about whether any entry is wrong.

## Hypothetical data revision

These are deliberately altered inputs for a sensitivity check. They make no claim of an error in the published data. Hold the female total in department A at 108 and change the split between admissions and rejections. Starting from the initialized admissions project, create two local files.

```sh
for n in 66 67; do
  sed -e "s/,A,89$/,A,$n/" -e "s/,A,19$/,A,$((108-n))/" admissions/datasets/UCBAdmissions.csv > "case$n.csv"
  proof-atlas compare-data admissions "case$n.csv" --edition "review$n" > "case$n.json"
done
```

The original split is 89 and 19. At 67 and 41 the female rate in department A drops below the male rate, while the common-weight female rate stays higher. At 66 and 42 the common-weight ordering also changes. Both candidates preserve all department totals, so the common weights stay fixed. Only the female fraction for department A varies. Its contribution changes by exactly 933/(4526 × 108) per additional admission. The pooled ordering stays unchanged in both tests.

Inspect the `review` array in each report. The dependency path from the interpretation through the rates to the table explains why a reviewer should revisit the discussion. It does not show that the interpretation is false.

## Which departments are included?

Run `proof-atlas init review --example admissions-subsets` and `proof-atlas serve review`. Choose `admissions-records` for the same exercise without formal evidence. See [the selection workflow](../../docs/manuscripts.md#compare-different-selections-of-rows) for rebuilding both variants.

With all six departments, the pooled rates in column order are 44.52% and 30.35%. Using common weights gives 38.73% and 43.00%. Removing any one department preserves both orderings. Removing A and B together changes both. The retained pooled fractions are 333/1,306 and 451/1,702, or 25.50% and 26.50%. The recalculated common-weight rates are 26.77% and 25.91%. The two comparisons still disagree, with their directions exchanged.

This calculation changes the population described. It does not explain why applicants entered particular departments or how admission decisions were made.

Use `proof-atlas init complete --example admissions-coverage` for the [coverage proof and minimum removal](../../docs/manuscripts.md#prove-coverage-and-a-sharp-omission-bound). The [plan](coverage.json) adds a Lean proof that the list covers every nonempty selection and checks which selections reverse both comparisons relative to the full table.
