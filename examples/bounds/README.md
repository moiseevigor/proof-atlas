# Which inequality follows from the reported intervals?

Start with the included edition. Viewing it requires only the [installed package](../../docs/module.md).

```sh
proof-atlas init expansion --example expansion
proof-atlas check expansion
proof-atlas serve expansion
```

[Planck 2018 VI, v4](https://arxiv.org/abs/1807.06209v4) reports 67.4 ± 0.5 under base ΛCDM. [Riess et al., v3](https://arxiv.org/abs/2112.04510v3) report 73.04 ± 1.04 for the baseline local determination, including systematics. Both figures are in km/s/Mpc. Open either input from the argument to see its context, edition, digest and source link.

Treat the displayed decimals as exact for this exercise. Form two closed intervals [66.9, 67.9] and [72, 74.08]. Allow every pair of values. The smallest second-minus-first difference occurs at 72 − 67.9 = 4.10. The first claim includes equality. The next excludes it. Inspect the two Lean conclusions to see the change from a universal bound to an explicit witness that violates the strict inequality.

The last test multiplies both half-widths by four. The endpoint pair 69.4 and 68.88 gives a signed difference of −0.52. This is a sensitivity calculation. These intervals do not establish coverage probabilities, a significance level, or a physical discrepancy between two true constants.

## What changes if the last digit was rounded?

```sh
proof-atlas init article --example precision
proof-atlas serve article
```

This edition reuses the two page-one summaries above. The rounding rules are hypothetical. Neither the published data nor the proofs here identify which rule the authors used. The exercise concerns possible values of a reported summary and a chosen comparison interval. It gives no confidence level or inference about the true expansion rate.

| Assumption | Consequence for SH0ES minus Planck, in km/s/Mpc |
|---|---|
| Use displayed decimals as exact | The minimum is 4.10. |
| Allow both halfway values | The difference can be exactly 3.99. |
| Round to nearest with ties to even | Every difference is greater than 3.99. A difference of 3.99625 is possible. |

In **Article**, open the strict test with closed bands, then the same test with nearest-even bands. Select the Planck half-width cell in each table. The first Lean proposition allows 11/20. The second excludes it. The printed half-width is 0.5. At the tie 0.55 the neighboring tenths are 0.5 and 0.6, and the last digit of 0.6 is even. By contrast, the endpoints for the printed center 67.4 are both allowed. Each cell links to an exact compiled statement occurrence.

**Why 3.99 is sharp.** Take the Planck center 67.45 and half-width 0.55 − 0.05q. Take the other center 73.035 and half-width 1.045. For every 0 < q ≤ 1, the largest first value and smallest second value are 68 − 0.05q and 71.99. Their difference is 3.99 + 0.05q. Choose q = 1/8 for the counterexample to a 4.00 guarantee. For any proposed improvement ε > 0, choosing q = min(1, 10ε) gives a difference strictly below 3.99 + ε. The last theorem checks the parameterized family. The preceding strict theorem checks that the lower limit is never attained in this model.

### Author another comparison

In a [test](precision.json) add `"rounding": "closed"` to include both halfway values or `"rounding": "nearest-even"` for ties to even. Leave the field out for exact inputs. The setting affects all centers and half-widths in that test. Preserve trailing zeros. For example, 1.50 specifies hundredths while 1.5 specifies tenths. The generator clips half-widths at zero and treats the threshold, weights and width multiplier as exact. The multiplier applies to the underlying half-width only. The center and half-width may vary independently, and x may be any value in the resulting closed interval.

Add `"approach": true` to a separate strict test at an excluded limit to generate an attainment family. Include the strict comparison itself as another test. In the family, each excluded endpoint moves the same fraction q toward the printed value. This proves that the weighted expression takes all the resulting values. It does not impose a correlation on the universal test. The decimal-to-band conversion runs in Python. Lean checks the resulting rational constraints and conclusions.

```sh
proof-atlas bounds examples/bounds/precision.json fresh
proof-atlas bounds examples/bounds/precision-controls.json controls
python examples/bounds/replay.py planck.pdf riess.pdf reproduced precision
```

The last command uses the two pinned PDFs listed below. It checks the source summaries, rebuilds the five theorems with Lean 4.33.1 and compares every exported packet with the packaged edition. Keep all output paths fresh.

## Read the printed decimals in Lean

```sh
proof-atlas init article --example digits
proof-atlas serve article
```

Open the second test, then select **0.5 → (0.45, 0.55)** in the first row. The linked hypothesis is `Printed1.band "0.5" true true r0`. The first flag chooses nearest-even ties and the second identifies a half-width. In the first test the tie flag is false. Both endpoints there are allowed.

For the printed string `0.5`, the [Lean decoder](../../src/proof_atlas/PrintedBand.lean) reads an integer 5 and a scale 10. A value within half a printed unit has 20 times its value within one of 10. The integer 5 is odd, so both inequalities are strict under ties to even. This gives 9 < 20r₀ < 11. For `0.50`, the decoder reads 50 and 100. Both endpoints are included, giving 99 ≤ 200r₀ ≤ 101. The same displayed magnitude can therefore describe different allowed sets.

To use the decoder, add `"decode": true` to an individual rounded test, as in [digits.json](digits.json). Centers may be signed. Half-widths must be nonnegative. The lower bound for a zero half-width is clipped at zero. The decoder accepts ASCII digits with an optional leading minus and optional decimal point between digits. It retains all fractional places.

Each theorem contains the center and half-width strings in its statement. Lean’s `change` checks that the arithmetic used for each band is definitionally equal to the result of reading that string. It then verifies the universal bound, counterexample or approaching family under the stated constraints. Python still formats the table and translates the dimensionless weights, multiplier and threshold to exact rational terms. The decoder implements the chosen half-unit rule. It does not prove a rounding algorithm correct for all decimals or infer a publication’s actual tie policy.

```sh
proof-atlas bounds examples/bounds/digits.json fresh
python examples/bounds/replay.py planck.pdf riess.pdf reproduced digits
python tests/printed_band_controls.py
```

The reproduction command checks source hashes and locates the four strings with their units on the specified pages before rebuilding the proofs. The [controls](../../tests/printed_band_controls.py) deliberately alter each of five fields while leaving the corresponding premise or arithmetic unchanged. A failure at `change` is the expected outcome. PDF extraction and the scientific meaning of each source remain separate checks.

## Why does a half-unit test choose the nearest decimal?

```sh
proof-atlas init article --example nearest
proof-atlas serve article
```

Open **Which decimal is nearest?**. Consider a printed 0.5 at the tenths place. Multiplying by 20 puts it at 10 and its neighbors at 8 and 12. An underlying 0.55 lands at 11, equally distant from 10 and 12. Both 0.5 and 0.6 pass the closed comparison. The nearest-even comparison keeps 0.6 because its last digit is even.

Try **Upper tie** on the Planck half-width, then press the left arrow once on the slider. At 0.549 the distances are 0.049 and 0.051. Both rules now select 0.5. Select the SH0ES center and try the same steps at hundredths precision. **Inspect** opens the selected literal in the linked numerical statement. On the general rule page this link uses the first nearest-even test, falling back to the first test when all tests are closed.

The reader checks the input file digest and matches each printed string, center or half-width role, and tie policy to the archived statement. Labels and units come from the article. The slider uses integer arithmetic in hundredths of the last printed unit. It explores hypothetical values locally without changing the inputs or recompiling Lean.

The same argument works anywhere on the decimal grid. Call the scaled candidate p and the scaled value y. A candidate that wins against every alternative must win against p − 2 and p + 2. Comparing those two distances gives p − 1 ≤ y ≤ p + 1. Conversely, in this interval no point farther out on either side can be closer. Requiring a strict win for an odd candidate excludes both midpoints. A half-width also requires a nonnegative value and a nonnegative printed sign after parsing.

**Inspect the proof.** In the first theorem, the left side of `reportingRule` uses the half-unit band. The right side compares absolute distances at every displacement 2 + 2k in each direction, with k a natural number. The [Lean source](../../src/proof_atlas/Nearest.lean) proves the two directions in `nearestIff`, handles clipped widths in `bandNearest` and discharges positivity of the decimal scale in `parsedRule`. The two sides share [one parser](../../src/proof_atlas/PrintedBand.lean). A malformed string fails both tests.

Open the strict nearest-even comparison and select the cell for 0.5. The tree opens at the literal string. Follow **Article evidence** back to the rounding theorem to inspect the proof reference. All four numerical theorems import the same module. Each starts from distance-based premises or witness constraints and uses `reportingRule` to rewrite them to the half-unit bands. The original source reports are still editorial citations.

For another edition, set `"nearest_grid": true` at the top level and `"decode": true` on every rounded test, as in [nearest.json](nearest.json). This adds one indexed theorem before the numerical tests. The two tie policies remain selectable per test. A closed comparison admits both nearest candidates at a tie. Neither policy is attributed to the authors of the source papers.

```sh
proof-atlas bounds examples/bounds/nearest.json fresh
proof-atlas replay fresh --compile --classify-inputs > replay.json
proof-atlas citations fresh --arguments > citations.json
python examples/bounds/replay.py planck.pdf riess.pdf reproduced nearest
python tests/nearest_controls.py
```

The [controls](../../tests/nearest_controls.py) use the actual packaged rule with rational inputs. They include both neighbors at two ties, a negative tie, a trailing zero, a clipped width and an invalid string. These checks cover fixed decimal places. They do not model significant-figure policies, binary floating-point conversion, statistical coverage or how the reported values were produced.

## Generate a new article

Run from the checkout with Lean 4.33.1 on PATH. Use a fresh directory for each output.

```sh
proof-atlas bounds examples/bounds/temperature.json warming
proof-atlas check warming
proof-atlas serve warming
```

Copy [temperature.json](temperature.json) to start. Supply a distinct project key, title in `name`, question, lead and common unit. Write all numerical inputs as signed or unsigned decimal strings without exponent notation.

- Each input has a unique label, center, nonnegative radius and context. Optional source metadata follows the [published example](../../src/proof_atlas/expansion.json). Page numbers are positive JSON integers.
- Each test compares the sum of weighted inputs with a threshold using `>=`, `>`, `<=` or `<`. Supply one dimensionless weight per input in order, at least one nonzero. The optional nonnegative `factor` multiplies all radii and defaults to one.
- The generator minimizes for lower bounds and maximizes for upper bounds. Each term attains its extremum at an endpoint determined by its sign. The joint choice works because the allowed set is a Cartesian product. Correlations, unit conversions and nonlinear constraints require separate modeling.
- Python chooses a proposition with exact rational arithmetic. Lean checks the generated universal inequality or the existence of an explicit violating tuple, over any field satisfying the listed order and arithmetic classes. The example uses Lean core and does not instantiate Mathlib's real numbers. Labels, units and editorial interpretations remain human responsibilities. A failed compilation produces no mathematical verdict.

Run `proof-atlas bounds examples/bounds/controls.json controls` for fractional and zero weights, negative values, upper bounds and a zero-width coordinate. To use the generator from Python, pass a decoded specification and output Path to `proof_atlas.bounds.edition(spec, output)`.

## Reproduce the published example

Obtain the exact [Planck PDF](https://arxiv.org/pdf/1807.06209v4) and [SH0ES PDF](https://arxiv.org/pdf/2112.04510v3). With Poppler's pdftotext and Lean 4.33.1 available, run

```sh
python examples/bounds/replay.py planck.pdf riess.pdf reproduced
proof-atlas check reproduced
```

The replay checks both file digests and locates each summary with its units once on page one. It regenerates the theorems and compares the exported packets, including instrumented traces, with the installed example. Different PDF bytes or extraction conventions can fail this check. Reviewing the meaning of the summaries still requires reading the papers.

Routine offline validation checks the pinned specification, generated reader pages, theorem sources and packet routes. It does not rerun Lean or retrieve sources. Rebuild the edition after editing its specification.
