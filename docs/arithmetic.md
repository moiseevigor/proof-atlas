# Arithmetic holdout protocol

Freeze the reader and selector before inspecting the holdout. Exclude all 24 original IDs. Select the first 12 per tactic by salted SHA-256 from short single-tactic real arithmetic scripts, with no replacement for failures. The selector retains theorem text after comment removal, supplies a common import and namespace, and changes the heartbeat limit. Count successful compilations separately.

Compare against all saturated Mathlib.Tactic.Linarith.lt_irrefl occurrences in each compiled body. Require every contradiction to have a signed sum, a strict summand and a linked rewrite. Independently expand the displayed arithmetic with exact rational polynomial coefficients. Count a proof as covered only if every contradiction passes, every referenced outer hypothesis is reached in the composition traversal and every compiled sq_nonneg occurrence is reached. Report these measures separately. A sign link relies on the Lean proof. This does not measure comprehension or identify a unique human strategy.

## First unseen sample

With frozen reader af6e211, 24 of 24 compiled. Of 31 contradictions, 28 produced diagrams and 26 displayed sums cancelled under exact polynomial expansion. The reader reached 30 of 36 referenced hypotheses and 87 of 87 square uses. Nine of twelve proofs in each stratum met all criteria. The other six failed on exponential terms (56243, 26919), single-term cancellation (36469, plus_38305), and paths through addition of equalities or nonnegative products (42104, 36056). The sample has 122,524 stored nodes including statements and 30,426,240 expanded body occurrences. Chrome checked the 145 term links and 56 rewrite and contradiction links at 360 px.

## Replication protocol

Allow a single strictly negative term and trace addition of equalities, nonnegative multiplication and weakening strict inequalities. Keep all other criteria. Use ranks 13 through 24 in both frozen strata. The first 24 are development examples from this point forward.

## Reproducing the two batches

Use Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH, Node 22.12+, Python with PyArrow 19.0.1 and the package's site Playwright installation. Use a private work directory for the original scripts. The selector checks the digest of the Parquet release identified in [the recursor study](recursors.md). The prior file is the original 24-record selection from the composition study, including the four failed compilations.

For each batch set BATCH to 0 or 1 and OUT to a fresh absolute directory. Use the reader from af6e211 for the initial measurement, ce97fb2 for replication and the latest test harness. Review generated input before running it.

```sh
ROOT=$PWD
python3 tests/select_arithmetic.py "$PARQUET" "$PRIOR" "$OUT" "$BATCH"
(
  set -e
  cd "$OUT"
  lean -j2 -o Held.olean Held.lean >compile.log 2>&1
  awk -F"'" '/depends on axioms/ {print "Held.olean\t"$2"\tX\tX"}' compile.log > paths.tsv
  lean --run "$ROOT/src/proof_atlas/Export.lean"
)
NODE_PATH="$ROOT/site/node_modules" node tests/arithmetic.mjs "$OUT" --browser | python3 tests/check_sums.py
```

The independent checker parses the displayed expressions into rational polynomials. An ellipsis fails the check. It assumes distinct variable names in these arithmetic contexts. The reader pairs additions by argument position, comparing operand structure and ignoring arithmetic instance dictionaries. These conventions apply to this pinned real arithmetic sample. They are unsuitable as a general equality test. Unknown sign derivations remain accessible through the original Lean arguments. No independent proof of their sign is claimed.

The public sample comparison runs with `python3 tests/arithmetic_overlap.py "$SITE" "$FIRST" "$SECOND"`. It compares type trees including argument order and de Bruijn indices while ignoring names of binders, metadata payloads and universe values. This flags exact structural repetitions under that projection. It does not detect all mathematically equivalent problems.

## Replication result

Reader ce97fb2 passed 21/24 on the first batch after revisions. This is a retest. In the next batch 24/24 compiled, with 180,747 stored nodes including types and 75,056,664 expanded proof-body occurrences. Both batches reported only propext, Classical.choice and Quot.sound. All 48 IDs differ from each other and the original selection. Scripts are attributed to Goedel-Prover-SFT by the dataset publisher.

| Replication measure | linarith | nlinarith | Total |
|---|---:|---:|---:|
| Proofs meeting all criteria | 8/12 | 9/12 | 17/24 |
| Contradictions displayed | 16/16 | 12/12 | 28/28 |
| Polynomial sums verified | 11/16 | 10/12 | 21/28 |
| Referenced hypotheses reached | 9/9 | 22/23 | 31/32 |
| Square uses reached | 1/1 | 221/221 | 222/222 |
| Signed terms | 32 | 174 | 206 |

The original checker scored 16/24. It counted an implicit Nat variable as a hypothesis and rejected a subscripted identifier in plus_36438. Restricting the count to the observed proposition heads and encoding Unicode names injectively corrected this case without changing the reader or selection. The browser test checked 262 term, rewrite and contradiction links at 360 px.

Two statements repeated a development statement (plus_20667 and 25898) and plus_80876 repeated 9501. Removing these three rows gives 16/21 with new type signatures. This is a sensitivity check, not a population estimate. The sample intentionally balances 12 of 34 eligible linear scripts against 12 of 4,884 nonlinear scripts per batch.

The seven remaining failures include three exponential statements, one floor expression, two nonlinear examples with omitted terms (plus_2797 and 31544) and a missed hypothesis in 51518. Unknown operators and long expressions can produce an ellipsis. The largest proof, 31544, has 29,931,489 expanded body occurrences and 57 signed rows. It failed the polynomial test. Size reduction alone does not establish mathematical coverage.

In the first batch, 17879 reduces to the strict inequality (a + b)² − 4ab < 0 and the square bound −(a − b)² ≤ 0. Their sum is identically zero, contradicting strict negativity. Both signs have exact Lean premise links. The coefficient check establishes the cancellation, not the signs independently of Lean.

## Third sample protocol

Freeze the hierarchy and evaluator before reading new scripts. Take remaining eligible linarith rows in order after the first 24, then fill to 24 from nlinarith starting at rank 25. Skip duplicate whitespace-normalized source statements from the first two batches or within this one. Exclude any additional compiled signature repeats against all three previous sets in the primary analysis. Report failures without replacing them. Reuse the cancellation and reference criteria, and require every internal addition to preserve the two premise paths, operand paths, order and sign. Treat identical function applications as formal atoms. This tests cancellation only, with sign evidence still supplied by Lean.

### Hierarchy and interpretation

The tree follows the actual order of additions. At an interior node the two children link to separate proof arguments and to the matching operands of a sum. Their signs determine the parent sign. Two equalities give equality, either strict inequality makes the sum strict, and the remaining combinations give a weak inequality. An intermediate sum has separate links to the expression and to the proof of its sign. The cancellation section follows congruence, symmetry and transitivity, stopping at unfamiliar heads. Deep branches can be expanded independently.

Compared with the first two versions, this reader follows the positive-base premise of pow_pos. It displays up to 4,096 arithmetic syntax visits per term and preserves applications of exp, sqrt, integer floor and integer casts. Exact cancellation uses structurally identical applications as indeterminates. It does not derive analytic properties, such as positivity of the exponential. Sign claims still depend on the linked compiled proof. Both earlier sets now pass 24/24 on retest, including all previously failed cases. They are development sets.

To reproduce the new set, use BATCH=2 in the commands above. Run the overlap test with the third output directory appended after the first two. No Lean scripts or packets are committed.

### Frozen result (265c297)

All 24 new scripts compiled. The type comparison found no third-batch repeats. The selector yielded eight linear and sixteen nonlinear scripts, all publisher-attributed to Goedel-Prover-SFT. The 271,798 stored nodes include statements. The proof bodies contain 89,323,966 expanded occurrences. All 24 report only propext, Classical.choice and Quot.sound.

| Measure | linarith | nlinarith | Total |
|---|---:|---:|---:|
| Proofs meeting all criteria | 6/8 | 15/16 | 21/24 |
| Contradictions displayed | 13/13 | 16/16 | 29/29 |
| Exact cancellations verified | 9/13 | 15/16 | 24/29 |
| Referenced hypotheses reached | 5/5 | 35/35 | 40/40 |
| Square uses reached | 10/10 | 265/265 | 275/275 |
| Signed terms | 33 | 227 | 260 |

The 231 interior additions passed the child route and sign checks. At 360 px Chrome checked 260 term links, 462 subtotal and proof links, and 58 rewrite and contradiction links. No composition traversal hit its cap. The largest proof, plus_61287, passed with 25,538,121 expanded occurrences and 40 signed terms. The checker rejected symbolic denominators in 3047 and plus_72226. Unsupported sine and cosine expressions prevented cancellation in 11813. These scripts now count as development data. Differences across batches do not establish an improvement rate because the problems and tactic mix differ.

### After inspecting failures

The follow-up reader exposes both normalization proofs and the common expression for Mathlib.Tactic.Ring.of_eq. It displays real sine and cosine. The checker treats a whole quotient with symbolic denominator as an atom, allowing identical copies to cancel without assuming a nonzero denominator. It cannot infer x / x = 1 or a trigonometric identity by this convention.

The third set then passed 24/24 on retest, with 29/29 polynomial cancellations. This is a development result. The corresponding Chrome checks covered 954 links, including the inner equality steps. The first and second sets passed again with 630 and 786 links respectively. These measurements concern navigation, evidence recovery and cancellation in the selected single-tactic proofs. They do not establish that readers understand the displayed argument.
