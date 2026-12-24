# Arithmetic preservation protocol

Use the seven named 24-row batches for regression. Reserve batch 7 (eighth)
under the same strict-hypothesis selector. Freeze the implementation before
examining the new results. Keep failures and report projected-type overlap.
Use the original packet as reference. Mutate the candidate interpretation,
never the reference. Include an unchanged positive control. For eligible
certificates test operation instance, numeric value, sign, binder, premise
route, power base and strictness changes where applicable. Attempt mutations
only when the corresponding structure exists. Report rejected, accepted
(false acceptance) and unsupported separately. This tests preservation of
the source, not theorem falsity. A different proof of the same proposition
is not an exact occurrence match. A deliberate substitution need not change
the truth of a theorem. Never count an unavailable clean translation as
successful detection. Also measure strict evidence and control rejection.

## Frozen checks

The reference is the trusted compiled occurrence. For each translated
summand, check the exact sign, proof position and typed expression.
Change the relation, the operation dictionary, the first available
same-type binder, a numeral, the base of a power and the premise route
individually where available. The power transformation can preserve a
polynomial while changing the source. It tests provenance. Corrupt the
goal comparator and remove strict support on applicable direct plans.
For each block add a unit residual to both tree and text. For blocks with
two terms also change two display rows by opposite units. The latter
preserves the sum and must fail term-by-term. The JS source guard and
Python algebra check are tested separately. The denominator counts
eligible mutations, not independent samples.

The instance table is a conservative list of closed dictionary shapes
reviewed in the seven historical samples and compiled integer fixtures.
It assumes a trusted Lean environment and exported packets from the
pinned edition. It does not authenticate packets. Unknown dictionaries
withhold the arithmetic interpretation. Natural literals in the shape
are placeholders. The value comes from the explicit numeral argument.
Source cancellation uses the typed tree with occurrence-bound variables.
Rendered and derived formulas undergo separate polynomial checks. A
strict direct explanation requires a strict support term. The stronger
allSigns score requires a reconstructed strict sign as well. Neither
score constitutes kernel replay of an alternative proof.

Run node tests/arithmetic.mjs DIRECTORY --mutate and pipe its output to
python3 -B tests/preservation.py BATCH. Use --initial for the archive of
20 compiled original proofs. Run tests/check_sums.py on the same JSON for
the arithmetic batches. The three compiled fixtures under tests/semantic-fixtures
are the signedPower reflexive equality, signedOne and unusual from the
logical audit. Their order is 0, 1, 2. Run node tests/recursors.mjs.

## Results at 9fcdd8e

| Sample | Compiled proofs | Eligible proofs | Unchanged blocks accepted | False acceptances / mutations |
|---|---:|---:|---:|---:|
| initial | 20 | 9 | 17/17 | 0/648 |
| holdout | 24 | 24 | 31/31 | 0/878 |
| replication | 24 | 24 | 28/28 | 0/1251 |
| third | 24 | 24 | 29/29 | 0/1570 |
| fourth | 24 | 24 | 24/24 | 0/2386 |
| fifth | 24 | 24 | 24/24 | 0/1610 |
| sixth | 24 | 24 | 24/24 | 0/1954 |
| seventh | 24 | 24 | 24/24 | 0/1950 |
| eighth | 24 | 24 | 24/24 | 0/1988 |
| All | 212 | 201 | 225/225 | 0/14,235 |

The initial Goedel composition archive has 20 compiled proofs out of the
original 24 selected. Eleven have no eligible translated sum. They do
not enter either control denominator. The next seven arithmetic batches
contain 168 proof rows, 184 clean blocks and 11,599 mutations. Historical
rows include repeated statements. The denominator counts test cases.
Mutations within a proof are correlated and many check the same rule.
These counts give no distribution-free guarantee on the error probability.

| Mutation | Initial and seven previous batches | Eighth |
|---|---:|---:|
| sign | 2022 | 325 |
| instance | 2022 | 325 |
| binder | 1915 | 322 |
| numeral | 2010 | 325 |
| powerBase | 1705 | 292 |
| premise | 2011 | 325 |
| strictness | 159 | 24 |
| residual | 201 | 24 |
| balancedDisplay | 190 | 24 |
| lostStrictSupport | 12 | 2 |

All 24 new proofs compiled with Lean 4.33.1. Axiom reports contained
propext, Classical.choice and Quot.sound. No eighth-batch projected type
matched earlier samples. This is a holdout within the same AI workbook
and tactic family. Training overlap and mathematical equivalence remain
unknown. The eighth sample has 148,465,818 expanded body occurrences,
375,624 stored nodes, 325 signed summands, 73 referenced hypotheses and
319 square links. All 24 cancellation checks passed. The stricter coefficient
and sign criterion passed on 21/24. This does not certify fresh direct
proofs. Browser checks followed 3,157 links in the eighth sample and
2,003 in the replication sample at 360 px.

### Three incomplete explanations

* 16357 has a common factor equal to three times the target difference.
  The identity score permits that scaling. The scoped multiplier check
  currently expects the unscaled expression.
* plus_68450 has a multiplier that vanishes at a = b = c = 1. Its unconditional
  positivity would be false. The Lean proof by contradiction remains valid.
* plus_61426 derives a contradiction independently of the opposite assumption.
  The hypotheses abc = 1 and a²+b²+c² = 1 with positive inputs contradict
  AM–GM. A goal-specific division explanation would be misleading.

### Scope of the repair

The strict-support link concerns the compiled contradiction. In 51518,
a strict Lean summand can be inspected even when the reconstructed sign
tree cannot independently show strictness. The stronger score excludes
that case. The tags on computed square and numeral evidence identify an
origin separately from a Lean occurrence. An independent proof of an
alternative argument, a model of the premises and an inference about the
prover's intent remain separate obligations.

For a matched additional positive control, fixture 3 uses the standard
integer product of 2 and 3. After the frozen run its closed dictionary was
added. The standard product renders as 2 × 3. The custom operation in
fixture 2 remains unavailable. See [the audit](logical-audit.md) and
[per-batch counts](preservation-results.json).
All per-class counts and clean results matched the frozen run on replay.
