# Composition in 16 Goedel proofs

The [recursor audit](recursors.md) found no recognized eliminations in 16 of 20 compiled proofs. This experiment uses those 16 for development and evaluation. It measures recovery of specific mathematical facts on this sample. The rules were adjusted after inspecting the gaps. Independent generalization and human comprehension remain untested.

The reader follows the result through explicit rule arguments, keeping each occurrence path. It enters lambda bodies and follows local definitions from uses. For a shared local definition the return link uses the first discovered parent. Unknown rules end a path. The limit is 1,536 visited routes per proof. No proof in this sample hit it. Names and arities are structural conventions for this edition. The rule descriptions are editorial and are not independently certified type judgments.

## What was measured

- **Hypotheses.** The 34 manually identified outer hypotheses in this fixture all have names starting with h. A scope-aware count finds references to 28 in the complete bodies, including types and let values. The composition traversal reaches all 28 via bound-variable occurrences. A reference does not establish mathematical necessity.
- **Square uses.** An independent backwards application scan visits every saturated sq_nonneg in the proof body. The 75 paths agree exactly with the composition routes. These represent 46 distinct operand expressions counted separately by proof.
- **Source matches.** The scripts explicitly supply 55 distinct square hints, deduplicated within each theorem. Of these, 36 (65.5%) have the same operand tree in a compiled square bound. The other 19 lack an exact match. Ten compiled operands lack a matching explicit hint. Simplification or automation can change the expression, so these differences alone cannot identify unused hints or infer tactic provenance.
- **Recognized / visited.** The reader assigns a rule or binder label to 1,721 of 2,369 visited routes. At the other 648 it stops, leaving deeper terms unmeasured. This ratio depends on the stopping rule. It cannot be interpreted as a percentage of the mathematical argument. For example, 15068 alone contributes 1,122 visits. The 87,623 stored nodes include the statements. Body occurrences count repeated uses.

Proof IDs omit the lean_workbook_ prefix. A zero denominator means the proof had no such reference or hint.

| Proof | Body occurrences | Reached / referenced hypotheses | Square uses | Source matches / hints | Recognized / visited |
|---|---:|---:|---:|---:|---:|
| 3485 | 168846 | 3 / 3 | 1 | 1 / 1 | 39 / 48 |
| 4274 | 66609 | 2 / 2 | 0 | 0 / 0 | 60 / 86 |
| 49456 | 85 | 0 / 0 | 0 | 0 / 0 | 3 / 3 |
| 56144 | 1645081 | 0 / 0 | 13 | 7 / 10 | 53 / 59 |
| plus_15068 | 7078505 | 4 / 4 | 16 | 4 / 4 | 714 / 1122 |
| plus_16912 | 4811655 | 4 / 4 | 13 | 7 / 8 | 142 / 161 |
| plus_39831 | 473821 | 3 / 3 | 2 | 0 / 0 | 156 / 203 |
| plus_43987 | 1295 | 1 / 1 | 0 | 0 / 0 | 9 / 11 |
| plus_54159 | 997276 | 2 / 2 | 3 | 1 / 1 | 196 / 247 |
| plus_54622 | 2229667 | 4 / 4 | 7 | 4 / 4 | 102 / 119 |
| plus_61403 | 110541 | 0 / 0 | 0 | 0 / 0 | 39 / 61 |
| plus_63081 | 621879 | 0 / 0 | 9 | 6 / 15 | 41 / 47 |
| plus_68077 | 1802589 | 4 / 4 | 8 | 3 / 4 | 109 / 124 |
| plus_68616 | 1967 | 1 / 1 | 0 | 0 / 0 | 8 / 11 |
| plus_68794 | 331563 | 0 / 0 | 3 | 3 / 6 | 17 / 20 |
| plus_70240 | 297413 | 0 / 0 | 0 | 0 / 2 | 33 / 47 |
| Total | 20638792 | 28 / 28 | 75 | 36 / 55 | 1721 / 2369 |

## Reproduction

Use the same pinned compiled packets as the recursor audit. The optional second argument is a private JSON array of records with problem_id and full_proof from the pinned Goedel-LM/Lean-workbook-proofs Parquet release. The test checks each script against the source digest in the packet manifest. The restricted expression parser handles the explicit square hints of this fixture only. It never evaluates Lean scripts.

```sh
node tests/composition.mjs /path/to/moiseevigor.github.io
node tests/composition.mjs /path/to/moiseevigor.github.io /private/path/proofs.json --markdown
NODE_PATH="$PWD/site/node_modules" node tests/recursors.mjs /path/to/moiseevigor.github.io --browser
```

The Chrome test mounts the reader component at 360 px, selects each square, checks the exact active rule and returns to its parent. It also checks the previous 86 elimination links. The source scripts and packets are external to this repository.

## Following cases from the result

The interactive reader follows the major argument and the supplied branches
of a saturated elimination. A branch has two useful positions. Its input
link opens the original argument, and its body link enters the expression
under leading binders and local definitions. The return link identifies
the role of the branch. When several uses lead to one local definition,
the reader lists the reached uses separately. The arithmetic interpreter
still uses the original traversal described above.

The two gallery fixtures in `tests/recursors.mjs` illustrate the limits.
For `middleOfTwins`, the traversal reaches all five disjunction splits and
six equality transports. The transport can itself return a function. Its
later arguments are outside the elimination. For `powersReachOne`, the
traversal reaches the outer induction. The full term index counts eleven
splits. The other ten remain accessible through the case navigator.
These counts measure paths through recognized syntax. They give no estimate
of how much of the mathematical reasoning a reader understands.
