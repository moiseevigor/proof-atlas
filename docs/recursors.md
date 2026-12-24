# Recursor geometry

A split is a saturated application with at least two alternatives. A prefix is counted once even when the result takes further arguments. Partial applications have no split. For an application of arity n at path p, input i (zero based) has route p followed by n − 1 − i function edges and one argument edge. This identifies the supplied term even when multiple branches share a node.

## Scope

The generator reads public Lean 4.33.1 Init declarations with suffix rec, recOn, casesOn, recAux, ndrec or elim. It accepts a reduction when the right-hand side calls a distinct minor premise directly for each constructor and all minors are accounted for. Wrappers must forward the full set of outer inputs exactly once. A branch can omit trailing arguments only when those arguments are direct recursive calls in the reduction. The output contains 1,795 names including wrappers. Of these, 12 have no branches, 1,473 have one, 187 have two and 123 have more than two.

The reader also has explicit conventions for Or.elim, False.elim, Eq.ndrec, ite and dite. The latter two show the condition. The catalogue assumes the named declarations match this Lean edition. Packets do not certify that assumption. Custom inductives, other versions, arbitrary matcher definitions and unsupported mutual reductions require separate evidence. A recursive result may be data. The diagram does not infer a mathematical strategy from it.

## Reproduction

Run at repository root with Node 22.12+ and the pinned Lean toolchain.

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 lean tests/RecursorCatalogue.lean | cmp - src/proof_atlas/reader/public/recursors.js
node tests/recursors.mjs
NODE_PATH="$PWD/site/node_modules" node tests/recursors.mjs /path/to/moiseevigor.github.io --browser
```

The optional last command uses the site's Playwright installation, Chromium and the pinned public Goedel sample in the website checkout. It checks the manifest and decompressed packet hashes. Omit --browser to run the graph audit alone. Synthetic tests exercise saturation for every entry, selected known slots and a shared graph with 2^64 paths.

## Sample result

The 20 publisher-attributed AI proofs from Goedel-LM/Lean-workbook-proofs revision b731852af8d8ab11498fda27bce9020738c01c59 have 268,356 stored nodes including statements and 82,340,980 expanded proof-body occurrences. The largest body, lean_workbook_plus_6206, has 31,752,787 occurrences. These are existing compiled packets. This test does not recompile the source or establish authorship.

Four proofs contain recognized eliminations. There are 15 Or.casesOn, 14 Eq.ndrec and 13 False.elim occurrences. A separate backwards application walk with root-to-node multiplicities confirmed the counts for these three forms. Each rank returned to the same route index. Chrome at 360 px rendered all 86 expected major and branch links. The other 16 proofs had no recognized eliminations. This sample tests navigation under sharing and says little about the other rules or reader comprehension.
