# Reviewing a large Lean proof

## Design question

Can a reader start from a mathematical statement, locate the relevant piece of evidence, and return without reconstructing the path? Preserve the article as the default. Keep the names of formal declarations available even when a mathematical interpretation is incomplete.

## Baseline and comparison

The published baseline for this study is 9b9e6a3. Focus gives a continuous reading of the indexed claims. Lean follows one claim at a time. Find queries titles, names, scopes and dependencies. A linked claim can have dozens of declarations. Following a single one hides the alternatives. A selected term survives reload, but the original search result number was lost.

The local SE(3) PDF reviewed here was se3_cuspless-review.pdf, snapshot 20261227-005150-857759, 241 pages. Page 5 pairs a concepts margin, mathematical prose and nine linked Lean results. The PDF has stable page geometry and native text search. In the baseline the article and inspector scroll independently and the PDF control opens a separate file where one exists. The two workflows differ.

The new Compare view uses one scroll surface. Each row holds an indexed passage and its linked Lean declarations. One statement opens first. Extra statements and full proofs are opt-in. The desktop statement remains alongside longer paragraphs. On phones the same row stacks with Lean and Text jumps. Escape closes Compare and leaves the underlying selection in place. Inspect proof explicitly selects a new declaration.

The visible corpus is the selected manuscript's indexed claims, in edition order. It may omit introductions, intervening text, appendices and passages outside that index. The presentation cannot turn a claim-level link into a sentence-level or proof-step equivalence. In particular 38/38 linked claims says nothing about completeness of formalization. Lean excerpts come from hash-matched packets. The comparison shows the prefix before a by proof where recognizable, otherwise the available excerpt. Use Source for the full packet text.

## Two stress cases

Measurements use the SE(2) walkthrough edition from ceilings-0.105.0. Counts distinguish stored nodes reachable from the proof body from occurrences when sharing is unfolded. Neither is a count of mathematical ideas.

| | Projection factorization | Second control positivity |
|---|---:|---:|
| Book, claim, term | 1, 7, 1199 | 1, 37, 1440 |
| Stored body nodes | 196,952 | 187,074 |
| Expanded occurrences | 590,700,989 | 128,565,441 |
| Matches for pow | 24,151,745 | 4,553,803 |
| Distinct matching names | 14 | 19 |
| Depth of last matching route | 194 | 27 |
| Selected binder use counts | circle 1, speed 1 | m0 6, cut 1 |

The first proof substitutes circle and speed before a polynomial identity. The old map showed Result and Supplied term. The new map links both substitutions to their equality witnesses. The second proof opens with local facts G, P, D and E. The four local definitions are folded. The graph groups internal steps by containment. Its spokes do not establish mathematical dependence. Names and routes come from the packet. Explanatory captions for these two proofs are editorial and gated by the full packet digest. No general translation of arbitrary arithmetic certificates is claimed.

## Interaction model

```mermaid
flowchart LR
  Article -->|Compare| Rows[Article with linked statements]
  Rows -->|Filter| Rows
  Rows -->|Close| Article
  Rows -->|Inspect proof| Statement
  Statement -->|Argument step| Trace
  Statement -->|Find uses| Use[Bound occurrence]
  Use -->|Binder| Trace
  Trace -->|Region and constant| Matches[Ranked occurrences]
  Matches -->|Previous position| Trace
  Matches -->|Reload| Matches
```

Search keeps the original unfiltered occurrence order. The region selector restricts the root and the name selector uses an exact name within that region. A stored node reached along two paths still has two occurrence routes. Reload and browser history keep the query, filters and rank in the current history entry. A copied URL identifies the term route. The search context does not travel in a copied URL. A binder link is offered only for a paired statement input or an explicit local declaration. Counts include nested types and are not evidence of necessity.

## What to test with people

1. Give a mathematician the article and ask which substitution eliminates the speed variable. Record the first control tried, which equality they read and whether they can return to the same claim.
2. Ask a Lean reviewer to locate the sixth occurrence of m0 and explain whether six uses imply necessity. Record the difference between selecting a binder and selecting one of its uses.
3. Ask the reviewer to revisit a power expression after reload. Observe whether they can explain the region selector and the distinction between an occurrence and a constant.
4. Ask a phone reader to compare a formula with the corresponding declaration and return to the same text. Record missed jumps and whether horizontal scrolling of a long display equation is discovered.
5. Compare against the PDF with task order counterbalanced. Measure correctness, time, accidental navigation and independent explanation. Do not infer comprehension from automation.

## Open design questions

- Should Compare replace Lean for first-time readers? Both currently remain available. Try a single entry point with progressive disclosure before removing a workflow.
- Where should a long list of sibling declarations live? The current design opens one first, which can obscure how much is left.
- Would a mathematical name alongside the Lean name improve recognition? Never imply an unchecked dependency or an exact phrase link.
- The full index costs a checked packet download per unique linked declaration. The filter starts with prose, names and loaded statements. Load all statements explicitly broadens it. Native browser search sees rendered text only. Search is lexical and does not normalize equivalent formulas.
- The desktop and phone layouts were exercised in Chrome automation. This is a task walkthrough without participants, physical-device results or a validated usability score.

## Reproduction

Build the SE(2) walkthrough with the current reader and serve it on loopback. Keep the private article and Lean sources outside public assets. From the repository root with site dependencies installed, run

```sh
CHROME=1 ATLAS_URL=http://127.0.0.1:8897/ READER_SHOT=build/study- node site/large-reader-check.cjs
CHROME=1 ATLAS_URL=http://127.0.0.1:8881/ node site/compare-check.cjs
```

The second command targets a separate local gallery build. It checks full indexing, text filtering, opening a proof and rejection of a deliberately corrupt packet. No new Lean build is required to exercise the stored packets.

## Local verification record

Reader 682e219, asset digest f4892aabf8cd. Browser checks ran at 1440 × 900 and 390 × 900 with touch enabled at the narrow width. Both sample proofs passed at both widths. The first outline step opened its exact route, the four named inputs linked to matching binders, browser history restored the last rank after a name filter, and a region filter returned a descendant of its selected root. The comparison opened at the selected passage and both mobile jumps returned to the same pair. The generic gallery comparison loaded both Collatz statements and rejected a corrupt packet. Full indexing of every SE(2) declaration was not benchmarked. All 448 Python tests passed.

The study surfaced two layout errors. Estimated formula heights placed the first comparison outside the viewport. An intersecting sliver of a preceding row expanded its statement on mobile and moved the final row. The revised sheet aligns after layout and ignores intersections at its edge. Measure time to first readable content on slower devices. The initial comparison waits for all indexed article fragments. A future progressive render needs to preserve the same positioning guarantees.

## Bistro integration boundary

The inspected local Bistro checkout uses backend/research/atlas_reader/template.json version b43ca0f50c71 and scripts/vendor_atlas_reader.py, pointed at the se2-reader source tree. Its LineReader wraps the project edition with a separate statement and declaration check. Releasing this reader here will not update that bundle. For a Bistro staging trial, adapt its vendor step to the Proof Atlas reader directory and generated file manifest, review the complete asset digest, and test the existing statement and line deep links, privacy rules, sandboxed iframe and legacy editions. The production Bistro version was not independently verified. No Bistro code or edition was changed.
