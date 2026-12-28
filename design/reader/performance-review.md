# Reader performance and interaction review

This is an instrumented walkthrough in local Chrome. No participants were recruited. Compare with [the first large-proof review](large-proof-review.md). Baseline f110b4d, same local SE(2) edition and browser on both builds.

## Findings

A reader opening the expanded article saw two toolbars. The page also requested the hidden Lean term. All 38 indexed passages had live formula trees, and Compare built a second set. A short action such as toggling Coverage therefore affected a document with over 100,000 elements.

| Expanded article, desktop | Before | Revised |
|---|---:|---:|
| First prose detected (ms) | 300 | 173 |
| Header and reading bar controls | 12 | 5 |
| Document elements | 102,605 | 3,708 |
| Term requests before Compare | 1 | 0 |
| Coverage (ms) | 164 | 25 |
| Compare (ms) | 1,987 | 160 |
| Elements with Compare | 205,339 | 9,716 |
| Scroll frame interval p95 (ms) | 18 | 19 |
| Long task excess before Compare (ms) | 120 | 0 |

At 390 px the header and reading bar went from 11 controls to five. Coverage took 27 ms versus 169 ms and Compare 180 ms versus 1,572 ms. In the full workspace with projection factorization open, Compare went from 1,568 to 261 ms. For second control positivity it went from 1,504 to 377 ms. These three comparisons are single runs. Full workspace controls only fell from 12 to 11 in the counted regions. The graph and proof inspector have their own controls outside this count.

## Decisions and remaining risks

* Reading. Keep Contents, Coverage, Compare, More and Restore in one row. More reveals publication options and guides. Escape dismisses these before leaving the expanded article. Check whether a new reader can find Search and the PDF without prompting.
* Verification. Defer the proof on direct entry to the expanded article. Selecting a coverage link opens evidence. Keep the two graph views and exact routes. The reader and Compare reuse edition-checked prose. The underlying data and correspondence granularity are unchanged.
* Long documents. Keep text for distant passages. Mount typeset markup near the viewport and retain measured heights on eviction. Browser find on offscreen math can differ from searching rendered notation. Use Compare search to test passage and Lean queries. Payloads and plain text still scale with document size.
* Scrolling. Nine jumps in both directions combined on two viewport sizes landed 12 px below the reading edge. The final document returned to 4,597 elements. This tests settled positions. Fast scrolling can still incur formula work. Desktop median maximum interval increased from 31 to 37 ms, and projection factorization p95 increased from 27 to 30 ms in one run. Profile this on physical phones before drawing conclusions about smoothness.
* Designer follow-up. Ask readers to locate a result, identify a linked assumption, then return to the same sentence. Record first click, time to evidence, unintended panel changes and lost positions. Test whether Restore conveys the destination and whether More hides essential actions. Include keyboard and touch users.

## Reproduction

Serve the private walkthrough at port 8897 or set ATLAS_URL. Use the same hash-checked edition assets and browser on both revisions. Copy the benchmark script to the baseline when comparing builds.

    REPEATS=3 node site/reader-perf.cjs
    node site/long-scroll-check.cjs
    CHROME=1 node site/large-reader-check.cjs

[Raw measurements](performance-results.json) record 1440 × 900 desktop and 390 × 900 touch emulation. The desktop expanded article uses medians of three fresh pages per build. First prose is browser elapsed time when the harness detects text. Coverage includes two animation frames. Compare includes Playwright click, passage index readiness and two frames, excluding subsequent on-demand proofs. Scroll uses 30 steps of 60 px in each direction. Long task excess sums time beyond 50 ms per reported task through the scroll sample. Local timing excludes public hosting conditions. Screenshots and article files remain outside version control.
