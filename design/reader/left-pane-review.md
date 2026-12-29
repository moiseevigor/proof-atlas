# Switching between Contents and Geometry

The Map workspace opens with Geometry. Contents replaces only the left pane (the lower pane at phone width). The current group is open with the active passage in view. Choosing another passage changes the proof. Simply switching panes preserves the selected occurrence, article offset, camera, zoom and graph type. These are session controls. A reload does not restore camera angles. Hidden pyramids stop auto-rotation.

## Measurements

Local Chrome, same private SE(2) edition, baseline afb5da1. Medians in milliseconds over three fresh pages per proof, viewport and build. [Raw runs](left-pane-results.json)

| Viewport and term | First prose before | After | Compare before | After | Scroll p95 before | After |
|---|---:|---:|---:|---:|---:|---:|
| Desktop · projection factorization (1199) | 271 | 249 | 373 | 292 | 18 | 18 |
| Desktop · second control positivity (1440) | 332 | 286 | 403 | 348 | 17 | 17 |
| Phone · projection factorization | 300 | 234 | 314 | 248 | 17 | 18 |
| Phone · second control positivity | 374 | 288 | 416 | 314 | 17 | 17 |

First prose measures elapsed time until text is detected in the active passage. It excludes waiting for the full graph and proof. Compare measures click through passage count and two animation frames. It excludes indexing every Lean statement. The experiment uses 1440 × 900 and 390 × 900 touch emulation on a single computer. These small samples cannot establish performance on physical phones or remote hosting. Frame intervals were similar. Coverage took 43 ms versus 36 ms on the second phone case.

The browser starts fetching the book and term indexes while loading the application. The selected fragment completes verification before background sections start. Compare retains a searchable index of all 598 links in the 38 indexed passages. It creates secondary declaration controls when expanded or matched, reuses the active checked excerpt and typesets a narrower margin outside the comparison viewport. Other packets still pass through the existing hash and dependency checks.

## Reproduction

Serve the private edition on loopback port 8897 with each build's reader assets. Run the benchmarks separately from other tests.

    MASSIVE=1 REPEATS=3 node site/reader-perf.cjs
    PHONE=1 MASSIVE=1 REPEATS=3 node site/reader-perf.cjs
    SHOT=build/switch- node site/left-pane-check.cjs
    CHROME=1 node site/large-reader-check.cjs

The switch check selects a non-root occurrence, rotates and zooms each graph, toggles Contents and Geometry and compares projected node positions or the canvas image. It also checks the route, URL, scroll offset, selected passage, duplicate packet requests, disclosure and search of additional Lean statements, and navigation to a different passage. Private screenshots stay outside version control.
