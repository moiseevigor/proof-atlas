# Progressive reading and inspection

The primary decision belongs to the reader. A passage selection changes the evidence. Only a workspace choice should replace the workspace. A click on a shared expression can identify several declarations. The displayed one is a starting point. The correspondence remains subject to review.

## Three proposals

1. **Contextual preview, implemented locally.** In Focus, show just the article. Coverage reveals marks. A mark opens a temporary inspector with the statement. Argument and inputs expand independently. Source and Trace are available for inspection. Escape dismisses the preview. At phone width the inspector sits below the text.
2. **Continuous review, available through Compare.** Use for checking many statements in order. A long passage stays paired with its Lean column. Keep one vertical scroll surface. Explicitly opening a proof enters a persistent workspace. This view trades space for lower interaction cost.
3. **Map on demand, design candidate.** Make the left pane alternate between the outline and geometry. Open on the current group, put the active branch on the same baseline as its parent, and keep graph position when switching back. Keep the current simultaneous map and outline until testing shows that readers can recover their place with the alternate design.

The current Map removes the duplicate Contents control on wide screens, shortens graph instructions and folds input rows. The visible toolbar count falls only from eleven to ten. The inspector still competes with the text. Recheck discoverability of citation actions under Tools.

## Interaction model

| Context | Action | Result | Return or invariant |
|---|---|---|---|
| Focus | Toggle coverage | Show or hide indexed marks | No term required |
| Focus or expanded article | Select a marked phrase | Temporary evidence, selected declaration and phrase | Mode and expansion persist |
| Preview | Select Source | Same declaration, Lean excerpt | Escape closes the preview |
| Preview | Switch off coverage | Close inspector and remove marks | Article remains |
| Preview | Follow another section by scrolling | Update active passage after settling | Temporary selection clears |
| Lean or Map | Select a marked phrase | Update existing evidence | No extra inspector |
| Map | Select same phrase again | Reuse packet and position | Preserve route and graph |
| Map | Rotate | Camera changes | No term selection |
| Map | Select branch | Exact term in Trace | Route changes |
| Statement | Open Inputs and choose uses | Examine binder occurrences | Previous returns to statement |
| Expanded Lean | Open Find and dismiss | Stay expanded | Next Escape restores workspace |
| Reading | Find and choose article match | Open indexed section | Remain in the current reading layout |
| Compare | Filter or dismiss | Limit visible pairs or close | Underlying selection persists |
| Compare | Inspect proof | Explicit move into Lean | New declaration selected |

This is a behavior specification with representative browser checks. It is not exhaustive across routes, keyboard combinations, browsers, and device sizes. In particular test Back after nested trace navigation, scroll during slow requests and accessibility with screen readers before release.

## Search and evidence

Find or slash searches the current book's checked claim fragments, including distant sections. It normalizes Unicode and spacing and checks both glyphs and available TeX annotations. Results link to passages. Snippets use omissions for formulas so stacked fractions cannot be read as concatenated digits. Other indexed titles, dependencies and declaration names remain available. Full Lean statement indexing is separate in Compare. Prose outside the edition index and PDF-only pages are outside the search corpus. A match provides no new mathematical link.

## Scrolling experiment

Local Chrome, same SE(2) edition, baseline d6eeec1. Three fresh desktop pages per proof and build. Median of per-run statistics. Each run toggles Coverage and scrolls 30 frames at 60 px per frame, then reverses direction. For the last section the first move is upward. These are scripted scrolls and local timings. The revised samples preceded the last search snippet and mobile route fixes. [Raw runs](progressive-results.json).

| Metric | Projection before | Projection now | Second control before | Second control now |
|---|---:|---:|---:|---:|
| Frame interval p95, ms | 27 | 18 | 19 | 17 |
| Largest interval, ms | 38 | 42 | 44 | 38 |
| First text, ms | 297 | 353 | 319 | 450 |
| Coverage, ms | 25 | 31 | 38 | 46 |
| Compare, ms | 312 | 371 | 413 | 465 |
| Elements before coverage | 6,262 | 13,702 | 12,946 | 15,377 |

The Map reader prepares nearby formulas after a pause. It delays removal of distant markup to avoid repeatedly rebuilding a section when reversing direction. This improves the measured upper percentile at the expense of more live elements. First text precedes the delayed work, so these runs cannot attribute the startup difference to that change. Occasional dropped frames remain. A single 390 px touch emulation run per proof measured 18 and 17 ms p95 respectively. No physical device or participant was involved.

## Reproduction and designer protocol

Serve the private edition locally on port 8897. For the baseline use the same benchmark script with the previous reader assets. Keep timing runs isolated.

    MASSIVE=1 REPEATS=3 node site/reader-perf.cjs
    PHONE=1 MASSIVE=1 node site/reader-perf.cjs
    node site/preview-check.cjs
    node site/long-scroll-check.cjs
    CHROME=1 node site/large-reader-check.cjs

Ask a reader to inspect a partial derivative, find the caustic formula in another section, identify which assumption a step uses and return to the text. Record wrong workspace changes, loss of place, controls missed, and whether they distinguish a linked statement from a proof of correspondence. Compare time and errors with the continuous review workflow. For the proposed alternating map measure how often they reopen the outline.
