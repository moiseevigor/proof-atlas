# Article layout and Lean presentation

## Scope

The reader wraps display formulas at existing KaTeX boundaries. Unbreakable material can scroll locally. A multiline aligned array remains intact. The status legend uses wrapping controls and distinguishes Linked, Selected, Conditional and Related by their position among labels regardless of whether a coverage report button exists.

Local Chrome checks used 1480 × 950 desktop and 390 × 950 touch emulation. The test rendered 116 SE(2) and 71 SE(3) checked fragments at both article and Compare widths. None exceeded the container. This is a geometry test, not a proof of typographic quality. Across both columns 16 of 1,140 desktop display instances and 128 of 1,140 phone instances retained local horizontal scrolling. These counts repeat each display at two widths. Separate page checks exercised the legend and the actual reader views on SE(2) Proposition 7.1 and SE(3) Lemma 3.1.

## Benchmark

Warm local pages. Each of three variants ran three times per excerpt and width, rotating execution order. Plain uses escaped text. Previous uses the earlier numbered Source with keyword emphasis and plain Compare. Color uses numbered Source and colors the visible Lean terms in both views. The experiment keeps the same reader code and data loading path outside formatting. Times include two animation frames after the exact expected text appears. This differs from timing a fresh page or waiting only for an index. The p95 column reports median per-run frame intervals over a short 24-frame bidirectional scroll in Compare. All numbers are milliseconds.

| Width and term | Source plain / previous / color | Compare plain / previous / color | Scroll p95 plain / previous / color |
|---|---|---|---|
| 1480 · SE(2) 1199 | 44 / 42 / 46 | 180 / 170 / 175 | 43 / 43 / 42 |
| 1480 · SE(2) 1440 | 52 / 51 / 54 | 245 / 238 / 248 | 40 / 42 / 43 |
| 1480 · SE(3) 175 | 39 / 39 / 39 | 193 / 183 / 185 | 44 / 44 / 44 |
| 390 · SE(2) 1199 | 32 / 31 / 32 | 84 / 83 / 84 | 17 / 18 / 18 |
| 390 · SE(2) 1440 | 46 / 42 / 44 | 183 / 167 / 167 | 35 / 34 / 35 |
| 390 · SE(3) 175 | 33 / 31 / 32 | 133 / 133 / 133 | 22 / 23 / 22 |

The largest observed difference against the previous median was 10 ms for Compare and 4 ms for Source. Three repetitions cannot resolve small differences reliably. Dense Compare scrolling still has slow frames in all variants.

## Eager rendering stress test

Five alternating detached DOM construction runs per variant, excluding network, packet verification, layout and paint. SE(2) book 1 had 598 links to 578 distinct declarations. Creating all statement prefixes in plain text took 0.3 ms and 598 elements. Coloring them took 25.9 ms and 10,645 elements. SE(3) had 357 links to 277 declarations. Plain took 0.2 ms and 357 elements. Colored took 25.8 ms and 10,734 elements. These costs motivate coloring only on opening a statement. The test verified packet SHA-256 and declaration names and compared every formatted excerpt and source with its input text. The display is a lexical aid. It preserves indentation and does not infer mathematical meaning from color. The largest tested excerpt contained 11,670 characters, much smaller than the expanded kernel tree.

## Pyramid

SE(2) book 1 contains 816 displayed compiled value references. The purple overlay shows references among indexed proof records. A reference does not establish mathematical necessity. The external layer uses hollow squares for recorded source assertions such as DLMF §19.2 and filled squares for Lean library uses such as the intermediate value theorem. The latter is associated with 20 statements through linked declarations. SE(3) has no external-reference layer in this edition.

## Reproduce

Serve the local editions from build/ux-se2-34b6f22 on loopback port 8897 and build/se3-switch-preview on port 8898. Run separately.

    node site/article-layout-check.cjs
    node site/lean-format-perf.cjs
    node site/lean-format-stress.cjs

[Raw measurements](lean-format-results.json)
