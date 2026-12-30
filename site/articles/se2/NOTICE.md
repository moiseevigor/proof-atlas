# What the licence covers

The code of the reader is under the MIT licence, see [LICENSE](LICENSE). These parts are not. Copyright (c) 2026 Igor Moiseev, all rights reserved:

| Part | Where, inside `se2/pyramid/public` |
|---|---|
| The three manuscripts and their typeset pages | `*_se2.tex`, `*_se2.pdf`, `read/` |
| The Lean sources | `lean/` |
| The proof packets and indexes made from them, except the third-party content below | `terms/`, `atlas.json`, `books.json`, `axioms.json`, `guide-index.json`, and the ledger in `web/public/research/se2` |

# Third-party parts

| Part | Where | Licence |
|---|---|---|
| KaTeX styles and fonts | `se2/pyramid/public/katex.min.css`, `public/fonts` | MIT, `public/KaTeX-LICENSE.txt` |
| PDF.js | `se2/pyramid/public/pdf.min.mjs`, `pdf.worker.min.mjs` | Apache 2.0, `public/PDFjs-LICENSE.txt` |
| Heilbronn example, from [axiom-archivist/heilbronn-a248866](https://github.com/axiom-archivist/heilbronn-a248866/tree/eaa393dc97a658d22fb8de4216242ff934373289) | `se2/pyramid/public/heilbronn*`, `grid-moves.js`, `move-terms.js` | MIT, `public/heilbronn-license.txt` |
| Names and types from Lean and Mathlib inside the proof packets | `se2/pyramid/public/terms` | Apache 2.0, [Lean](https://github.com/leanprover/lean4), [Mathlib](https://github.com/leanprover-community/mathlib4) |
