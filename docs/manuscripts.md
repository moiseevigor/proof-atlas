# Preparing a manuscript

Start from an immutable UTF-8 text file with LF line endings. Keep a PDF alongside the source if readers need to check the original layout. Inspect extracted text for missing equations, page numbers and column order before selecting passages.

Run proof-atlas draft paper.md review.html. To include formal material, append --lean-source Result.lean once per trusted local module. Open the HTML locally. Select claims, describe the inference in ordinary language and identify the assumptions. Record the exact declaration and passage for every proposed correspondence.

Save the plan beside the manuscript and modules. Use proof-atlas annotate paper.md plan.json edition, adding --compile only after reviewing all Lean inputs. Keep the original text unchanged. A change to its bytes requires reviewing the edition again.

Run proof-atlas check edition and open it with proof-atlas serve edition. Check the displayed passage, the direction of each implication and whether the formal assumptions are justified in the paper. An unlinked passage remains readable. A checked proof does not establish that the paper describes the same claim.

## Browser drafts

[![Start with a paper or explore the worked example comparing two temperature intervals.](landing.png)](https://moiseevigor.github.io/proof-atlas/)

The [web editor](https://moiseevigor.github.io/proof-atlas/) accepts a text PDF, Markdown, TeX or plain text and optional Lean files. Extraction runs in your browser. The downloaded review.html contains your inputs, so handle it as you would the sources. For PDF input, keep the generated transcript.txt as the edition source. Recheck mathematical notation and reading order. Scanned pages require separate OCR.

For optional suggestions, download [suggest.py](../site/suggest.py), install the openai Python package and run python suggest.py plan.json suggestions.json locally. Choose passage numbers and a model available to your account. The tool shows the exact excerpts and requires confirmation before asking for the key at a hidden prompt. Confirming sends those excerpts to OpenAI and may incur costs. Suggestions are saved separately. The local editor and Lean checks work without an API account.
