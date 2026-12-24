# Preparing a manuscript

Start from an immutable UTF-8 text file with LF line endings. Keep a PDF alongside the source if readers need to check the original layout. Inspect extracted text for missing equations, page numbers and column order before selecting passages.

Run proof-atlas draft paper.md review.html. To include formal material, append --lean-source Result.lean once per trusted local module. Open the HTML locally. Select claims, describe the inference in ordinary language and identify the assumptions. Record the exact declaration and passage for every proposed correspondence.

Save the plan beside the manuscript and modules. Use proof-atlas annotate paper.md plan.json edition, adding --compile only after reviewing all Lean inputs. Keep the original text unchanged. A change to its bytes requires reviewing the edition again.

Run proof-atlas check edition and open it with proof-atlas serve edition. Check the displayed passage, the direction of each implication and whether the formal assumptions are justified in the paper. An unlinked passage remains readable. A checked proof does not establish that the paper describes the same claim.
