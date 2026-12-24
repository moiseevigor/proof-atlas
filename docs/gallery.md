# Proof gallery

[Browse public editions](https://proofatlas.dev/gallery/) or [suggest one on GitHub](https://github.com/moiseevigor/proof-atlas/issues/new).

The first three notes cover a family of Collatz orbits, an integer witness for 42, and a necessary residue condition for twin primes. Each mathematical edition contains two compiled results. The second follows an odd Collatz step, changes one cube, or shows a composite endpoint. Both results link directly to the selected occurrence in the reader. The diagrams are illustrations. The full problem pages live in the [Bistro Research gallery](https://bistroresearch.com/gallery). No account or API key is needed to read the public editions.

The homepage and gallery share the same seven entries. Hosted readers have a Gallery link that works on a direct visit. The four science readers let you change a weighting, a hypothetical count, an interval width or a measurement error. These browser calculations illustrate sensitivity. The proof link always selects the original archived theorem. Changing a control leaves the claim and downloadable edition unchanged.

## Propose a problem

Provide a stable primary reference and edition, a public Bistro problem URL when available, an exact claim, its assumptions, what remains unresolved, a counterexample to a tempting stronger claim when possible, and a Lean source with its compiler version and redistribution terms. Clearly attribute existing results. Use only material intended for public release. Keep private datasets, signed links and unpublished submissions out of public issues.

A maintainer reviews the source and permission to redistribute, recompiles the Lean declaration, checks the axiom list, and compares the prose to the declaration before merging. Open problems must state the narrower result on the gallery card. A proof of one case does not settle a conjecture.

## Reproduce the three mathematical editions

From a clean checkout, install the package in a virtual environment and put Lean 4.33.1 on PATH. Read the Lean files in site/editions before running them. The exporter compiles local sources. The public website serves saved packets and never runs a visitor's Lean code.

~~~sh
python -m pip install .
python site/editions/compile_examples.py
python site/build.py
npm ci --prefix site
node site/style.cjs
npx --prefix site playwright install chromium
node site/gallery-check.cjs
~~~

The site builder compares the Lean source in each saved packet with the checked-in source plus its axiom command. It validates the edition and produces a data-only ZIP for offline use. The browser test opens each proof term and each scientific reader. These checks do not automate the human comparison of claims and theorems.

## Discovery plan

| When | Action | Evidence to record |
| --- | --- | --- |
| Launch | Submit the HTTPS sitemap in [Search Console](https://search.google.com/search-console). Link the gallery from the homepage, GitHub README and the three corresponding public Bistro pages. | Sitemap fetch, canonical URL and working proof links. |
| Week 1 | Inspect the homepage, gallery and three notes in Search Console. Request indexing for missing pages after checking their live render. | Indexing status, selected canonical and any excluded URLs. |
| Weeks 2–4 | Review search queries per note. Improve titles and explanations when queries reveal a mismatch. Add a worked example or figure where a reader gets stuck. | Search impressions, clicks and click-through rate by page. Keep new pages separate from older pages. |
| Monthly | Choose another problem with a short, reproducible theorem and a clear limit. Invite a domain reviewer before release. Share the checked note with a relevant mathematics or Lean community after approval. | Reproduction report, review outcome, corrections and public references. Compare complete 28-day periods. |

The sitemap includes the static explanations and the interactive demo. Proof positions use URL fragments and share the parent edition. Search Console measures Google Search visibility. Direct visits, referrals, and proof interactions require separate measurement. Do not collect uploaded papers, file names, proof text, or API keys. Review consent and retention before adding analytics.

[Google sitemap guidance](https://developers.google.com/search/docs/crawling-indexing/sitemaps/build-sitemap) explains discovery. Submission does not guarantee indexing or traffic.
