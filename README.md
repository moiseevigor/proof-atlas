# Proof Atlas

[![Tests and coverage](https://github.com/moiseevigor/proof-atlas/actions/workflows/ci.yml/badge.svg)](https://github.com/moiseevigor/proof-atlas/actions/workflows/ci.yml)

Follow a sentence in a scientific paper to its data, assumptions, and exact position in a Lean proof. Readers can inspect the proof term, see which variable a symbol refers to and record whether a formal result matches the prose.

[Browse the proof gallery](https://proofatlas.dev/gallery/) · [Try the interactive demo](https://proofatlas.dev/demo/) · [Open the reader and draft editor](https://proofatlas.dev/) · [Release files](https://github.com/moiseevigor/proof-atlas/releases)

[![The Collatz orbit from 12 reaches 16 at step five. Alongside it, Lean proves that powers of two reach one.](https://raw.githubusercontent.com/moiseevigor/proof-atlas/main/docs/reader.png?v=collatz)](https://proofatlas.dev/gallery/collatz/reader/#book=0&claim=0&id=0&node=term)

**Where does the proof take over?** [Trace the orbit of 12](https://proofatlas.dev/gallery/collatz/reader/#book=0&claim=0&id=0&node=term) and select **Show proof**. At 16, four halvings finish the walk. Whether every positive start reaches a power of two remains open.

**Did the sample warm?** [Change the instrument error](https://proofatlas.dev/demo/) to see where the conclusion stops following. Select the claim to compare the instrument error bound with the assumptions in Lean. Open **Proof term** to follow the exact inference, or **Confirm or dispute** to record your assessment.

The **Admissions** example lets you test 259 and 260 changed decisions against the same table. Both examples run locally in the browser. The Lean links open archived proofs for the original inputs.

## Famous problems

Read a [Collatz family](https://proofatlas.dev/gallery/collatz/), check [42 as three cubes](https://proofatlas.dev/gallery/sums-of-three-cubes/), or inspect a [necessary condition for twin primes](https://proofatlas.dev/gallery/twin-primes/). Each page links to the Lean proof and the wider problem at Bistro Research. [Reproduce or contribute an edition](docs/gallery.md).

## Read an example

Use Python 3.10 or later in a virtual environment. Install the PyPI distribution **lean-proof-atlas**. The command is `proof-atlas` and the Python import is `proof_atlas`.

~~~sh
python -m pip install lean-proof-atlas==0.134.0
proof-atlas init admissions --example reversals
proof-atlas check admissions
proof-atlas serve admissions
~~~

Open http://127.0.0.1:8766/. In the Berkeley admissions example, compare the pooled rates with the rates under a common mix of departments. Open **Article evidence** to inspect the records, then **Proof term** to follow the formal calculation. Lean checks the specified arithmetic. The historical data and causal interpretation require separate evidence.

Alternatively, run the prebuilt admissions example with Docker.

~~~sh
docker run --rm -p 127.0.0.1:8766:8766 ghcr.io/moiseevigor/proof-atlas:0.133.1
~~~

## Prepare a paper

~~~sh
proof-atlas draft paper.md review.html --lean-source Result.lean
# Open review.html, mark passages and download the plan as plan.json.
proof-atlas annotate paper.md plan.json edition --compile
proof-atlas build edition site
proof-atlas pack edition edition.zip
proof-atlas review-pdf edition copies   # article, ideas and Lean side by side, needs Tectonic
~~~

The editor also accepts plain text or TeX. Omit the Lean option and compilation for a prose-only edition. Compilation executes trusted local code and requires Lean 4.33.1. Serve the resulting site over HTTP. The ZIP carries project data separately from the reader.

## Integrate

- [Host guide](docs/module.md) covers static publication, Django, version pins and verification.
- [Edition format](docs/format.md) specifies the files that connect the text, positions and proof packets.
- [Figures](docs/figures.md) shows how a statement carries an interactive figure made of data.
- [Authoring](docs/manuscripts.md) describes the review process and input limits.
- [SE(2) reader](https://github.com/moiseevigor/se2-reader) provides an example of a separate scientific project.
- [Research program](https://moiseevigor.github.io/mathematics/2026/10/11/proof-atlas-research-program/) explains the geometric language and open evaluation questions.

Use trusted editions only. A project can contain HTML and executable guides. Isolate untrusted inputs from the host application and never compile unreviewed sources on a public server. Browser checks establish archive consistency. An unsigned saved report records a prior run. Independent verification requires rerunning Lean with trusted inputs.

## Development

~~~sh
python -m pip install -e . coverage
coverage run -m unittest discover -s tests
coverage report
~~~

CI checks the installed wheel and source distribution, measures Python branch and statement coverage, and boots a sample edition. The package has no mandatory runtime dependencies outside Python. See [reader provenance and third-party notices](src/proof_atlas/reader/NOTICE.md). Research articles, proof packets, third-party libraries and reader code have distinct terms.
