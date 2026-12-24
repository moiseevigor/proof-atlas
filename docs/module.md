# Hosting Proof Atlas

Pin the distribution version in your dependency file and record the reader digest alongside your build. A package version selects the implementation. A reader digest identifies the static files. An edition separately identifies the manuscripts and evidence.

~~~python
import proof_atlas as atlas
from proof_atlas import project

print(atlas.about())
project.validate("edition", packets=True)
project.build("edition", "site")
~~~

Choose a fresh destination outside the edition. The generated site includes the exact reader files listed in atlas.template()["files"]. Keep manuscript-specific guides and the data in the consuming repository. Run the package tests when upgrading and compare each generated reader asset to atlas.read(path).

## Print a review copy

`proof-atlas review-pdf` typesets each LaTeX article on wide A3 pages in three columns. The ideas behind a statement are on the left, the article is in the centre and the Lean statements are on the right. A numbered mark in the text and the same number on the right belong together. Install [Tectonic](https://tectonic-typesetting.github.io) first.

```sh
proof-atlas review-pdf atlas copies --folder path/to/the/article
```

`--folder` is the folder holding the original `.tex`, for its figures and references. Leave it out when the article has neither. `--book 0` makes one article, `--link URL` links every Lean result to a reader and `--tex` writes the LaTeX alone.

The article is printed word for word with its own numbering. The Lean code keeps every character of its source except spaces and line breaks, and the command stops if any other character differs. Beside each statement the margin says what is *context*, *given*, *assumed* and *shown*. The colours come from the names in the text, not from Lean. Underlined names open their definition at the end. A name whose definition cannot be identified has no link. Printing does not run Lean, and the tick boxes under a result record nothing in the atlas.

`--add` also puts the PDFs into the edition. The reader then shows **Review copy** beside **PDF**, opened at the current statement. Each copy is tied to the SHA-256 of its article, so `proof-atlas check` refuses an old copy after the text changes. Add copies before attaching a replay report.

`--lean FOLDER` also looks up definitions in the project's own Lean folder and marks each one as not in the atlas. Such a copy is for your own use: `--add` refuses it.

## Django

Install Django in the host application. For an immutable trusted edition, add a route to your URL configuration.

~~~python
from proof_atlas.django import mount

urlpatterns = [
    mount("research/", "/srv/edition", allow=lambda request: request.user.is_authenticated),
]
~~~

A multi-project host can instead use atlas.uses(manifest), atlas.read(relative_path) and atlas.check(rows, read_index). Read package files first for ProofAtlas/2. Keep authorization, storage and script review in the host. Pass a reference_policy callback to screen reference text after structural validation. Cache references.json in addition to the required INDEX entries when references are enabled.

## Carry a report through Bistro

Run proof-atlas replay edition --compile with trusted sources, save the JSON output, and pass its path to pack with --report. Add --judgments for each disjoint inspect report made with --compile or --objects. Each report is unsigned. Re-open Proof term and select Saved Lean positions to inspect it.

## Move recovered paths between readers

Use proof-atlas citations --help to inspect the available scan and export modes. An edition with chainEvidence binds recovered paths to a particular set of packets. Copy the complete data archive together.

## Compare a printed claim with a recovered call

Use pack --path-guide with a portable joint scan. The comparison records an editorial interpretation of a specific excerpt and a formal premise. Readers still need to decide whether they agree.
