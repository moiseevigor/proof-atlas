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

See the [reader upgrade guide](reader-upgrade.md) for compatibility, host pins and rollback.

## Reading an edition

The default Focus view joins the indexed claims of the selected manuscript in order.
Each fragment is checked against its edition before display. PDF-only passages
remain available through Contents. Focus does not reconstruct missing prose.
Move to either margin, tap the menu or press M to show the controls. Escape
closes an open dialog or enlarged graph first. In an expanded pane it restores
the split with the same selected occurrence. Press Escape again
to return to Focus. In plain Focus it reveals the reading tools. Coverage displays the linked results for each claim.
Scrolling to a new section updates the selection without adding history entries.

Lean opens the selected declaration. Statement shows the recorded scope
and previews the inputs and conclusion from the compiled type. Select a row
to inspect its exact occurrence. Source shows the packet excerpt. Trace
opens the proof term. With no explicit selection, Trace starts at the archived
reference while the argument graph stays at the result. Selecting an occurrence
links the inspector and graph. Switching tabs keeps the selected route.

Use Expand Lean or Expand article to give one pane the full width. Restore
or Escape reopens the split. On narrow screens the top controls switch
between Focus, Lean and Map.

Map has two views. Pyramid places the claim in its manuscript. Drag to rotate,
Shift-drag to pan and use the wheel or zoom buttons to change scale. Argument
uses the composition index to show a local neighborhood of a result. The
index is bounded at 256 positions and the diagram shows up to six immediate
inputs. Where no composition rule applies, the diagram shows local term
structure. Select a node to open its occurrence in Trace. Edges describe
compiled structure and do not establish mathematical necessity.

To exercise every public edition, serve the built site on localhost and run
`ATLAS_URL=http://127.0.0.1:8877/ CHROME=1 node site/reader-check.cjs`.
Set `READER_SHOT=build/reader-` to save the desktop and phone examples.

## Inspect a proof

Open **Trace → Proof structure**. Select a binder, choose **Trace uses**, and enter an occurrence number. The selected variable links back to the binder in scope at that exact path. Two occurrences can share a stored node and refer to different binders. The URL records the path within the current edition. **Exact route** shows it alongside the node number. The search box and the exact term stand above the panel. After a click in the panel, **Exact term ↑** returns to them, and the lists you opened stay open. A label ending in * contains an operation whose definition the reader did not check.

Local steps are compiled let bindings. **Case split** links the major premise and each constructor alternative. Two alternatives appear side by side. Longer lists use a vertical rail. **Non-branching elimination** has a separate counter for operations such as equality transport and elimination from False. A branch exposes inputs only where the corresponding lambdas occur. For example, the successor branch of `Nat.rec` receives the predecessor and a recursive result, while `Nat.casesOn` receives only the predecessor. Select a call to inspect its function and ordered arguments.

**Proof composition** starts at the result and links an inference to its premises. Select a premise to follow it or return to its parent. The input and square lists jump to uses inside the derivation. [Composition measurements](composition.md) describe which steps are recognized.

[Recursor coverage and reproduction](recursors.md) describes the Lean version, slot checks and limits.

The counters follow expression order in the compiled body, including nested types. Shared subterms count once per route. The reader abbreviates formulas and labels familiar proposition heads as assumptions. Other inputs retain the generic input label. The raw tree remains available for unfamiliar forms. This structural view cannot establish which assumptions were mathematically necessary or recover the original sequence of tactics.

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

In a recognized arithmetic contradiction the reader groups signed terms above a cancellation link. Select a term to inspect its proof, or select the equality to see the rewrite that closes the argument. See the [arithmetic evaluation](arithmetic.md) for the scope of these labels.

For direct inequality proofs, **Argument behind the sum** groups terms by use of the opposite bound and traces supporting squares and hypotheses. Select a fact to open its occurrence in the sign proof. [Strategy evidence](strategy.md) defines the two coverage measures and explains when a contradiction can be independent of the goal.
