# Proof atlas data, format ProofAtlas/2

A project supplies a reading order, manuscripts, claims and optional formal evidence. The installed reader supplies navigation, evidence views and reviews. This contract is adapted from Bistro's `web/public/proof-atlas-data.md` at revision `e773e9b0f3d708b248213e2fefe4926c132b5091`.

Run `proof-atlas init my-atlas` to create a complete example and `proof-atlas check my-atlas` to inspect its edition and archived references. See [the module guide](module.md) for the authoring format and host API.

The check says the data is whole and points at itself correctly. It does not say that a statement, a link or a proof is right.

## Files

| File | Needed | What it holds |
|---|---|---|
| `atlas.config.json` | always | The atlas's name, reading order and words |
| `books.json` | always | The manuscripts and their statements |
| `atlas.json` | always | The Lean theorems, `[]` when there are none |
| `read/editions.json` | always | The SHA-256 of every reading page, tied to its place in the manuscript |
| `read/<book>-<statement>.html` | for each statement | The statement as HTML. Formulas are HTML made by KaTeX: the reader has its style and fonts |
| the `.tex` files | always | The exact text the line numbers refer to |
| the `.pdf` files | optional | Same name as the `.tex`. Without them set `"pdf": false` |
| `terms/<n>.gz`, `lean/<Module>.lean` | with Lean | The compiled proof of theorem `n`, and the Lean source of its module |
| `terms/helper-<n>.gz` | when listed by `chainEvidence` | Supplemental theorem packet for a recovered citation path |
| `annotations.json` | when pinned by `pins.annotations` | [Editorial plan](manuscripts.md) with resolved manuscript lines and optional Lean source digests |
| `figures.json` | when pinned by `pins.figures` | [Interactive figures](figures.md), each tied to the SHA-256 of its statement and Lean result |
| `bounds.json` | when pinned by `pins.bounds` | Inputs and tests for a generated interval edition |
| `axioms.json` | with Lean, optional | The axioms each theorem rests on |

`<book>` and `<statement>` count from 0. Statements come first, then passages. File names of the reader itself (`index.html`, `app.js` and so on) are left out on arrival.

## atlas.config.json

The optional `chainEvidence` field carries [recovered citation paths](module.md#move-recovered-paths-between-readers). Its `report` string contains the unsigned JSON scan, `sha256` hashes that string as UTF-8 and `packets` maps each supplemental path to the SHA-256 of its compressed bytes. The keys must exactly match the numeric IDs in the report’s `helpers` map using the file pattern above. Each helper’s `sha` hashes the decompressed bytes. IDs are local to the scan and start beyond the last indexed declaration. When `replayEvidence` is absent, `chainEvidence.original` preserves the original settings instead.

The optional `chainEvidence.guide` is the UTF-8 JSON text of a [path comparison](module.md#compare-a-printed-claim-with-a-recovered-call). Its sibling `guide_sha256` hashes that text. The guide identifies the scan by digest. Replacing the guide leaves the native scan unchanged.

The optional `replayEvidence` field travels with [portable reports](module.md#carry-a-report-through-bistro). Its `original` string preserves the exact UTF-8 configuration before attachment. Removing both evidence fields must leave the same JSON content as the original. Its `index` is the SHA-256 of `atlas.json`. Its `report` string contains the unsigned JSON report, and `sha256` hashes that string as UTF-8. Removing declared helper packets and replacing the packaged configuration digest with the original digest reconstructs the edition manifest used during replay. The attachment cannot contain a second attachment. The complete configuration has the same 25,000,000-byte limit as other indexes.

| Field | Value |
|---|---|
| `schema` | `"ProofAtlas/2"` |
| `name` | Shown at the top and in the tab |
| `key` | 1 to 40 small letters, digits or hyphens. Readers' own notes are kept under it, so never change it |
| `story` | One object for each manuscript: `title`, `question`, `lead`, `start` (the statement opened first), `groups` |
| `story[].groups` | `[first statement, title, explanation]`, from statement 0 upwards |
| `tour` | Optional guided reading: a list of `[book, statement]` |
| `steps` | Optional: `{statement id: how its proof works, in a sentence or two}` |
| `pdf` | `false` when there is no PDF |
| `review` | Optional [review copies](module.md#print-a-review-copy): `{"paper.tex": {"file", "sha256", "source"}}`. `file` is a PDF in the edition, `sha256` its digest and `source` the SHA-256 of the `.tex` it was made from |
| `lean` | Optional: the Lean version |
| `intro` | Optional opening page: `title`, `lead` |
| `notes` | Optional caveats shown beside the evidence: `links`, `marker`, `axioms`, `references` |
| `preferred` | Optional, one for each manuscript: the last part of the Lean name opened first |
| `levels` | Optional: `{statement id: coverage label}`, for example `"Partial · cut formula assumed"` |

## books.json

A list of `{file, sha, claims, passages}`. `sha` is the SHA-256 of the `.tex` file. Each statement in `claims` holds:

| Field | Value |
|---|---|
| `id`, `kind`, `number`, `title` | For example `thm:sum`, `theorem`, `2`, `A sum of two even numbers is even`. `id` is unique in its manuscript |
| `scope` | What the statement assumes, or an empty text |
| `line`, `end` | Its first and last line in the `.tex` |
| `spot` | `[PDF page from 1, height on the page from 0 to 1, line]` |
| `ids` | The rows of `atlas.json` linked to it. Leave it empty when there is no Lean: the reader then says so |
| `cites` | `{statement: line}`: what its proof cites |
| `used` | The statements whose proofs cite it |
| `proof` | `[line, spot]` of its proof, or `null` |

A passage has the same fields up to `ids`. It is shown in the PDF.

## read/editions.json

- For each manuscript: `{"paper.tex": {"source": SHA-256 of the .tex, "pdf": SHA-256 of the PDF}}`.
- For each statement: `{"0-3": {"source", "claim": its id, "lines": [line, end], "links": its ids, "html": SHA-256 of read/0-3.html}}`.

## atlas.json

One object for each Lean theorem: `name`, `title`, `scope`, `claim`, `at`, `module`, `hash`, `sha`, `line`, `dep`, `path`, `source`, `quote`, `size`, `spot` and `links`. `links` is `{"value": {row: path}, "type": {row: path}}`: the other rows its proof and its statement use. `sha` is the SHA-256 of the unpacked `terms/<n>.gz`, and the reader checks it. The [SE(2) atlas](https://github.com/moiseevigor/se2-reader) is a complete example.

## Scripts

Data holds no scripts. A project's maintainers may add guides of their own with `"guides": true` and a `guides.js` that exports the names in the reader's `no-guides.js`.

## Article correspondence and coverage

An article can set `edition` to its manuscript edition identifier and include
`correspondences` on **every** claim, in the same order as `ids`. Use an empty
array for unlinked statements. Each row owns its `label` (claim ID), `term`
(index), `name`, `title`, `scope`, and `relation` (statement, part or ingredient).
Reuse the same packet across claims. Keep the scope and range on each row.
Store inclusive 1-based `first`, `last` and the exact `quote` joined with LF,
or omit all three. Ranges belong to the statement or a span in `proofs`.

Use `proof_atlas.correspondence.type_hash(packet)` as `typeHash`. Keep the type
digest at scope preparation in `scopeTypeHash`. Unpinned and mismatched links
remain visible and contribute no current relation. This compares serialized
kernel types structurally. It does not test definitional equality, interpret
prose or verify the bodies of constants referenced in a type.

- Claim `target` has `relation`, positive integer `priority` (1 first), and `note`.
- Claim `clauses` maps item labels to inclusive line pairs. Link `clauses` names
  the items covered. Even a statement link restricted to items counts at most
  as part for the enclosing claim. Whole-claim links imply no item counts.
- Link `assumptions` lists extra hypotheses. Omission means unassessed.
  `alternatives` lists editorial alternatives for the particular argument.
- Set `fingerprint` with `correspondence.fingerprint(row)`. A human `review`
  records `reviewer`, ISO `date`, `edition`, the reviewed `fingerprint` and
  `verdict` (agree, dispute or uncertain). Retain the original review when
  rebuilding. A changed link or edition makes it stale. Authorship is reported.
- Set `book["coverage"] = correspondence.report(book)["totals"]` to enable the
  reader report. It counts the strongest current relation once per statement.
  The citation view follows indexed statement references, including cycles.
  A gap means no current statement-level link. It does not imply a missing proof.

Run `proof-atlas coverage DATA --json > snapshot.json`, then
`proof-atlas coverage NEXT --previous snapshot.json`. Both editions may be
folders or archives. Compare the same book index. JSON snapshots are local
records supplied by the editor and include manuscript excerpts. The comparison
lists changes to strongest relations, including gains and losses.

New review copies carry a digest of rendering inputs. Run
`proof-atlas review-pdf DATA NEW_OUTPUT_DIR --add` after changing those inputs.
On typesetting failure inspect the retained TeX and the indicated link or
definition. Old editions without correspondence records and without an input
digest retain their original article-only check.
