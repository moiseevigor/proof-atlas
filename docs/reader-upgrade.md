# Upgrading the reader for continuous reading and pane expansion

## Compatibility

This is a reader and navigation change. The edition contract stays at
`ProofAtlas/2`. Existing static deployments keep their bundled reader.
Manuscripts, proof packets, occurrence routes and saved edition archives do
not require conversion for this update. An archive alone does not include
the new reader.

| Deployment | Upgrade |
| --- | --- |
| Static website | Rebuild into a new directory. Replace the entire generated site together. |
| Application using `Edition` | Install the chosen package and restart the application so it reloads the reader. |
| Application using `PreparedEdition` | Re-prepare each edition with that same package. Switch the runtime, manifest directory and trusted pin together. |
| Custom or embedded reader | Refresh the complete asset set from `proof_atlas.template()["files"]`, including `continuous.js` and `argument-map.js`. Check custom navigation and CSS. |

A prepared manifest includes the reader digest. The new runtime rejects an
old reader digest even when all article and packet bytes still match. Do
not edit that manifest or bypass the pin.

## Staging and rollback

Use an isolated environment with your chosen package build. Keep the old
environment and output directories. Record the reader version separately
from the distribution version and the per-edition host pin.

```sh
python -c 'import proof_atlas as a; print(a.about())'
proof-atlas check edition.zip
proof-atlas build edition.zip site-next
```

Use the original edition directory or ZIP. The destination must be new
and outside the edition. Repeat any build-time report, guide, judgment
and host navigation steps used for the previous release. Run static
previews on localhost or HTTPS so the browser can check digests. Switch
the served directory atomically and invalidate previously cached assets.
To roll back, restore the previous complete directory and cache version.

For a prepared host, run the following for **each** edition in the same
environment as the new runtime.

```sh
pin=$(proof-atlas prepare-host edition.zip host-next) &&
  proof-atlas check-host host-next --pin "$pin" &&
  printf '%s\n' "$pin"
```

Store the printed pin separately in trusted host configuration. Retain the
previous package, host directory and pin as a rollback set. Never mix sets.

## Navigation and verification

- A bare URL opens Focus at the first indexed claim. Use an explicit claim
  for a previous featured starting point. PDF-only passages remain separate.
- Existing `mode=article|lean|geometry` and `view=read|lean|tree` values
  remain valid. The tab names are now Statement, Source and Trace.
  Existing explicit proof links still take precedence over Focus.
- Use `layout=verify` for expanded Lean or `layout=paper` for the expanded
  article in Lean or Map mode. Earlier preview links with `layout=verify`
  now expand Lean. Remove the layout parameter for a split view.
  For example, `#mode=lean&view=lean&layout=verify&book=0&claim=0`.
  Add `map=pyramid` or `map=argument` in geometry mode.
- Integrations tracking scroll position should use `#stream`.
  `#reader` holds the active claim. Browser tests should reveal the tools
  with M and select Coverage explicitly when checking annotations.
- Check an old saved occurrence link, a claim without evidence, both maps
  and a source-to-article round trip. Compare rendered source text with
  the packet. The Statement preview abbreviates terms. Its rows link to
  the original type routes. Source numbers count lines within the displayed
  excerpt, while the module link gives the recorded declaration line.
  Changing layout does not rerun Lean or certify the article interpretation.

## Comparison and deep proof navigation

Use Compare from the reading toolbar or append `&compare=1` to an existing
article hash. The reader consumes this one-time option on opening. Close or
Escape returns to the underlying article. Search starts with the indexed
prose, names and loaded statements. Load all statements checks the rest of
the linked packets for this manuscript. The comparison is scoped to claims,
including partial correspondences. Keep the original PDF available for
material outside the claim index.

Rebuild all reader assets together, including locate.js. The large-proof
walkthrough and test protocol are in
[the design review](../design/reader/large-proof-review.md).
