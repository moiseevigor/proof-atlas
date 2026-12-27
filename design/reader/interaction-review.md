# Interaction review

The unit of navigation is a claim plus a declaration and, when selected, an occurrence route.
A tab is a choice of representation. An enlarged pane is a choice of size.

    Browse      [ map ] [ continuous article ] [ Lean ]
    Expand      [           article OR Lean           ]
    Phone       [ article ] above [ Lean OR map ]
    Audit       [ action ] -> [ state ] -> [ visible consequence ]

Use left-aligned text, Georgia for prose, system sans for actions and Menlo
for formal text. Paper #ffffff, ink #202124, secondary #586069,
active #234c91, rule #dce0e4 and unintended effect #a13d26.

Review of the previous build

- Trace used the archived citation as the left graph root. A user did not choose that occurrence.
- Forcing the proof to the top hid the title and moved the switch under the pointer.
- Phone navigation repeated the same choices along the top and bottom.
- A relative ordering label asked readers to predict a layout.

Keep the map's camera and selection when changing tabs. Keep the active tab
in place when the contents change. Use two expansion buttons and one way back.
Show exact term structure before search and supplementary metadata.

## Reproduction

Serve the gallery built from cb95ad4 on port 8884 and the revised gallery
on port 8881. Use the same browser build and public Collatz edition for both.
From the repository root with the site dependencies installed, run

```sh
CHROME=1 BASELINE_URL=http://127.0.0.1:8884/ ATLAS_URL=http://127.0.0.1:8881/ MEASUREMENTS=build/interaction.json node site/interaction-check.cjs
node design/reader/interaction-map.cjs
```

Open `build/interaction-review/index.html`. The output is self-contained.
Omit BASELINE_URL and MEASUREMENTS for the regression checks alone.

## What the comparison can establish

The old handler reset the evidence scroll and then aligned the whole proof
at the top. It also chose the archived reference for the diagram when
opening Trace without an explicit route. Returning to Source reversed the
movement and restored the result. The revised path preserves the tab offset,
keeps the existing graph and reuses the loaded packet. It still navigates on
an explicit occurrence selection. The browser test records both the graph
root and the active term because the two can legitimately differ.

The measurements compare browser endpoints on one proof. They do not measure
human comprehension or establish the independent contribution of each code
change. A request count measures browser requests, not network bytes.

## Coverage and selection

The toolbar fraction counts claims with at least one Lean link. One linked
claim can still have unformalized steps. Highlighting indicates the text
range recorded by the edition. The badge applies to the whole claim.

```mermaid
flowchart TD
  Toggle[Toggle Coverage] --> Marks[Show or hide links in place]
  Marks -->|Select phrase or claim badge| Inspect[Reveal Lean statement]
  Inspect -->|Focus or expanded text| Split[Keep passage visible beside or above Lean]
  Inspect -->|Same declaration in Map| Keep[Keep camera and Lean occurrence]
  Scroll[Scroll into another claim] --> Settle[Wait for scrolling to settle]
  Settle --> Check[Check edition and any required proof packet]
  Check -->|Still current| Commit[Update selection and visible views together]
  Check -->|Moved away| Ignore[Discard stale response]
```

The Collatz check measures the passage position before and after the split,
checks graph and proof node identity on repeat clicks, and delays a term
response by 550 ms while reversing direction. Run it against a local build.

```sh
CHROME=1 ATLAS_URL=http://127.0.0.1:8881/ node site/coverage-check.cjs
```
