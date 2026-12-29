# Figures beside a proof

A statement can carry an interactive figure. The reader shows it on a **Visual** tab beside **Proof**: sliders, a curve, its curvature and one integral, all sharing one movable point.

A figure is data. The project writes formulas, the installed reader draws them. No project code runs, nothing is loaded from elsewhere, and exploring a figure records nothing about the proof.

## Try the example

~~~bash
python -m zipfile -e examples/figures/arch.zip arch
proof-atlas figures arch examples/figures/figures.json
proof-atlas serve arch
~~~

Open the statement, choose **Lean**, then **Visual**. The example is invented. [Arch.lean](../examples/figures/Arch.lean) proves that the arch and its stated slope are zero at both ends for every integer height. The figure shows real heights too, and says so.

## What the command does

`proof-atlas figures PROJECT PLAN` reads a JSON plan such as [figures.json](../examples/figures/figures.json) and

1. ties each figure to the SHA-256 of its statement's page and, when `term` names a Lean result, of that compiled result;
2. draws a still picture for each figure that names none;
3. writes `figures.json`, pins it as `pins.figures` in `atlas.config.json` and checks the edition.

If the statement or the Lean result changes later, `check` and `pack` refuse the edition until you have looked at the figure again and run the command again. A reader given such an edition anyway withholds the drawing, says why and shows the still picture.

## Fields

| Field | Value |
|---|---|
| `id`, `title`, `alt` | A short name used once, a title, and what the picture shows in words |
| `renderer` | `curve/1`. An edition may name a renderer this reader does not have: it then shows the still picture |
| `article`, `claim` | The manuscript (the first one if left out) and the statement |
| `term` | Optional: the Lean result, linked to this statement |
| `params` | One to three inputs: `label`, optional `unit`, `min`, `max`, `step`, `default` |
| `sample` | The point that moves along the curve: the same fields and its `name` |
| `functions` | Up to 12 formulas in order. Each may use the inputs and the ones before it. `y`, `dy` (its slope) and `k` (the curvature) are required |
| `derivatives` | Which formula is the derivative of which, for example `{"dy": "y"}` |
| `integral` | `label`, the formula `of`, and an even number of `steps` up to 400, for Simpson's rule |
| `ends` | Points where the slope is drawn as pinned |
| `steps` | Optional buttons: `text`, the values to go `at`, and a `route` to a position in the Lean term |
| `axes`, `conditions` | Optional axis names, and the range or assumptions in words |
| `fallback` | Optional: your own still picture (`.svg`, `.png`, `.webp`) in the edition |

A formula holds numbers, names, `+ - * / ^`, parentheses and `sqrt sin cos tan exp log abs`, up to 200 characters.

## What the labels mean

- **exact formula**: the plot evaluates the author's formula. It does not say that Lean proved it.
- **numerical**: Simpson's rule. The text under the plots says how much the value moves when the steps double.
- A stated derivative is compared with the slope of its function at 19 places for the lowest, middle and highest value of each input. That catches a wrong sign. It is a test, not a proof.

## Keyboard, address and saved reviews

Arrow keys move a slider and switch the tabs. Escape leaves the full width and keeps the inputs. The open figure and its inputs are part of the page's address, so a link, Back and a saved review bring them back. An address made for another version of the figures opens at the usual inputs and says so.

## Hosts

A host that keeps figures with comments sends `figures: true` in its context. The reader then offers **Attach to a comment** and sends `{figure, at, pin}`: the name, the inputs such as `h:0.7,x:0`, and the SHA-256 of `figures.json`. The host should check all three against its own copy of the edition.
