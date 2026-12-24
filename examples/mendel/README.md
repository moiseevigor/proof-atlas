# A printed discrepancy and two conditional calculations

Run from an environment with Proof Atlas 0.2 installed.

```sh
proof-atlas init counts --example mendel
proof-atlas check counts
proof-atlas serve counts
```

Open [the reader](http://127.0.0.1:8766/). Inspect row six, move to the pooled calculation and follow its citation back to the counts. Use the return button to resume the calculation. The final statement asks how the last digit changes under a hypothetical allocation.

## Evidence

Gregor Mendel, [Experiments on Plant Hybrids](https://www.mendelianum.cz/images/files/Mendel-paper-1866-english.pdf#page=4), translated by Scott Abbott and Daniel J. Fairbanks, *Genetics* 204 (2016), 407–422, [DOI 10.1534/genetics.116.195198](https://doi.org/10.1534/genetics.116.195198). The [outline](../../src/proof_atlas/mendel.json) reorganizes the printed counts on pages 410–411 into a table and adds an editorial analysis. The file pins this translation only. No attribution of the discrepancy to Mendel, an editor or a translator follows from these checks.

The printed categories for experiment six sum to 858 against a total of 868. [Counts.lean](Counts.lean) checks that gap, the two column sums and an interval for their ratio using natural numbers. The proof uses no reported axioms. The Python replay separately checks that the arithmetic mean of the seven individual ratios and the ratio of sums both round to 2.98.

[Sensitivity.lean](Sensitivity.lean) quantifies over all nonnegative integer pairs adding to ten. It proves exact bounds and the cutoff for crossing 2.985. Its axiom report lists propext, Classical.choice and Quot.sound. Interpreting the inequalities as rounding uses a positive denominator and the stated rounding convention. Allocating ten extra observations is a hypothetical exercise. The historical reason for the gap remains unresolved.

## Independent replay

With the package installed, Lean 4.33.1 on PATH and Poppler's pdftotext available, run from the project root using a local copy of the linked PDF.

```sh
python examples/mendel/replay.py /path/to/edition.pdf fresh-counts
```

This checks the file hash before extracting all 21 counts and totals from the seven paragraphs. It checks the integer sums in the formal source, recomputes both averages with rational arithmetic, enumerates all eleven allocations and recompiles both theorems. Re-exported packets, Lean text, routes and axiom lists must agree with the packaged records. Object hashes can differ across platforms. The replay writes a fresh local edition and never fetches or submits anything.
