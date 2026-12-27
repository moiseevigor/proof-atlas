# Reader proposals

Use one continuous article and keep the passage under the reader's eye fixed
when the margins change. The examples below use both public Collatz declarations.

    Paper       [contents]        manuscript        [tools]
    Review      [contents]   manuscript   |   current Lean passage
    Structure    proof map  | manuscript   |   optional Lean passage

Paper centers a left-aligned text column with centered equations. Either edge
can reveal controls. Review opens the matching lines to the right, with a
choice of interpretation, source or exact occurrence. Structure gives the
left margin to the argument or the compiled expression. Controls stay in
reach on a phone through a single bottom sheet.

Use paper #ffffff, print #202124, secondary ink #586069, rule #dce0e4,
selection #234c91 and coverage #e8f0fc. Georgia carries the prose, native
math the equations, system sans the controls, and Menlo the Lean source.

Design review
-------------
A permanent toolbar and a dashboard of coverage counts would compete with
the paper. Replace them with edge controls, a section-aware contents list
and an optional margin mark for each passage. The graph should show the
current proof and its inputs. Keep the term graph separate from the author's
argument. Reuse the same passage anchors in every layout. No card grid,
intro screen or forced tour.

Build with `python3 design/reader/build.py` from the repository root.
Open the generated files in `build/reader-proposals`. The prototype is
separate from the production reader. The article and source correspondences
are editorial. The build checks source and packet paths against the public
gallery records. A successful check does not establish semantic equivalence.

Press M or approach either margin to open the tools. Escape returns to
the paper. Drag the map to rotate, Shift-drag to pan, or use arrow keys
and +/−. Select a node to jump. With Lean term selected, choose a child
to descend, or its parent to go up. Trace records the full route.

Run `node design/reader/check.cjs` after building with Playwright available
on NODE_PATH and Chrome installed. Screenshots are written beside the HTML.
The test covers four viewport widths, mouse rotation at minimum zoom,
section jumps, coverage, source expansion, trace, and unsupported prose.
