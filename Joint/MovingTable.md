# Printing the moving table and extracting the tail

[Exterior stabilization](MovingRoof.md) treats only observations outside a bounded part of a chart. Here the output is a list of integers for each word of a single code. The extra label varies with the height of the half-space. A moving table requires a separate argument even for the rows whose spatial probes are inactive.

## The finite output

Fix the board alphabet, a Boolean edge test, a Boolean mark test, a rational chart and the geometric constants. Fix an exponent $e$ for the distinguished slot, a box size $N$ covering its span and the [exterior margin](MovingImage.lean), and a finite prescription of colors through the budget $B(N)$. The code uses four kinds of rows.

| Region and test | Construction |
| --- | --- |
| Inside the box | Take the eventual value in height of a full spatial test with the prescribed colors. |
| Outside with no active probes | Take the eventual value in height of the inactive spatial test. |
| Active outside, distance first in the quantifier order | Use any feasible finite sheet. Take the eventual height test, then the eventual distance test. |
| Active outside, height first in the quantifier order | Use a sheet with no marked paint. Take the eventual distance test, then the eventual height test. |

[LimitPixels](LimitPixels.lean) performs the two ordered tests on active probes. [StationaryPixels](StationaryPixels.lean) treats the first two cases. It suffices to keep the sign of the weight and its comparison with the roof bit until after the tests. Each auxiliary pattern stabilizes. There are finitely many patterns, so the final map back to physical labels preserves the eventual image.

The procedure [emitCode](MovingImage.lean) concatenates the four lists and numbers their labels. The executable function takes total color data but consults only the prescribed prefix for the interior. The semantic set of words is called `blueprint`. The theorem `canvas_ok` proves both inclusions before numbering. Under the local conditions below, [printed](RoofAtlas.lean) identifies the output after numbering, including the implicit empty word. The map of label numbers onto physical tests is surjective. This allows repetitions, while every row number lies below the emitted width.

## Sufficient conditions for a single realization

Suppose the prescription is the beginning of an eventually clean layout. For all sufficiently large heights $t$, [all_words](MovingImage.lean) gives an extension with the following properties.

1. All colors through the budget agree, and the original reachable component is unchanged.
2. Every selected paint at any address $n\ge t$ is unmarked.
3. The joint image of the resulting chart at this one height is exactly the blueprint.

The exterior theorem supplies an extension at each sufficiently large height. Equality of the interior images follows from the budget bound and the eventual stability of the finite set of interior words. On the complement all slot readings coincide with the common dark reading. These identifications are pointwise before the two images are joined. They justify using a single layout and a single height for the entire image.

## Why the converse is not circular

A negative input may have a legal finite segment with no global continuation. Suppose only that the segment satisfies the start, goal and local edge tests at its prescribed addresses, and that some eventually clean layout is available without any requirement to match the segment.

The [patching argument](RoofAtlas.lean) first fills the exterior using that unrelated layout. Choose a sufficiently large height above the prefix budget. For the interior use an unrestricted color sequence which agrees with the prescription through the budget and with the exterior sequence after the budget. For the exterior use the unrestricted version of the exterior sequence itself. Both sequences have no marks from the chosen height on. The two sequences can disagree on low addresses.

This gives three local statements at one common height. Each abstract word has a witness of the indicated kind. Every chart point supplies some word. Every word satisfies the same start, goal and edge implications whenever the corresponding local tests are visible. The empty word follows at a point where clipping sends the chart to zero. No global continuation is used.

## Extraction from an arbitrary realization

[RoofReadout](RoofReadout.lean) uses the local statements in an arbitrary realization of exactly the printed rows. The coverage axioms see the geometric tests, which agree for both color sequences. The edge implications then yield a partial run on the entire reachable component of an orbit.

The same orbit works for the tail statement. Its vertical direction lies in the open cone for the extra half-space. All sufficiently distant orbit points therefore lie in that cone. The calibrated tests force zero in the transverse coordinate at the point read from the local witness. Inside the clean region, membership in the moving half-space forces the observed color to be unmarked by the height inequality in the base module `Hierarchy`. More explicitly, if the nearest index were below the witness height $t$, the horizontal ratio would be less than $t+1$, whereas the vertical ratio would exceed $(t+1)^2$. This violates the clean-region bound.

For the prefix machine, `Print.necessary_at` returns the goal, the oracle access to the extracted bits, and absence of marks at all sufficiently large reachable addresses on **one** partial run. `Print.present_at` gives the reverse geometric step for a relatively computable global witness. These statements leave the choice and interpretation of the local mark test to the application.
