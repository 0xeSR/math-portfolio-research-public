# K023: arbitrary fixed-corner rectangular-endpoint algorithms

The [golden-rate lower-bound proof](K023_GOLDEN_CORNER_LOWER.md) establishes Kenyon's explicit conjectural factor (3−√5)/2 for all irrational rectangles tiled by arbitrary finite layouts between unboundedly many fixed-corner rectangular endpoints. The proof is by three-terminal electrical response, shortest-path grounding, and a sharp shear-norm estimate. It does not require each macro to be a transverse strip or bound the residual aspect. A reviewer independently reconstructed the signs, path comparison, edge budget and projection argument. A separate script checked 2,760 finite rational networks including 2,300 with positive BC transfer. These finite tests do not replace the written theorem.

The [fixed-corner rate construction](K023_CORNER_MACRO.md) gives a concrete uniform step-by-step upper bound λ=0.7443, improving 3/4 for that wider class. Eight affine square placements preserve the corner at each macro endpoint. Exact rational geometry/rate tests and Lean trust-zero supporting scalar certificates are included.

Neither theorem evaluates the exact unrestricted optimal rate or treats algorithms that never have another rectangular residual. Note that the two-sided interval depends on the rate convention: the golden lower bound applies even with a fixed prefactor and the improved construction satisfies the stronger individual-step constraint. The underlying lower conjecture and improved construction are written proofs, not end-to-end Lean or specialist peer-reviewed claims.

AI-assisted research; the proofs, scope, and separate finite checks are disclosed explicitly. The previous manuscript and Lean package remain unchanged.
