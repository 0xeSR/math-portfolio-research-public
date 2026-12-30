# R178 / Charles Smart — literal lifted touching test and directional Taylor jet
Private verification checkpoint 27 December 2026. 10 named strict Lean 4.33 compiler and separate leanchecker passes. This addresses the actual lifted-test construction that had previously been supplied as an interface.

For a two-sided local upper contact of u(x)+t, the scalar directional quadratic inequalities force vertical slope 1 and nonnegative vertical curvature; directional upper contact of a B-Lipschitz u implies horizontal gradient norm at most B using the actual Euclidean squared-dot identity. The Lean proofs use explicit local positive radii and order inequalities instead of an assumed differentiation result.

Given the lifted test Ψ and a normalized local touching inequality on a coordinate cylinder, for every η>0 and c≥0 the actual restricted function
φ(y)=Ψ(y,t+s(y))−(t+s(y))+η s(y)^2/2, s(y)=−b·(y−x)/(c+η)
touches u from above at x on an explicitly derived positive-radius smaller coordinate box. This is proved as an actual function inequality, with the needed neighborhood containment obtained from the dot-product bound. The exact quadratic Schur-complement identity is verified for this restriction, including the added η penalty. Given directional second-order Taylor approximations of Ψ, the actual restricted test has directional Taylor approximation with slope p·v and curvature vᵀ[A−bbᵀ/(c+η)]v, because the remainder is literally unchanged along the affine restriction. The Taylor2 predicate uses explicit arbitrary-error/small-radius inequalities.

Remaining real-analysis interfaces: actual C² tests support these Taylor predicates, composition with affine maps gives C² tests, and directional Taylor coefficients coincide with gradient/Hessian; Euclidean norm/compactness and support separation as already documented. Morfe and ACJS are still cited analytic theorems, not proved from Lean primitives. No full viscosity theorem or priority assertion. AI assisted.
