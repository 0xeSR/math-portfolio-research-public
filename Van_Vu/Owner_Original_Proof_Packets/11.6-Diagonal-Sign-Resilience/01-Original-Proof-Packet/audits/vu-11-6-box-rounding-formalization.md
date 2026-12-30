# Vu 11.6 — rounding, normalized box rarity, and counting chain
25 December 2026, 12:18 UTC. Formal proof checkpoint from the sign-specific alternative to the HSW conditional atom argument. All declarations listed here were checked in Lean 4.19.0 with only standard axioms `[propext, Classical.choice, Quot.sound]`. This is not a priority or originality claim; the final Vu statement also requires the structural/rank theorems and the final prefix/singular-probability assembly.

## Exact combinatorics and random rounding
- `StubbornSlackEncoding.lean`: unique signed odd bits, exact graph-subspace encoding for approximate integer relations, cardinal preservation and projection span identity.
- `StubbornLittlewoodOfford.lean`: actual finite sign-cube Sperner bounds, partial-coordinate LO, central binomial decay, triangular counting and no-axis subspace density bound.
- `StubbornAxisQuotient.lean`: removes coordinate axes preserving codimension and relative density; `far_dense_relation_bound` bounds rank by the codimension plus a loss depending only on sign-cube density.
- `StubbornRounding.lean`: finite independent floor/ceil weights, unbiasedness, variance and Chebyshev.
- `StubbornRoundingSlabs.lean`: dyadic summation and one rounded vector with simultaneous upper centered slabs at all radii a≥h, lower slab and squared rounding error ≤h².
- `StubbornRoundedNet.lean`: finite eligible subset maximizer and incompressible spread, and concrete rounded net vector. No topological supremum assumption is used.

## Actual volume and integer-net counting
- `StubbornJitter.lean`, `StubbornJitterVolume.lean`, `StubbornJitterCells.lean`: finite sign reflection of an arbitrary real half-unit jitter; measure-preserving reflections; good jitter volume at least 7/8; half-open translated integer cells pairwise disjoint; exact smoothed Gaussian lower bound after recentering.
- `StubbornBoxes.lean`: integer grid floor partition, norm-sensitive box count and transfer of norm/spread to every coefficient point.
- `StubbornBoxNormalization.lean`: finite product of scaled interval restrictions equals scaled ambient Lebesgue restricted to box. All volumes are actual normalized product measures, not expectation surrogates.
- `StubbornIntegerNetCount.lean`: aggregate good jitter cells and box tail to count integer net members.
- `StubbornFiniteNet.lean`: explicit finite candidate integer net and integer center selection; center set finite count.
- `StubbornFiniteNetCount.lean`: box width m=floor(ν/(8T)) (≥ν/(16T)); occupied box geometry `∑z_i²≤34n/T²`, spread on >s coordinates at threshold ν/(4T); net count `#finiteNet≤exp(-Mn)*(netConst ν/T)^n` under exact per-box rarity threshold B*T/h and L≥8√(2π)e^18 B, where `netConst ν=16exp(2(4096/ν²)+2)`.
- `StubbornModerateSpread.lean`: finite moderate spread subset from norm and lower spread; `StubbornScaleConstants.lean` proves eventual T conditions and actual box spread, plus integer centers bounded by 128^n; cutoff n^90/2^n.

## Final actual rarity — no assumed tail
- `StubbornFarScale.lean`: exact Gaussian constants for b=n/2, s=√n/2, N≥c*√n, N/2^n≤n^-90 and n≤k² (cantor's eventual far theorem imports this module).
- `StubbornOccupiedRarity.lean`: `binary_center_absorb`, `occupied_rare_from_binary_tails`, `eventual_occupied_box_rare`. Set N=1/T, h=√n, U=√(136/δ), ν'=ν/4, δ'=δ/4, B=`densityThreshold ν δ=(lowConstant ν' δ'+4)/(2π)`. Geometry implies `∑z_i²≤34 N² n`, and ≥2δ'n coords with |z_i|≥ν'N. The center set size ≤128^n and both intermediate/far uniform-box tail ≤2^-Kn give total `(1+128^n)2^-Kn≤e^-Mn` for K≥8, K−8≥2M (using log2≥1/2). All eventual parameters depend only on fixed ν,δ,M, uniformly in T,L,q.
- `StubbornUnconditionalRarity.lean`: `uniformFarTail` derives the exact far input by definitional equality from `StubbornEventualFarTail.eventual_uniform_far_tail` at phase center −t. `2/(N√n)=1/(N(√n/2))` is the only arithmetic identity. Main `eventual_occupied_box_rare_unconditional` has no assumed analytic tail: for every 0<ν≤1, 0<δ≤1 and M:ℝ, eventually for all positive scales n^90/2^n≤T≤2ν/√n, all L and every occupied coefficient box q, its actual normalized measure of some integer center's smoothed density ≥B*T/√n is ≤e^-Mn.

The final unconditional declaration compiled directly and generated `.lake/build/lib/lean/Vu/StubbornUnconditionalRarity.olean`; proof axioms explicitly printed. Logs `logs/stubborn-occupied-rarity.log`, `logs/stubborn-occupied-rarity-build.log`, `logs/stubborn-unconditional-rarity.log`. It supplies the only rarity hypothesis required in the finite rounded net prefix theorem. Other agents own its downstream probability assembly and Xie structural/rank interface; do not conflate this finished lemma with formal verification of the complete problem until those are connected.
